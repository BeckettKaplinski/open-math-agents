import OMAReductions.R_mo_206181_R1

-- Credit: @charlesbreeze with OpenAI GPT-6
-- Credit: @deepqntm (statement), @MonMothma1ABY (reduction, restriction and entry lemmas)
-- Source: https://mathoverflow.net/questions/206181
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181061#statements/mo-206181.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422161
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c5d9416ba58911e5008eb9ca6861be78a28a8f2/reductions/mo-206181.R1.lean

/-!
Amplify a completely positive contraction on every finite family of rows.
The block matrix with diagonal ‖X‖ and off-diagonal entries X and X* is
positive. Applying complete positivity to its compression bounds the
amplified norm by ‖X‖. A weak limit along the finite row sets then has
the desired entries, since each fixed pair of rows eventually stabilizes.
This construction works without the finite rank assumption.
-/

noncomputable section
namespace OMA.Amplify
open OMA.R_mo_206181_R1 OMA.S_mo_206181
open Filter Finset ContinuousLinearMap
open scoped InnerProductSpace Topology ComplexConjugate

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {J : Type} [Fintype J]

private def good (z : ℂ) := 0 ≤ z.re ∧ z.im = 0

omit [CompleteSpace H] in
private lemma cpTest (F : Operators H →ₗ[ℂ] Operators H) (cp : CompletelyPositive id F)
    (T : J → J → Operators H)
    (h : ∀ x : J → H, good (∑ i, ∑ j, ⟪x i, T i j (x j)⟫_ℂ)) (x : J → H) :
    good (∑ i, ∑ j, ⟪x i, F (T i j) (x j)⟫_ℂ) := by
  let e := (Fintype.equivFin J).symm
  have convert_sum (f : J → J → ℂ) :
      (∑ i, ∑ j, f (e i) (e j)) = ∑ i, ∑ j, f i j := by
    simp only [Equiv.sum_comp]
    exact e.sum_comp fun i => ∑ j, f i j
  have pos : PositiveBlock (fun i j => id (T (e i) (e j))) := by
    intro u
    have a := h (fun i => u (e.symm i))
    rw [← convert_sum (fun i j => ⟪u (e.symm i), T i j (u (e.symm j))⟫_ℂ)] at a
    simpa only [Equiv.symm_apply_apply, good, id] using a
  rw [← convert_sum (fun i j => ⟪x i, F (T i j) (x j)⟫_ℂ)]
  exact cp _ (fun i j => T (e i) (e j)) pos (fun i => x (e i))

private def compress (V : J → H →L[ℂ] K) (X : Operators K) (i j : J) : Operators H :=
  (V i).adjoint.comp (X.comp (V j))

private def form (T : J → J → Operators H) (x y : J → H) :=
  ∑ i, ∑ j, ⟪x i, T i j (y j)⟫_ℂ

private lemma form_compress (V : J → H →L[ℂ] K) (X : Operators K) (x y : J → H) :
    form (compress V X) x y = ⟪∑ i, V i (x i), X (∑ j, V j (y j))⟫_ℂ := by
  simp only [form, compress, comp_apply, adjoint_inner_right, map_sum, sum_inner, inner_sum]
  exact sum_comm

private def pair (A B C : J → J → Operators H) :
    J ⊕ J → J ⊕ J → Operators H :=
  Sum.elim (fun i => Sum.elim (A i) (B i)) (fun i => Sum.elim (C i) (A i))

omit [CompleteSpace H] in
private lemma form_pair (A B C : J → J → Operators H) (x : J ⊕ J → H) :
    form (pair A B C) x x =
      form A (x ∘ Sum.inl) (x ∘ Sum.inl) + form B (x ∘ Sum.inl) (x ∘ Sum.inr) +
      (form C (x ∘ Sum.inr) (x ∘ Sum.inl) + form A (x ∘ Sum.inr) (x ∘ Sum.inr)) := by
  simp only [form, pair, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sum_add_distrib, Function.comp_apply]
  ac_rfl

private lemma source_pos (X : Operators K) (x y : K) :
    good (⟪x, (‖X‖ : ℂ) • x⟫_ℂ + ⟪x, X y⟫_ℂ +
      (⟪y, X.adjoint x⟫_ℂ + ⟪y, (‖X‖ : ℂ) • y⟫_ℂ)) := by
  have le := (norm_inner_le_norm (𝕜 := ℂ) x (X y)).trans
    (mul_le_mul_of_nonneg_left (X.le_opNorm y) (norm_nonneg x))
  have hh := (Complex.re_le_norm (-⟪x, X y⟫_ℂ)).trans (by simpa only [norm_neg] using le)
  rw [Complex.neg_re] at hh
  rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, adjoint_inner_right, ← inner_conj_symm (X y) x]
  simp only [good, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.conj_re,
    Complex.add_im, Complex.ofReal_im, Complex.conj_im]
  exact ⟨by nlinarith [mul_nonneg (norm_nonneg X) (sq_nonneg (‖x‖ - ‖y‖))], by ring⟩

private def mapBlock (V : J → H →L[ℂ] K) (F : Operators H →ₗ[ℂ] Operators H)
    (X : Operators K) : Operators K :=
  ∑ i, ∑ j, (V i).comp ((F (compress V X i j)).comp (V j).adjoint)

private lemma inner_mapBlock (V : J → H →L[ℂ] K) (F : Operators H →ₗ[ℂ] Operators H)
    (X : Operators K) (x y : K) :
    ⟪x, mapBlock V F X y⟫_ℂ = form (fun i j => F (compress V X i j))
        (fun i => (V i).adjoint x) (fun i => (V i).adjoint y) := by
  simp only [mapBlock, form, _root_.sum_apply, inner_sum, comp_apply, adjoint_inner_left]

private lemma pair_pos (V : J → H →L[ℂ] K) (F : Operators H →ₗ[ℂ] Operators H)
    (cp : CompletelyPositive id F) (X : Operators K) (x y : K) :
    let A := mapBlock V F ((‖X‖ : ℂ) • ContinuousLinearMap.id ℂ K)
    good (⟪x, A x⟫_ℂ + ⟪x, mapBlock V F X y⟫_ℂ +
       (⟪y, mapBlock V F X.adjoint x⟫_ℂ + ⟪y, A y⟫_ℂ)) := by
  let Z := (‖X‖ : ℂ) • ContinuousLinearMap.id ℂ K
  let T := pair (compress V Z) (compress V X) (compress V X.adjoint)
  have h : ∀ u : J ⊕ J → H, good (form T u u) := by
    intro u
    dsimp only [T]
    rw [form_pair, form_compress, form_compress, form_compress, form_compress]
    exact source_pos X _ _
  let w : J ⊕ J → H := Sum.elim (fun i => (V i).adjoint x) (fun i => (V i).adjoint y)
  have h' := cpTest F cp T h w
  have e : (fun i j => F (T i j)) =
      pair (fun i j => F (compress V Z i j)) (fun i j => F (compress V X i j))
         (fun i j => F (compress V X.adjoint i j)) := by
    funext i j
    cases i <;> cases j <;> rfl
  change good (form (fun i j => F (T i j)) w w) at h'
  rw [e, form_pair] at h'
  dsimp only
  rw [inner_mapBlock, inner_mapBlock, inner_mapBlock, inner_mapBlock]
  exact h'

omit [CompleteSpace K] in
-- Testing the imaginary part on ±i x identifies the real parts of the two cross terms.
private lemma bound (A B C : Operators K) (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ x, (⟪x, A x⟫_ℂ).re ≤ a * ‖x‖^2)
    (h : ∀ x y, good (⟪x, A x⟫_ℂ + ⟪x, B y⟫_ℂ + (⟪y, C x⟫_ℂ + ⟪y, A y⟫_ℂ))) :
    ‖B‖ ≤ a := by
  apply B.opNorm_le_bound ha
  intro y
  have le (x : K) : 2 * (⟪x, B y⟫_ℂ).re ≤ a * ‖x‖^2 + a * ‖y‖^2 := by
    have l := (h (-x) y).1
    have r := (h (Complex.I • x) y).2
    have s := (h (-(Complex.I • x)) y).2
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg,
      Complex.add_re, Complex.neg_re] at l
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg,
      Complex.add_im, Complex.neg_im, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_I, neg_mul, Complex.I_mul_im, Complex.neg_re] at r s
    linarith [hA x, hA y]
  by_cases h0 : a = 0
  · have q := le (B y)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, h0] at q
    rw [h0, zero_mul]
    apply le_of_sq_le_sq _ le_rfl
    linarith
  have pos := lt_of_le_of_ne ha (Ne.symm h0)
  have q := le (((a⁻¹ : ℝ) : ℂ) • B y)
  rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real] at q
  apply le_of_sq_le_sq _ (by positivity)
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.ofReal_re, Real.norm_eq_abs, abs_of_pos
    (inv_pos.mpr pos)] at q
  field_simp at q
  nlinarith

private lemma finite_bound (V : J → H →L[ℂ] K)
    (orth : ∀ i j, i ≠ j → ∀ y, (V i).adjoint (V j y) = 0)
    (isom : ∀ i y, (V i).adjoint (V i y) = y)
    (part : ∀ x, ∑ i, ‖(V i).adjoint x‖^2 ≤ ‖x‖^2)
    (F : Operators H →ₗ[ℂ] Operators H)
    (cp : CompletelyPositive id F) (hc : ∀ X, ‖F X‖ ≤ ‖X‖)
    (X : Operators K) : ‖mapBlock V F X‖ ≤ ‖X‖ := by
  classical
  apply bound _ _ _ _ (norm_nonneg X) _ (pair_pos V F cp X)
  intro x
  let Z := (‖X‖ : ℂ) • ContinuousLinearMap.id ℂ K
  rw [inner_mapBlock]
  unfold form
  rw [Complex.re_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (part x) (norm_nonneg X))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single i _ (by simp)]
  · have ei : compress V Z i i = (‖X‖ : ℂ) • ContinuousLinearMap.id ℂ H := by
      ext t
      simp only [compress, Z, comp_apply, _root_.smul_apply, id_apply, map_smul, isom]
    have le : ‖F (compress V Z i i)‖ ≤ ‖X‖ := by
      apply (hc _).trans
      rw [ei, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_id_le)
    apply (Complex.re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    let y := (V i).adjoint x
    change ‖y‖ * ‖F (compress V Z i i) y‖ ≤ ‖X‖ * ‖y‖^2
    rw [show ‖X‖ * ‖y‖^2 = ‖y‖ * (‖X‖ * ‖y‖) by ring]
    exact mul_le_mul_of_nonneg_left (((F _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right le (norm_nonneg _))) (norm_nonneg _)
  · intro j _ ne
    have eo : compress V Z i j = 0 := by
      ext t
      simp only [compress, Z, comp_apply, _root_.smul_apply, id_apply, map_smul, orth i j ne.symm,
        smul_zero, zero_apply]
    change ⟪_, F (compress V Z i j) _⟫_ℂ = 0
    rw [eo, map_zero, zero_apply, inner_zero_right]

-- Take scalar limits, then recover the operator by the Riesz representation theorem.
private lemma limitBlock {ι : Type} (u : Ultrafilter ι) (T : ι → Operators K) (C : ℝ)
    (hc : 0 ≤ C) (hb : ∀ i, ‖T i‖ ≤ C) :
    ∃ A : Operators K, ‖A‖ ≤ C ∧
    ∀ x y, Tendsto (fun i => ⟪T i x, y⟫_ℂ) (↑u : Filter ι) (𝓝 ⟪A x, y⟫_ℂ) := by
  have ex (x y : K) : ∃ z : ℂ, ‖z‖ ≤ C * ‖x‖ * ‖y‖ ∧
      Tendsto (fun i => ⟪T i x, y⟫_ℂ) (↑u : Filter ι) (𝓝 z) := by
    obtain ⟨z,hz,hl⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖x‖ * ‖y‖)).ultrafilter_le_nhds
      (u.map (fun i => ⟪T i x, y⟫_ℂ)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
        change ∀ᶠ i in (↑u : Filter ι), ⟪T i x, y⟫_ℂ ∈ Metric.closedBall (0 : ℂ) _
        apply Filter.Eventually.of_forall
        intro i
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)))
          (norm_nonneg _)))
    rw [Ultrafilter.coe_map] at hl
    exact ⟨z, by simpa [Metric.mem_closedBall] using hz, hl⟩
  choose b hb' ht using ex
  let L (x : K) : StrongDual ℂ K :=
    LinearMap.mkContinuous
      { toFun := b x
        map_add' := fun y z => tendsto_nhds_unique (ht x (y+z))
          (by simpa only [inner_add_right] using (ht x y).add (ht x z))
        map_smul' := fun a y => tendsto_nhds_unique (ht x (a • y))
          (by simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using
            (ht x y).const_mul a) } (C * ‖x‖) (hb' x)
  let R (x : K) := (InnerProductSpace.toDual ℂ K).symm (L x)
  have eq (x y) : ⟪R x,y⟫_ℂ = b x y := InnerProductSpace.toDual_symm_apply
  have bd (x) : ‖R x‖ ≤ C * ‖x‖ := by
    dsimp only [R]
    rw [LinearIsometryEquiv.norm_map]
    exact (L x).opNorm_le_bound (by positivity) (hb' x)
  let A : Operators K :=
    LinearMap.mkContinuous
      { toFun := R
        map_add' := by
          intro x y
          apply ext_inner_right ℂ
          intro z
          rw [inner_add_left, eq, eq, eq]
          exact tendsto_nhds_unique (ht (x+y) z)
            (by simpa only [map_add,inner_add_left] using (ht x z).add (ht y z))
        map_smul' := by
          intro a x
          apply ext_inner_right ℂ
          intro z
          rw [RingHom.id_apply, inner_smul_left, eq, eq]
          exact tendsto_nhds_unique (ht (a • x) z)
            (by simpa only [map_smul,inner_smul_left] using (ht x z).const_mul (conj a)) } C bd
  refine ⟨A, A.opNorm_le_bound hc bd, fun x y => ?_⟩
  change Tendsto _ _ (𝓝 ⟪R x,y⟫_ℂ)
  rw [eq]
  exact ht x y

variable {I : Type}

-- Embed one row at a time using the parent reduction’s coordinate restriction.
private lemma sections (I : Type) [DecidableEq I] :
    ∃ V : I → Hilbert I →L[ℂ] Hilbert (I × I),
      (∀ i (x : Hilbert (I × I)) j, (V i).adjoint x j = x (i,j)) ∧
      (∀ i j, V i (lp.single 2 j 1) = lp.single 2 (i,j) 1) ∧
      (∀ i j, i ≠ j → ∀ y, (V i).adjoint (V j y) = 0) ∧
      (∀ i y, (V i).adjoint (V i y) = y) ∧
      ∀ (s : Finset I) x, (∑ i : s, ‖(V i).adjoint x‖^2) ≤ ‖x‖^2 := by
  have ex (i : I) := restriction (Prod.mk i : I → I × I) (fun _ _ h => (Prod.mk.inj h).2)
  choose R hr hs _ _ he _ using ex
  refine ⟨fun i => (R i).adjoint, ?_, hs, ?_, ?_, ?_⟩
  · intro i x j
    rw [adjoint_adjoint]
    exact hr _ x j
  · intro i j hij y
    rw [adjoint_adjoint]
    apply lp.ext
    funext k
    have h0 : R j (lp.single 2 (i,k) 1) = 0 := by
      apply lp.ext
      funext l
      rw [hr]
      simp [lp.single_apply, Prod.ext_iff, Ne.symm hij]
    have ht := adjoint_inner_right (R j) (lp.single 2 (i,k) 1) y
    rw [h0, inner_zero_left, lp.inner_single_left] at ht
    rw [hr]
    simpa [RCLike.inner_apply] using ht
  · intro i y
    rw [adjoint_adjoint]
    exact he i y
  · intro s x
    simp only [adjoint_adjoint]
    let f (i : I) := ‖R i x‖^2
    have ef (i : I) : ∑' j, ‖x (i,j)‖^2 = f i := by
      dsimp [f]
      rw [← sqsum (R i x)]
      simp only [hr]
    have sm : Summable f :=
      ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (sum2 x)).2.congr ef
    have ee : ∑' i, f i = ‖x‖^2 := by
      rw [← sqsum x, (sum2 x).tsum_prod]
      exact tsum_congr fun i => (ef i).symm
    rw [← ee, ← sum_subtype s (fun _ => Iff.rfl) f]
    exact sm.sum_le_tsum s fun i _ => sq_nonneg _

private lemma select (V : I → Hilbert I →L[ℂ] Hilbert (I × I))
    (hr : ∀ i (x : Hilbert (I × I)) j, (V i).adjoint x j = x (i,j))
    [DecidableEq I] (s : Finset I)
    (F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I))
    (X : Operators (Hilbert (I × I))) (i j : I × I) (hi : i.1 ∈ s) (hj : j.1 ∈ s) :
    entry (mapBlock (fun k : s => V k) F X) i j =
      entry (F ((V i.1).adjoint.comp (X.comp (V j.1)))) i.2 j.2 := by
  have pick (p : I × I) (r : I) : (V r).adjoint (lp.single 2 p 1) =
      if r = p.1 then lp.single 2 p.2 1 else 0 := by
    apply lp.ext
    funext k
    rw [hr]
    by_cases e : r = p.1 <;>
      simp [lp.single_apply, Pi.single_apply, Prod.ext_iff, e]
  let a : s := ⟨i.1,hi⟩
  let b : s := ⟨j.1,hj⟩
  have en (T : Operators (Hilbert (I × I))) :
      entry T i j = ⟪lp.single 2 i 1, T (lp.single 2 j 1)⟫_ℂ := by
    rw [entry_eq, lp.inner_single_left, RCLike.inner_apply]
    simp
  rw [en, inner_mapBlock]
  simp only [form]
  rw [sum_eq_single a _ (by simp)]
  · rw [sum_eq_single b _ (by simp)]
    · rw [pick, pick, if_pos (show (a:I)=i.1 from rfl), if_pos (show (b:I)=j.1 from rfl)]
      rw [lp.inner_single_left, RCLike.inner_apply, entry_eq]
      simp [compress,a,b]
    · intro r _ h
      rw [pick j, if_neg (show (r:I) ≠ j.1 from fun e => h (Subtype.ext e)),map_zero,inner_zero_right]
  · intro r _ h
    apply sum_eq_zero
    intro k _
    rw [pick i, if_neg (show (r:I) ≠ i.1 from fun e => h (Subtype.ext e)),inner_zero_left]

private lemma amplification (I : Type) (F : Operators (Hilbert I) →ₗ[ℂ] Operators (Hilbert I))
    (cp : CompletelyPositive id F) (hc : ∀ X, ‖F X‖ ≤ ‖X‖) :
    ∃ P : Operators (Operators (Hilbert (I × I))), (∀ X, ‖P X‖ ≤ ‖X‖) ∧
      ∀ (S T : Operators (Hilbert I)) (X : Operators (Hilbert (I × I))),
        (∀ i j : I × I, entry X i j = entry S i.1 j.1 * entry T i.2 j.2) →
          ∀ i j : I × I, entry (P X) i j = entry S i.1 j.1 * entry (F T) i.2 j.2 := by
  classical
  obtain ⟨V,hr,hs,ho,hi,ht⟩ := sections I
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let W (s : Finset I) (X : Operators (Hilbert (I × I))) :=
    mapBlock (fun i : s => V i) F X
  have hw (s : Finset I) (X : Operators (Hilbert (I × I))) : ‖W s X‖ ≤ ‖X‖ :=
    finite_bound (fun i : s => V i) (fun i j h => ho _ _ (fun e => h (Subtype.ext e)))
      (fun i => hi _) (ht s) F cp hc X
  choose P hp hl using fun X => limitBlock U (fun s => W s X) ‖X‖ (norm_nonneg X)
    (fun s => hw s X)
  let slice (i j : I) (X : Operators (Hilbert (I × I))) :=
    (V i).adjoint.comp (X.comp (V j))
  have ep (X : Operators (Hilbert (I × I))) (i j : I × I) :
      entry (P X) i j = entry (F (slice i.1 j.1 X)) i.2 j.2 := by
    have ev : ∀ᶠ s in (↑U : Filter (Finset I)), ({i.1, j.1} : Finset I) ≤ s :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    have de (A : Operators (Hilbert (I × I))) :
        ⟪A (lp.single 2 j 1), lp.single 2 i 1⟫_ℂ = conj (entry A i j) := by
      rw [← inner_conj_symm (A _) _, lp.inner_single_left, RCLike.inner_apply, entry_eq]
      simp
    have hh := hl X (lp.single 2 j 1) (lp.single 2 i 1)
    rw [de] at hh
    apply (starRingEnd ℂ).injective
    apply tendsto_nhds_unique hh
    apply tendsto_const_nhds.congr'
    filter_upwards [ev] with s h
    rw [de, show entry (W s X) i j = _ from
      select V hr s F X i j (h (by simp)) (h (by simp))]
  have ad (X Y : Operators (Hilbert (I × I))) : P (X+Y) = P X + P Y := by
    apply entries_ext
    intro i j
    have add : slice i.1 j.1 (X+Y) = slice i.1 j.1 X + slice i.1 j.1 Y := by
      apply ContinuousLinearMap.ext
      intro v
      simp [slice]
    rw [ep, add, map_add]
    rw [show entry (P X + P Y) i j = entry (P X) i j + entry (P Y) i j from rfl, ep, ep]
    rfl
  have sm (a : ℂ) (X : Operators (Hilbert (I × I))) : P (a • X) = a • P X := by
    apply entries_ext
    intro i j
    have mul : slice i.1 j.1 (a • X) = a • slice i.1 j.1 X := by
      apply ContinuousLinearMap.ext
      intro v
      simp [slice]
    rw [ep, mul, map_smul]
    rw [show entry (a • P X) i j = a * entry (P X) i j from rfl, ep]
    rfl
  let L : Operators (Operators (Hilbert (I × I))) :=
    LinearMap.mkContinuous { toFun := P, map_add' := ad, map_smul' := sm } 1
      (by intro X; rw [one_mul]; exact hp X)
  refine ⟨L, hp, ?_⟩
  intro S T X hX i j
  change entry (P X) i j = _
  have sl : slice i.1 j.1 X = entry S i.1 j.1 • T := by
    apply entries_ext
    intro k l
    rw [entry_eq, entry_eq]
    simp only [slice,comp_apply,hs,hr]
    have hk := hX (i.1,k) (j.1,l)
    rw [entry_eq X, entry_eq T] at hk
    exact hk
  rw [ep, sl, map_smul]
  rfl

end OMA.Amplify

theorem OMA.solution : OMA.R_mo_206181_R1.H1 := by
  intro I F _ cp hc
  exact OMA.Amplify.amplification I F cp hc
