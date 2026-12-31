import OMAReductions.R_mo_199606_R2

/-! Meridian-based computation of the scalar winding degree for the H2 reduction. -/

-- Credit: @Qwert-ly
-- Credit: @kkvirani

noncomputable section

open Classical

namespace OMA.Meridian

open MvPolynomial Topology
open OMA.S_mo_199606 (zeroSet)

private abbrev Punctured := {z : ℂ // z ≠ 0}
private abbrev tau : ℂ := 2 * Real.pi * Complex.I
private abbrev cover (z : ℂ) : Punctured := ⟨z.exp, z.exp_ne_zero⟩
private abbrev Periods := AddSubgroup.zmultiples tau
private abbrev Deck := (Multiplicative ↥Periods)ᵐᵒᵖ

private def turns : Multiplicative ℤ →* Deck where
  toFun k := MulOpposite.op (Multiplicative.ofAdd
    (⟨k.toAdd • tau, AddSubgroup.mem_zmultiples_iff.mpr ⟨k.toAdd, rfl⟩⟩ : ↥Periods))
  map_one' := by
    apply MulOpposite.unop_injective
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (0 : ℤ) • tau = 0
    rw [zero_smul]
  map_mul' a b := by
    apply MulOpposite.unop_injective
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (a.toAdd + b.toAdd) • tau = b.toAdd • tau + a.toAdd • tau
    rw [add_smul, add_comm]

private lemma turns_bijective : Function.Bijective turns := by
  constructor
  · intro a b h
    have he := congrArg (fun g : Deck => g.unop.toAdd.val) h
    change a.toAdd • tau = b.toAdd • tau at he
    rw [zsmul_eq_mul, zsmul_eq_mul] at he
    have ht : tau ≠ 0 := Complex.two_pi_I_ne_zero
    exact Multiplicative.toAdd.injective (Int.cast_inj.mp (mul_right_cancel₀ ht he))
  · intro g
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.unop.toAdd.property
    refine ⟨Multiplicative.ofAdd k, MulOpposite.unop_injective ?_⟩
    exact Multiplicative.toAdd.injective (Subtype.ext hk)

private def turnEquiv : Multiplicative ℤ ≃* Deck :=
  MulEquiv.ofBijective turns turns_bijective

private def windAt {x : Punctured} (e : cover ⁻¹' {x}) :
    FundamentalGroup Punctured x ≃* Multiplicative ℤ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).trans turnEquiv.symm

private lemma windAt_eq {x : Punctured} (e : cover ⁻¹' {x})
    (q : FundamentalGroup Punctured x) (k : ℤ) :
    windAt e q = Multiplicative.ofAdd k ↔
      k • tau + e.val = (Complex.isCoveringMap_exp.monodromy q e).val := by
  change turnEquiv.symm
    (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e q) = _ ↔ _
  simp only [MulEquiv.symm_apply_eq,
    Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  rfl

private def phase (t : unitInterval) := Complex.exp (tau * (t : ℂ))

private lemma windAt_phase {x : Punctured} (e : cover ⁻¹' {x}) (p : Path x x)
    (d : ℕ) (hp : ∀ t, (p t).val = phase t ^ d * x.val) :
    windAt e (FundamentalGroup.fromPath ⟦p⟧) = Multiplicative.ofAdd (d : ℤ) := by
  rw [windAt_eq]
  let L : unitInterval → ℂ := fun t => (d : ℂ) * (tau * (t : ℂ)) + e.val
  have h0 : p.toContinuousMap 0 = cover e.val := p.source.trans e.property.symm
  have hL : L = ⇑(Complex.isCoveringMap_exp.liftPath p.toContinuousMap e.val h0) := by
    refine (Complex.isCoveringMap_exp.eq_liftPath_iff h0).mpr ⟨?_, ?_, ?_⟩
    · unfold L
      fun_prop
    · funext t
      apply Subtype.ext
      change Complex.exp ((d : ℂ) * (tau * (t : ℂ)) + e.val) = (p t).val
      have he : Complex.exp e.val = x.val := congrArg Subtype.val
        (show cover e.val = x from e.property)
      rw [hp, Complex.exp_add, Complex.exp_nat_mul, he, phase]
    · simp [L]
  change (d : ℤ) • tau + e.val =
    Complex.isCoveringMap_exp.liftPath p.toContinuousMap e.val h0 1
  exact (show (d : ℤ) • tau + e.val = L 1 by simp [L, zsmul_eq_mul]).trans (congrFun hL 1)

private lemma windAt_transport {x y : Punctured} (e : cover ⁻¹' {x})
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y y)
    (k : ℤ) (hb : windAt (Complex.isCoveringMap_exp.monodromy a e)
      (FundamentalGroup.fromPath b) = Multiplicative.ofAdd k) :
    windAt e (FundamentalGroup.fromPath ((a.trans b).trans a.symm)) =
      Multiplicative.ofAdd k := by
  let g := (turns (Multiplicative.ofAdd k)).unop
  let T := Complex.isAddQuotientCoveringMap_exp.toMultiplicative.toPermFiber
  let M := Complex.isCoveringMap_exp
  have h : M.monodromy b (M.monodromy a e) = T y g (M.monodromy a e) :=
    Subtype.ext ((windAt_eq _ _ _).mp hb).symm
  apply (windAt_eq _ _ _).mpr
  change (T x g e).val = (M.monodromy ((a.trans b).trans a.symm) e).val
  have ht : M.monodromy a.symm (T y g (M.monodromy a e)) =
      T x g (M.monodromy a.symm (M.monodromy a e)) :=
    Complex.isAddQuotientCoveringMap_exp.monodromy_toPermFiber
  rw [M.monodromy_trans_apply, M.monodromy_trans_apply, h, ht,
    ← M.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm]
  simp only [M.monodromy_refl, id_eq]

variable {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}

abbrev Outside (f : MvPolynomial (Fin n) ℂ) := ↥(zeroSet f)ᶜ

private def value (f : MvPolynomial (Fin n) ℂ) : C(Outside f, Punctured) :=
  ⟨fun v => ⟨eval v.val f, v.property⟩,
    (f.continuous_eval.comp continuous_subtype_val).subtype_mk _⟩

private def logPoint (x : Punctured) : cover ⁻¹' {x} :=
  ⟨Complex.log x.val, Subtype.ext (Complex.exp_log x.property)⟩

def winding (v : Outside f) : FundamentalGroup (Outside f) v →* Multiplicative ℤ :=
  (windAt (logPoint (value f v))).toMonoidHom.comp (FundamentalGroup.map (value f) v)

private lemma eval_scale (hf : f.IsHomogeneous d) (a : ℂ) (v : Fin n → ℂ) :
    eval (a • v) f = a ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  calc
    _ = f.coeff m * ((∏ i ∈ m.support, a ^ m i) * ∏ i ∈ m.support, v i ^ m i) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
      ring

theorem winding_scalar (hf : f.IsHomogeneous d) (v : Outside f) (γ : Path v v)
    (hγ : ∀ t : unitInterval, (γ t).val = Complex.exp (tau * (t : ℂ)) • v.val) :
    winding v (FundamentalGroup.fromPath ⟦γ⟧) = Multiplicative.ofAdd (d : ℤ) := by
  apply windAt_phase (logPoint (value f v)) (γ.map (value f).continuous) d
  intro t
  change eval (γ t).val f = phase t ^ d * eval v.val f
  rw [hγ, eval_scale hf, phase]

private lemma positive_degree (hi : Irreducible f) (hf : f.IsHomogeneous d) : 0 < d := by
  by_contra! h
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero
    (hf.totalDegree_le.trans h))
  have ha : f.coeff 0 ≠ 0 := fun h0 => hi.ne_zero (by simpa [h0] using hc)
  exact hi.not_isUnit (hc.symm ▸ (isUnit_iff_ne_zero.mpr ha).map C)

theorem regular_zero (hi : Irreducible f) (hf : f.IsHomogeneous d) :
    ∃ (i : Fin n) (p : Fin n → ℂ), eval p f = 0 ∧ eval p (pderiv i f) ≠ 0 := by
  have hd := positive_degree hi hf
  have hsome : ∃ i, pderiv i f ≠ 0 := by
    by_contra! hz
    have h := hf.sum_X_mul_pderiv
    simp only [hz, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at h
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hi.ne_zero h.symm
  obtain ⟨i, hi'⟩ := hsome
  refine ⟨i, ?_⟩
  by_contra! hall
  let J := Ideal.span ({f} : Set (MvPolynomial (Fin n) ℂ))
  have hJ : J.IsPrime := Ideal.isPrime_span_singleton_of_prime hi.prime
  have hm : pderiv i f ∈ vanishingIdeal ℂ (zeroLocus ℂ J) := by
    apply mem_vanishingIdeal_iff.mpr
    intro p hp
    exact hall p ((mem_zeroLocus_iff.mp hp) f (Ideal.subset_span (Set.mem_singleton f)))
  rw [vanishingIdeal_zeroLocus_eq_radical, hJ.radical] at hm
  have hle := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp hm) hi'
  rw [hf.totalDegree hi.ne_zero, hf.pderiv.totalDegree hi'] at hle
  exact (Nat.sub_lt hd Nat.one_pos).not_ge hle

private lemma coordinate_derivative (p : Fin n → ℂ) (i : Fin n)
    (q : MvPolynomial (Fin n) ℂ) :
    HasStrictDerivAt (fun z => eval (Function.update p i z) q)
      (eval p (pderiv i q)) (p i) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero]
    exact hasStrictDerivAt_const _ _
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a j ha =>
    have hj : HasStrictDerivAt (fun z => Function.update p i z j)
        (eval p (pderiv i (X j))) (p i) := by
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, pderiv_X_self, map_one]
        exact hasStrictDerivAt_id _
      · simp only [Function.update_of_ne hj, pderiv_X_of_ne hj, map_zero]
        exact hasStrictDerivAt_const _ _
    simpa only [pderiv_mul, map_add, map_mul, eval_X, Function.update_eq_self,
      Pi.mul_def] using ha.mul hj

private lemma small_circle (hi : Irreducible f) (hf : f.IsHomogeneous d) :
    ∃ (x : Outside f) (p : Path x x), ∀ t, eval (p t).val f = phase t * eval x.val f := by
  obtain ⟨i, a, ha, hi'⟩ := regular_zero hi hf
  let F : ℂ → ℂ := fun z => eval (Function.update a i z) f
  have hF : F (a i) = 0 := by simpa only [F, Function.update_eq_self] using ha
  have hD := (coordinate_derivative a i f).hasStrictFDerivAt_equiv hi'
  let e := hD.toOpenPartialHomeomorph F
  have ht : (0 : ℂ) ∈ e.target := hF ▸
    (show F (a i) ∈ e.target from hD.image_mem_toOpenPartialHomeomorph_target)
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp e.open_target 0 ht
  let b : ℂ := ↑(r / 2)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  let u : unitInterval → ℂ := fun t => phase t * b
  have hu : Continuous u := by
    unfold u phase
    fun_prop
  have hut : ∀ t, u t ∈ e.target := by
    intro t
    apply hr'
    have hn : ‖phase t‖ = 1 := by
      simp [phase, tau, Complex.norm_exp]
    rw [Metric.mem_ball, dist_zero_right]
    change ‖phase t * b‖ < r
    rw [norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  let w : unitInterval → Fin n → ℂ := fun t => Function.update a i (e.symm (u t))
  have hw : Continuous w :=
    continuous_const.update i (e.symm.continuousOn.comp_continuous hu hut)
  have he : ∀ t, eval (w t) f = u t := fun t => e.right_inv (hut t)
  let c : unitInterval → Outside f := fun t =>
    ⟨w t, show eval (w t) f ≠ 0 from (he t).symm ▸
      (show u t ≠ 0 from mul_ne_zero (Complex.exp_ne_zero _) hb)⟩
  have h0 : u 0 = b := by simp [u, phase]
  have h1 : u 1 = b := by simp [u, phase, tau, Complex.exp_two_pi_mul_I]
  have hc : c 1 = c 0 := by
    apply Subtype.ext
    change w 1 = w 0
    simp only [w, h1, h0]
  refine ⟨c 0, ⟨⟨c, hw.subtype_mk _⟩, rfl, hc⟩, fun t => ?_⟩
  change eval (w t) f = phase t * eval (w 0) f
  exact (he t).trans (congrArg (fun z => phase t * z) ((he 0).trans h0).symm)

private lemma line_poly (x y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, P.eval z = eval (x + z • y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun z => by simp⟩
  | add a b ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨P + Q, fun z => by simp [hP, hQ]⟩
  | mul_X a j ha =>
    obtain ⟨P, hP⟩ := ha
    refine ⟨P * (Polynomial.C (x j) + Polynomial.X * Polynomial.C (y j)), fun z => ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, hP, map_mul, eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]

open unitInterval

private def Along {v x : Outside f} (p : Path v x) : Prop :=
  ∃ a : Path (0 : ℂ) 1, ∀ t, (p t).val = v.val + a t • (x.val - v.val)

private lemma along_exists (v w : Outside f) : ∃ p : Path v w, Along p := by
  let L : ℂ → Fin n → ℂ := fun z => v.val + z • (w.val - v.val)
  have h0 : L 0 = v.val := by simp [L]
  have h1 : L 1 = w.val := by simp [L]
  obtain ⟨P, hP⟩ := line_poly v.val (w.val - v.val) f
  change ∀ z, P.eval z = eval (L z) f at hP
  have hp0 : P.eval 0 ≠ 0 := by rw [hP, h0]; exact v.property
  have hp1 : P.eval 1 ≠ 0 := by rw [hP, h1]; exact w.property
  have hp : P ≠ 0 := fun h => hp0 (by simp [h])
  have hc := Set.Countable.isPathConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    (Polynomial.finite_setOfPred_isRoot hp).countable
  obtain ⟨a, ha⟩ := hc.joinedIn 0 hp0 1 hp1
  have hL : Continuous L := by unfold L; fun_prop
  have hn (t : unitInterval) : eval (L (a t)) f ≠ 0 := by
    rw [← hP]
    exact ha t
  exact ⟨⟨⟨fun t => ⟨L (a t), hn t⟩, (hL.comp a.continuous).subtype_mk _⟩,
    Subtype.ext ((congrArg L a.source).trans h0),
    Subtype.ext ((congrArg L a.target).trans h1)⟩, a, fun _ => rfl⟩

theorem outside_joined (v w : Outside f) : Joined v w :=
  ⟨(along_exists v w).choose⟩

theorem winding_one (hi : Irreducible f) (hf : f.IsHomogeneous d) (v : Outside f) :
    ∃ m, winding v m = Multiplicative.ofAdd 1 := by
  obtain ⟨x, p, hp⟩ := small_circle hi hf
  obtain ⟨a⟩ := outside_joined v x
  let F := value f
  let e := logPoint (F v)
  let A := Path.Homotopic.Quotient.mk (a.map F.continuous)
  let B := Path.Homotopic.Quotient.mk (p.map F.continuous)
  have hb : windAt (Complex.isCoveringMap_exp.monodromy A e)
      (FundamentalGroup.fromPath B) = Multiplicative.ofAdd 1 := by
    apply windAt_phase _ (p.map F.continuous) 1
    intro t
    rw [pow_one]
    exact hp t
  refine ⟨FundamentalGroup.fromPath ⟦(a.trans p).trans a.symm⟧, ?_⟩
  change windAt e (FundamentalGroup.fromPath
    ⟦((a.trans p).trans a.symm).map F.continuous⟧) = _
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  exact windAt_transport e A B 1 hb

theorem winding_surjective (hi : Irreducible f) (hf : f.IsHomogeneous d) (v : Outside f) :
    Function.Surjective (winding v) := by
  obtain ⟨m, hm⟩ := winding_one hi hf v
  intro k
  refine ⟨m ^ k.toAdd, ?_⟩
  rw [map_zpow, hm, ← ofAdd_zsmul, Int.zsmul_eq_mul, mul_one, ofAdd_toAdd]

-- A pencil based at v. Each admissible parameter loop avoids a finite set
-- of complex numbers, the roots of the restriction to its line.
def PencilLoop {v : Outside f} (p : Path v v) : Prop :=
  ∃ (w : Fin n → ℂ) (z : Path (0 : ℂ) 0), ∀ t, (p t).val = v.val + z t • w

private lemma along_loop {v x : Outside f} {a b : Path v x}
    (ha : Along a) (hb : Along b) : PencilLoop (a.trans b.symm) := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨w, hw⟩ := hb
  refine ⟨x.val - v.val, z.trans w.symm, fun t => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  · exact hz _
  · exact hw _

abbrev cl {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    FundamentalGroup X x := FundamentalGroup.fromPath ⟦p⟧

private lemma close_iff {v x : Outside f} (S : Subgroup (FundamentalGroup (Outside f) v))
    (hs : ∀ p : Path v v, PencilLoop p → cl p ∈ S)
    (p a : Path v x) (ha : Along a) :
    (∀ b : Path v x, Along b → cl (p.trans b.symm) ∈ S) ↔ cl (p.trans a.symm) ∈ S := by
  refine ⟨fun h => h a ha, fun h b hb => ?_⟩
  have he : cl (a.trans b.symm) * cl (p.trans a.symm) = cl (p.trans b.symm) := by
    change Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk (p.trans a.symm))
      (Path.Homotopic.Quotient.mk (a.trans b.symm)) = Path.Homotopic.Quotient.mk (p.trans b.symm)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk a).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [← he]
  exact S.mul_mem (hs _ (along_loop ha hb)) h

private def initial {v : Outside f} (γ : Path v v) (t : I) : Path v (γ t) :=
  (γ.subpath 0 t).cast γ.source.symm rfl

private lemma slide {v : Outside f} (γ : Path v v) (a : Path (0 : ℂ) 1)
    (r : I → I) (hr : Continuous r)
    (ha : ∀ s t : I, eval (v.val + a t • ((γ (r s)).val - v.val)) f ≠ 0) :
    ∃ (b : ∀ s : I, Path v (γ (r s))), (∀ s, Along (b s)) ∧
      cl ((initial γ (r 0)).trans (b 0).symm) = cl ((initial γ (r 1)).trans (b 1).symm) := by
  let b (s : I) : Path v (γ (r s)) :=
    { toFun := fun t => ⟨v.val + a t • ((γ (r s)).val - v.val), ha s t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by change v.val + a 0 • ((γ (r s)).val - v.val) = v.val; simp)
      target' := Subtype.ext (by
        change v.val + a 1 • ((γ (r s)).val - v.val) = (γ (r s)).val
        simp) }
  refine ⟨b, fun _ => ⟨a, fun _ => rfl⟩, ?_⟩
  let p (s : I) := (initial γ (r s)).trans (b s).symm
  have hc : Continuous (fun u : I × I => p u.1 u.2) := by
    refine Path.trans_continuous_family (fun s => initial γ (r s)) ?_
      (fun s => (b s).symm) (Path.symm_continuous_family b ?_)
    · exact γ.subpath_continuous_family.comp
        ((continuous_const (y := (0 : I))).prodMk ((hr.comp continuous_fst).prodMk continuous_snd))
    · change Continuous (fun u : I × I =>
        (⟨v.val + a u.2 • ((γ (r u.1)).val - v.val), ha u.1 u.2⟩ : Outside f))
      fun_prop
  have hh : (p 0).Homotopic (p 1) := by
    refine ⟨{ toFun := fun u => p u.1 u.2
              continuous_toFun := hc
              map_zero_left := fun _ => rfl
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    intro s t ht
    change p s t = p 0 t
    rcases ht with rfl | rfl <;> simp
  exact Path.Homotopic.Quotient.eq.mpr hh

private lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {F : X × Y → ℂ} (hc : Continuous F) (x : X) (h : ∀ y, F (x, y) ≠ 0) :
    ∀ᶠ u in 𝓝 x, ∀ y, F (u, y) ≠ 0 := by
  have ht : ({x} : Set X) ×ˢ (Set.univ : Set Y) ⊆ {p | F p ≠ 0} := by
    rintro ⟨u,y⟩ ⟨hu, _⟩
    exact (show u = x from hu).symm ▸ h y
  obtain ⟨U, V, hU, _, hx, hv, hUV⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (isOpen_ne_fun hc continuous_const) ht
  filter_upwards [hU.mem_nhds (hx (Set.mem_singleton x))] with u hu y
  exact hUV (show (u,y) ∈ U ×ˢ V from ⟨hu, hv (Set.mem_univ y)⟩)

private lemma close_constant {v : Outside f} (S : Subgroup (FundamentalGroup (Outside f) v))
    (hs : ∀ p : Path v v, PencilLoop p → cl p ∈ S) (γ : Path v v) :
    IsLocallyConstant (fun t : I =>
      ∀ b : Path v (γ t), Along b → cl ((initial γ t).trans b.symm) ∈ S) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  obtain ⟨b, a, ha⟩ := along_exists v (γ t)
  let r (s u : I) := Set.Icc.convexComb t s u
  let F (x : I × I × I) :=
    eval (v.val + a x.2.2 • ((γ (r x.1 x.2.1)).val - v.val)) f
  have hF : Continuous F := by
    refine f.continuous_eval.comp (show Continuous (fun x : I × I × I =>
      v.val + a x.2.2 • ((γ (r x.1 x.2.1)).val - v.val)) from ?_)
    have hr : Continuous (fun x : I × I × I => r x.1 x.2.1) :=
      Set.Icc.continuous_convexComb_prod.comp
        (continuous_const.prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    exact continuous_const.add ((a.continuous.comp (continuous_snd.comp continuous_snd)).smul
      ((continuous_subtype_val.comp (γ.continuous.comp hr)).sub continuous_const))
  have ht : ∀ y, F (t, y) ≠ 0 := by
    rintro ⟨u,w⟩
    change eval (v.val + a w • ((γ (Set.Icc.convexComb t t u)).val - v.val)) f ≠ 0
    rw [Set.Icc.convexComb_eq, ← ha]
    exact (b w).property
  filter_upwards [tube hF t ht] with s hsu
  obtain ⟨c, hc, he⟩ := slide γ a (r s) (Set.Icc.continuous_convexComb t s)
    (fun u w => hsu (u,w))
  let P (u : I) := ∀ q : Path v (γ u), Along q → cl ((initial γ u).trans q.symm) ∈ S
  have h : P (r s 1) ↔ P (r s 0) := by
    unfold P
    rw [close_iff S hs _ (c 1) (hc 1), close_iff S hs _ (c 0) (hc 0), he]
  change P s = P t
  exact propext (by simpa only [r, Set.Icc.convexComb_one, Set.Icc.convexComb_zero] using h)

theorem pencil_generation {v : Outside f} (S : Subgroup (FundamentalGroup (Outside f) v))
    (hs : ∀ p : Path v v, PencilLoop p → cl p ∈ S) :
    ∀ g : FundamentalGroup (Outside f) v, g ∈ S := by
  intro g
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  change cl γ = g at hγ
  subst g
  have h0 : Along (initial γ 0) := by
    obtain ⟨_, z, _⟩ := along_exists v v
    refine ⟨z, fun t => ?_⟩
    change ((γ.subpath 0 0) t).val = _
    rw [Path.subpath_self]
    change (γ 0).val = _
    simp
  have h := (close_constant S hs γ).apply_eq_of_preconnectedSpace 1 0
  have h1 : ∀ b : Path v (γ 1), Along b → cl ((initial γ 1).trans b.symm) ∈ S := by
    rw [h]
    exact fun b hb => hs _ (along_loop h0 hb)
  let b := (Path.refl v).cast rfl γ.target
  have hb : Along b := by
    obtain ⟨_, z, _⟩ := along_exists v v
    exact ⟨z, fun t => by change v.val = v.val + z t • ((γ 1).val - v.val); simp⟩
  have he : (initial γ 1).trans b.symm = γ.trans (Path.refl v) := by
    unfold initial
    rw [Path.subpath_zero_one]
    rfl
  specialize h1 b hb
  rw [he] at h1
  have he' : cl (γ.trans (Path.refl v)) = cl γ :=
    Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk γ)
  rw [he'] at h1
  exact h1

private lemma eval_linear_add (hf : f.IsHomogeneous 1) (x y : Fin n → ℂ) :
    eval (x + y) f = eval x f + eval y f := by
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, rfl⟩
    simp
  · simp
  · intro p q _ _ hp hq
    rw [map_add, hp, hq, map_add, map_add]
    ring
  · intro a p _ hp
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hp, mul_add]

private lemma linear_contract (hf : f.IsHomogeneous 1) (v : Outside f) (p : Path v v)
    (h : winding v (cl p) = 1) : cl p = 1 := by
  have hq : (p.map (value f).continuous).Homotopic (Path.refl (value f v)) := by
    apply Path.Homotopic.Quotient.eq.mp
    change FundamentalGroup.map (value f) v (cl p) = 1
    apply (windAt (logPoint (value f v))).injective
    rw [map_one]
    exact h
  obtain ⟨H⟩ := hq
  have hv : eval v.val f ≠ 0 := v.property
  let A (x : I × I) := (1 - (x.1 : ℂ)) • (p x.2).val
  let W (x : I × I) := A x + (((H x).val - eval (A x) f) / eval v.val f) • v.val
  have hA : Continuous A := by unfold A; fun_prop
  have hW : Continuous W := by
    have hE : Continuous (fun x => eval (A x) f) := f.continuous_eval.comp hA
    exact hA.add ((((continuous_subtype_val.comp H.continuous).sub hE).div_const
      (eval v.val f)).smul continuous_const)
  have hn (x) : eval (W x) f ≠ 0 := by
    unfold W
    rw [eval_linear_add hf, eval_scale hf (((H x).val - eval (A x) f) / eval v.val f) v.val,
      pow_one, div_mul_cancel₀ _ hv,
      add_comm, sub_add_cancel]
    exact (H x).property
  have hfix (s : I) (t : I) (ht : p t = v) (ht' : H (s, t) = value f v) :
      W (s, t) = v.val := by
    change (1 - (s : ℂ)) • (p t).val +
      (((H (s,t)).val - eval ((1 - (s : ℂ)) • (p t).val) f) / eval v.val f) • v.val = _
    rw [ht, ht', eval_scale hf, pow_one, ← add_smul]
    change (1 - (s : ℂ) + (eval v.val f - (1 - (s : ℂ)) * eval v.val f) / eval v.val f)
      • v.val = _
    have he : 1 - (s : ℂ) + (eval v.val f - (1 - (s : ℂ)) * eval v.val f) /
        eval v.val f = 1 := by field_simp; ring
    rw [he, one_smul]
  have hp : p.Homotopic (Path.refl v) := by
    refine ⟨{ toFun := fun x => ⟨W x, hn x⟩
              continuous_toFun := hW.subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      apply Subtype.ext
      change W (0,t) = (p t).val
      have he : (H (0,t)).val = eval (p t).val f := congrArg Subtype.val (H.apply_zero t)
      unfold W
      rw [he]
      simp [A]
    · intro t
      apply Subtype.ext
      change W (1,t) = v.val
      have he : (H (1,t)).val = eval v.val f := congrArg Subtype.val (H.apply_one t)
      have hzero : eval (0 : Fin n → ℂ) f = 0 := by
        simpa using eval_scale hf 0 v.val
      unfold W
      rw [he]
      have ha : A (1,t) = 0 := by simp [A]
      rw [ha, hzero, sub_zero, div_self hv, one_smul, zero_add]
    · intro s t ht
      apply Subtype.ext
      change W (s,t) = (p t).val
      rcases ht with rfl | rfl
      · exact (hfix s 0 p.source (H.source s)).trans (congrArg Subtype.val p.source.symm)
      · exact (hfix s 1 p.target (H.target s)).trans (congrArg Subtype.val p.target.symm)
  exact Path.Homotopic.Quotient.eq.mpr hp

theorem kernel_linear (hf : f.IsHomogeneous 1) (v : Outside f) :
    (winding v).ker = commutator (FundamentalGroup (Outside f) v) := by
  refine le_antisymm ?_ (Abelianization.commutator_subset_ker _)
  intro g hg
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  change cl p = g at hp
  subst g
  rw [linear_contract hf v p (MonoidHom.mem_ker.mp hg)]
  exact Subgroup.one_mem _

private lemma cyclic_kernel {G : Type} [Group G] (φ : G →* Multiplicative ℤ) (m : G)
    (hm : φ m = Multiplicative.ofAdd 1)
    (h : ∀ g : G, Abelianization.of g ∈ Subgroup.zpowers (Abelianization.of m)) :
    φ.ker = commutator G := by
  refine le_antisymm ?_ (Abelianization.commutator_subset_ker _)
  intro g hg
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h g)
  have he := congrArg (Abelianization.lift φ) hk
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of,
    hm, MonoidHom.mem_ker.mp hg] at he
  have hk0 : k = 0 := by
    have h' := congrArg Multiplicative.toAdd he
    simpa only [toAdd_zpow, toAdd_ofAdd, Int.zsmul_eq_mul, mul_one, toAdd_one] using h'
  rw [hk0, zpow_zero] at hk
  rw [← Abelianization.ker_of]
  exact MonoidHom.mem_ker.mpr hk.symm

theorem kernel_of_pencil {v : Outside f} (m : FundamentalGroup (Outside f) v)
    (hm : winding v m = Multiplicative.ofAdd 1)
    (h : ∀ p : Path v v, PencilLoop p →
      Abelianization.of (cl p) ∈ Subgroup.zpowers (Abelianization.of m)) :
    (winding v).ker = commutator (FundamentalGroup (Outside f) v) :=
  cyclic_kernel _ m hm (pencil_generation
    ((Subgroup.zpowers (Abelianization.of m)).comap Abelianization.of) h)

-- Only a dense set of directions needs to be tested. The parameter loop
-- stays fixed during the deformation, even when two roots coalesce.
theorem perturb_line (v : Outside f) {D : Set (Fin n → ℂ)} (hD : Dense D)
    (p : Path v v) (hp : PencilLoop p) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ D) (q : Path v v) (z : Path (0 : ℂ) 0),
      (∀ t, (q t).val = v.val + z t • w) ∧ cl p = cl q := by
  obtain ⟨w, z, hz⟩ := hp
  let F (x : (Fin n → ℂ) × I) := eval (v.val + z x.2 • x.1) f
  have hF : Continuous F := f.continuous_eval.comp
    (continuous_const.add ((z.continuous.comp continuous_snd).smul continuous_fst))
  have ht : ∀ t, F (w,t) ≠ 0 := by
    intro t
    change eval (v.val + z t • w) f ≠ 0
    rw [← hz]
    exact (p t).property
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (tube hF w ht)
  obtain ⟨u, hu, hu'⟩ := hD.inter_nhds_nonempty (Metric.ball_mem_nhds w hr)
  obtain ⟨a, ha⟩ := (Metric.isPathConnected_ball hr).joinedIn w
    (Metric.mem_ball_self hr) u hu'
  have hn (s t : I) : eval (v.val + z t • a s) f ≠ 0 :=
    hsub (ha s) t
  let q : Path v v :=
    { toFun := fun t => ⟨v.val + z t • a 1, hn 1 t⟩
      continuous_toFun := (continuous_const.add (z.continuous.smul continuous_const)).subtype_mk _
      source' := Subtype.ext (by change v.val + z 0 • a 1 = v.val; simp)
      target' := Subtype.ext (by change v.val + z 1 • a 1 = v.val; simp) }
  refine ⟨u, hu, q, z, ?_, ?_⟩
  · intro t
    change v.val + z t • a 1 = _
    rw [a.target]
  · have h : p.Homotopic q := by
      refine ⟨{ toFun := fun x => ⟨v.val + z x.2 • a x.1, hn x.1 x.2⟩
                continuous_toFun := (continuous_const.add
                  ((z.continuous.comp continuous_snd).smul
                    (a.continuous.comp continuous_fst))).subtype_mk _
                map_zero_left := ?_
                map_one_left := fun _ => rfl
                prop' := ?_ }⟩
      · intro t
        apply Subtype.ext
        change v.val + z t • a 0 = (p t).val
        rw [a.source, hz]
      · intro s t ht'
        apply Subtype.ext
        change v.val + z t • a s = (p t).val
        rcases ht' with rfl | rfl <;> simp
    exact Path.Homotopic.Quotient.eq.mpr h

def MeridianCondition : Prop :=
  ∀ (n d : ℕ) (f : MvPolynomial (Fin n) ℂ), 3 ≤ n → 1 < d →
    Irreducible f → f.IsHomogeneous d → ∀ v : Outside f,
    ∃ m : FundamentalGroup (Outside f) v, winding v m = Multiplicative.ofAdd 1 ∧
      Dense {w : Fin n → ℂ | ∀ (q : Path v v) (z : Path (0 : ℂ) 0),
        (∀ t, (q t).val = v.val + z t • w) →
        Abelianization.of (cl q) ∈ Subgroup.zpowers (Abelianization.of m)}

theorem h2_of_meridians (h : MeridianCondition) : OMA.R_mo_199606_R2.H2 := by
  intro n d f hn hi hf v γ hγ
  refine ⟨winding v, winding_surjective hi hf v, ?_, ?_⟩
  · have hpos : 1 ≤ d := positive_degree hi hf
    rcases hpos.eq_or_lt with hd | hd
    · subst d
      exact kernel_linear hf v
    · obtain ⟨m, hm, hD⟩ := h n d f hn hd hi hf v
      apply kernel_of_pencil m hm
      intro p hp
      obtain ⟨w, hw, q, z, hz, he⟩ := perturb_line v hD p hp
      rw [he]
      exact hw q z hz
  · rw [winding_scalar hf v γ hγ, toAdd_ofAdd, Int.natAbs_natCast]


section Projection

private abbrev Vec (n : ℕ) := Fin n → ℂ
private abbrev R (n : ℕ) := MvPolynomial (Fin n) ℂ

private def shift (v : Vec n) : R n →+* Polynomial (R n) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.C (C (v i)) * Polynomial.X)

private lemma shift_C (v : Vec n) (x : ℂ) :
    shift v (C x) = Polynomial.C (C x) := eval₂Hom_C ..

private lemma shift_X (v : Vec n) (i : Fin n) :
    shift v (X i) = Polynomial.C (X i) + Polynomial.C (C (v i)) * Polynomial.X :=
  eval₂Hom_X' ..

private def shear (v : Vec n) : Polynomial (R n) →+* Polynomial (R n) :=
  Polynomial.eval₂RingHom (shift v) Polynomial.X

private lemma shear_C (v : Vec n) (p : R n) : shear v (Polynomial.C p) = shift v p :=
  Polynomial.eval₂_C ..

private lemma shear_X (v : Vec n) : shear v Polynomial.X = Polynomial.X :=
  Polynomial.eval₂_X ..

private lemma shear_inverse (v : Vec n) : Function.LeftInverse (shear (-v)) (shear v) := by
  have e : (shear (-v)).comp (shift v) = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, shift_C, shear_C, shift_C]
    · intro i
      rw [RingHom.comp_apply, shift_X, map_add, map_mul, shear_C, shear_C, shear_X,
        shift_X, shift_C, Pi.neg_apply, map_neg, map_neg]
      ring
  have h : (shear (-v)).comp (shear v) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, shear_C]
      exact DFunLike.congr_fun e a
    · rw [RingHom.comp_apply, shear_X, shear_X, RingHom.id_apply]
  exact fun p => DFunLike.congr_fun h p

private lemma shift_irreducible (v : Vec n) (hi : Irreducible f) :
    Irreducible (shift v f) := by
  let e : Polynomial (R n) ≃+* Polynomial (R n) :=
    { shear v with
      invFun := shear (-v)
      left_inv := shear_inverse v
      right_inv := by
        intro p
        change shear v (shear (-v) p) = p
        simpa only [neg_neg] using shear_inverse (-v) p }
  rw [← shear_C]
  change Irreducible (e (Polynomial.C f))
  rw [MulEquiv.irreducible_iff e]
  exact (Polynomial.prime_C_iff.mpr hi.prime).irreducible

private lemma eval_shift (v w : Vec n) (p : R n) (s : ℂ) :
    ((shift v p).map (eval w)).eval s = eval (w + s • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift_C]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, shift_X, eval_X,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm s]

private def Leading (v : Vec n) (p : R n) (k : ℕ) : Prop :=
  (shift v p).natDegree ≤ k ∧ (shift v p).coeff k = C (eval v p)

private lemma leading_mono (v : Vec n) (m : Fin n →₀ ℕ) (c : ℂ) :
    ∃ k, (monomial m c).IsHomogeneous k ∧ Leading v (monomial m c) k := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun p : R n => ∃ k, p.IsHomogeneous k ∧ Leading v p k) ?_ ?_ m c
  · intro a
    refine ⟨0, isHomogeneous_C (Fin n) a, ?_⟩
    simp [Leading, shift_C]
  · rintro p i ⟨k, hk, hle, he⟩
    have hX : (shift v (X i)).natDegree ≤ 1 := by
      rw [shift_X]
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    refine ⟨k + 1, hk.mul (isHomogeneous_X (R := ℂ) i), ?_, ?_⟩
    · rw [map_mul]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hle hX)
    · rw [map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hle hX, he, shift_X]
      simp

private lemma leading_shift (v : Vec n) (hf : f.IsHomogeneous d) : Leading v f d := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp [Leading]
  | add p q _ _ hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact Polynomial.natDegree_add_le_of_degree_le hp.1 hq.1
    · rw [map_add, Polynomial.coeff_add, hp.2, hq.2, map_add, map_add]
  | monomial m a hm =>
    by_cases h : (monomial m a : R n) = 0
    · rw [h]
      simp [Leading]
    obtain ⟨k, hk, hl⟩ := leading_mono v m a
    have hd : (monomial m a : R n).IsHomogeneous d :=
      isWeightedHomogeneous_monomial _ m a hm
    have he : k = d := (hk.totalDegree h).symm.trans (hd.totalDegree h)
    exact he ▸ hl

private def pencil (v : Outside f) :=
  Polynomial.C (C ((eval v.val f)⁻¹)) * shift v.val f

private lemma pencil_eval (v : Outside f) (w : Vec n) (s : ℂ) :
    ((pencil v).map (eval w)).eval s = (eval v.val f)⁻¹ * eval (w + s • v.val) f := by
  rw [pencil, Polynomial.map_mul, Polynomial.map_C, eval_C, Polynomial.eval_C_mul, eval_shift]

private lemma pencil_monic (v : Outside f) (hf : f.IsHomogeneous d) :
    (pencil v).Monic ∧ (pencil v).natDegree = d := by
  obtain ⟨hl, he⟩ := leading_shift v.val hf
  have hle : (pencil v).natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hl
  have hc : (pencil v).coeff d = 1 := by
    rw [pencil, Polynomial.coeff_C_mul, he, ← map_mul, inv_mul_cancel₀
      (show eval v.val f ≠ 0 from v.property), map_one]
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle hc,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

private lemma pencil_irreducible (v : Outside f) (hi : Irreducible f) :
    Irreducible (pencil v) := by
  have hu : IsUnit (eval v.val f)⁻¹ :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero v.property)
  have hu' := (hu.map (C : ℂ →+* R n)).map Polynomial.C
  rw [pencil, mul_comm, irreducible_mul_isUnit hu']
  exact shift_irreducible _ hi

private lemma separating_polynomial {Q : Polynomial (R n)} (hm : Q.Monic)
    (hi : Irreducible Q) (hd : Q.natDegree ≠ 0) :
    ∃ D : R n, D ≠ 0 ∧ ∀ w, eval w D ≠ 0 → (Q.map (eval w)).Separable := by
  let K := FractionRing (R n)
  let ι := algebraMap (R n) K
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hk : Irreducible (Q.map ι) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := K) hm).mp hi
  have hcop : IsCoprime (Q.map ι) (Q.derivative.map ι) := by
    rw [← Polynomial.derivative_map]
    exact hk.separable
  let D := Q.resultant Q.derivative Q.natDegree Q.derivative.natDegree
  have hD : D ≠ 0 := by
    intro he
    apply Polynomial.resultant_ne_zero _ _ hcop
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map]
    exact (congrArg ι he).trans (map_zero ι)
  refine ⟨D, hD, fun w hw => ?_⟩
  obtain ⟨p,q,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant Q Q.derivative
    le_rfl le_rfl (Or.inl hd)
  have he' := congrArg (Polynomial.map (eval w)) he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at he'
  let c := Polynomial.C ((eval w D)⁻¹)
  refine ⟨c * p.map (eval w), c * q.map (eval w), ?_⟩
  rw [Polynomial.derivative_map]
  calc
    _ = c * (Q.map (eval w) * p.map (eval w) +
        Q.derivative.map (eval w) * q.map (eval w)) := by ring
    _ = c * Polynomial.C (eval w D) := congrArg (c * ·) he'
    _ = 1 := by unfold c; rw [← map_mul, inv_mul_cancel₀ hw, map_one]

private lemma eval_dense {D : R n} (hd : D ≠ 0) : Dense {w | eval w D ≠ 0} := by
  obtain ⟨b,hb⟩ : ∃ b, eval b D ≠ 0 := by
    by_contra! h
    exact hd (MvPolynomial.funext fun w => by rw [h, map_zero])
  intro x
  let L := fun z : ℂ => x + z • (b - x)
  obtain ⟨p,hp⟩ := line_poly x (b-x) D
  have hne : p ≠ 0 := by
    intro e
    apply hb
    simpa [e] using (hp 1).symm
  have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have ha := ((Polynomial.finite_setOfPred_isRoot hne).countable.dense_compl ℂ) 0
  have hz : L 0 = x := by simp [L]
  rw [← hz]
  refine closure_mono ?_ (mem_closure_image hc.continuousAt ha)
  rintro _ ⟨z,hz',rfl⟩
  change eval (x + z • (b-x)) D ≠ 0
  rw [← hp]
  exact hz'

theorem generic_pencil (v : Outside f) (hi : Irreducible f) (hf : f.IsHomogeneous d) :
    ∃ D : R n, D ≠ 0 ∧ Dense {w | eval w D ≠ 0} ∧
      ∀ w, eval w D ≠ 0 → eval w f ≠ 0 ∧ ((pencil v).map (eval w)).Separable := by
  obtain ⟨hm,hdeg⟩ := pencil_monic v hf
  obtain ⟨D,hD,h⟩ := separating_polynomial hm (pencil_irreducible v hi)
    (by rw [hdeg]; exact (positive_degree hi hf).ne')
  have e := mul_ne_zero hi.ne_zero hD
  refine ⟨f * D,e,eval_dense e,fun w hw => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hw
  exact ⟨hw.1,h w hw.2⟩

end Projection

section Extension

open Filter

private def Grows (g : ℂ → ℂ) (k : ℕ) :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖g z‖ ≤ M * (max 1 ‖z‖) ^ k

private lemma grow_update {g : ℂ → ℂ} {k : ℕ} (hg : Grows g k) (a b : ℂ) :
    Grows (Function.update g a b) k := by
  obtain ⟨M,hM,h⟩ := hg
  refine ⟨M + ‖b‖,by positivity,fun z => ?_⟩
  have ht := one_le_pow₀ (le_max_left (1 : ℝ) ‖z‖) (n := k)
  rw [add_mul]
  by_cases hz : z = a
  · subst z
    rw [Function.update_self]
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (norm_nonneg _) ht)
  rw [Function.update_of_ne hz]
  exact (h z).trans (le_add_of_nonneg_right (by positivity))

private lemma fill_holes {s : Set ℂ} (hs : s.Finite) {g : ℂ → ℂ} {k : ℕ}
    (hd : ∀ z ∉ s, DifferentiableAt ℂ g z) (hg : Grows g k) :
    ∃ h, Differentiable ℂ h ∧ Grows h k ∧ ∀ z ∉ s, h z = g z := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing g with
  | empty => exact ⟨g,fun z => hd z (by simp),hg,fun _ _ => rfl⟩
  | @insert a s ha hs ih =>
    let U := sᶜ ∩ Metric.ball a 1
    have hU : U ∈ 𝓝 a := inter_mem (hs.isClosed.isOpen_compl.mem_nhds ha)
      (Metric.ball_mem_nhds a one_pos)
    have hh : DifferentiableOn ℂ g (U \ {a}) :=
      fun z hz => (hd z (by
        rintro (h|h)
        · exact hz.2 h
        · exact hz.1.1 h)).differentiableWithinAt
    have hb : BddAbove ((norm ∘ g) '' (U \ {a})) := by
      obtain ⟨M,hM,h⟩ := hg
      refine ⟨M * (1 + ‖a‖) ^ k, ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      apply (h z).trans
      apply mul_le_mul_of_nonneg_left _ hM
      apply pow_le_pow_left₀ (by positivity)
      refine max_le (by simp) ?_
      apply (norm_le_norm_sub_add z a).trans
      exact add_le_add (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz.1.2).le) le_rfl
    let b := limUnder (𝓝[≠] a) g
    have hf : ∀ z ∉ s, DifferentiableAt ℂ (Function.update g a b) z := by
      intro z hz
      by_cases he : z = a
      · subst z
        exact (Complex.differentiableOn_update_limUnder_of_bddAbove hU hh hb).differentiableAt hU
      · apply (hd z (by simp [he,hz])).congr_of_eventuallyEq
        filter_upwards [isOpen_ne.mem_nhds he] with w hw
        exact Function.update_of_ne hw _ _
    obtain ⟨h,hd',hg',he'⟩ := ih hf (grow_update hg a b)
    refine ⟨h,hd',hg',fun z hz => ?_⟩
    simp only [Set.mem_insert_iff, not_or] at hz
    rw [he' z hz.2, Function.update_of_ne hz.1]

private lemma entire_poly {g : ℂ → ℂ} {k : ℕ} (hd : Differentiable ℂ g)
    (hg : Grows g k) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ ∀ z, p.eval z = g z := by
  induction k generalizing g with
  | zero =>
    obtain ⟨M,_,h⟩ := hg
    have hb : Bornology.IsBounded (Set.range g) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
      rintro _ ⟨z,rfl⟩
      simpa using h z
    exact ⟨Polynomial.C (g 0), by simp, fun z => by
      rw [Polynomial.eval_C]; exact hd.apply_eq_apply_of_bounded hb 0 z⟩
  | succ k ih =>
    have he : Differentiable ℂ (dslope g 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (c := (0 : ℂ)) univ_mem).mpr hd.differentiableOn)
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      he.continuous.continuousOn
    obtain ⟨M,hM,h⟩ := hg
    have hb : Grows (dslope g 0) k := by
      refine ⟨max B (M + ‖g 0‖), le_max_of_le_right (by positivity), fun z => ?_⟩
      rcases le_total ‖z‖ 1 with hz|hz
      · rw [max_eq_left hz, one_pow, mul_one]
        exact (hB z (by simpa using hz)).trans (le_max_left _ _)
      rw [max_eq_right hz]
      have hz' := zero_lt_one.trans_le hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B (M + ‖g 0‖))
        (pow_nonneg (norm_nonneg z) k))
      refine le_of_mul_le_mul_left ?_ hz'
      have hh := sub_smul_dslope g 0 z
      rw [sub_zero, smul_eq_mul] at hh
      rw [← norm_mul, hh]
      have ht := h z
      rw [max_eq_right hz] at ht
      calc
        _ ≤ ‖g z‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ M * ‖z‖ ^ (k + 1) + ‖g 0‖ * ‖z‖ ^ (k + 1) :=
          add_le_add ht (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
        _ = _ := by ring
    obtain ⟨p,hp,he'⟩ := ih he hb
    refine ⟨Polynomial.C (g 0) + p * Polynomial.X, ?_, fun z => ?_⟩
    · apply Polynomial.natDegree_add_le_of_degree_le (by simp)
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp (by simp))
    · have hh := sub_smul_dslope g 0 z
      rw [sub_zero, smul_eq_mul] at hh
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul_X, he', mul_comm, hh,
        add_sub_cancel]

private lemma extend_line {D : R n} {G : Vec n → ℂ} {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ w, eval w D ≠ 0 → DifferentiableAt ℂ G w ∧ ‖G w‖ ≤ M * ‖w‖ ^ k)
    (x y : Vec n) (hx : eval x D ≠ 0) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧
      ∀ z, eval (x + z • y) D ≠ 0 → p.eval z = G (x + z • y) := by
  classical
  let L : ℂ → Vec n := fun z => x + z • y
  let g : ℂ → ℂ := fun z => if eval (L z) D = 0 then 0 else G (L z)
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  obtain ⟨q,hq⟩ := line_poly x y D
  have hn : q ≠ 0 := fun e => hx (by simpa [e] using (hq 0).symm)
  have hh : ∀ z ∉ {z | q.IsRoot z}, DifferentiableAt ℂ g z := by
    intro z hz
    have he : eval (L z) D ≠ 0 := (hq z) ▸ (show q.eval z ≠ 0 from hz)
    apply ((hg _ he).1.comp z (hl z)).congr_of_eventuallyEq
    filter_upwards [(D.continuous_eval.comp hl.continuous).continuousAt.eventually_ne he]
      with a ha
    exact if_neg ha
  have hb : Grows g k := by
    refine ⟨M * (‖x‖ + ‖y‖) ^ k,by positivity, fun z => ?_⟩
    unfold g
    split_ifs with hz
    · rw [norm_zero]; positivity
    rw [mul_assoc, ← mul_pow]
    apply (hg _ hz).2.trans
    apply mul_le_mul_of_nonneg_left _ hM
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_add_le x (z • y)).trans
    rw [norm_smul, add_mul, mul_comm ‖z‖]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
  obtain ⟨h,hd,hb',he⟩ := fill_holes (Polynomial.finite_setOfPred_isRoot hn) hh hb
  obtain ⟨p,hp,hp'⟩ := entire_poly hd hb'
  refine ⟨p,hp,fun z hz => ?_⟩
  have hne : q.eval z ≠ 0 := by rw [hq]; exact hz
  rw [hp',he z hne]
  exact if_neg hz

private lemma box_poly (G : Vec n → ℂ) (k : ℕ) (a : Vec n) (r : ℝ) (hr : 0 < r)
    (h : ∀ x : Vec n, (∀ i, dist (x i) (a i) < r) → ∀ y : Vec n,
      ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ ∀ z : ℂ,
        (∀ i, dist ((x + z • y) i) (a i) < r) → p.eval z = G (x + z • y)) :
    ∃ P : R n, ∀ x, (∀ i, dist (x i) (a i) < r) → eval x P = G x := by
  classical
  let B (x : Vec n) := ∀ i, dist (x i) (a i) < r
  have ha : B a := by intro i; simpa using hr
  obtain ⟨T,hT,ht⟩ := (infinite_of_mem_nhds (0 : ℂ)
    (Metric.ball_mem_nhds _ hr)).exists_subset_card_eq (k+1)
  let mix (s : Finset (Fin n)) (x b : Vec n) : Vec n := fun i => if i ∈ s then x i else b i
  have hm (s : Finset (Fin n)) {x b : Vec n} (hx : B x) (hb : B b) :
      B (mix s x b) := by
    intro i
    unfold mix
    split_ifs
    · exact hx i
    · exact hb i
  have aux (s : Finset (Fin n)) (b : Vec n) (hb : B b) :
      ∃ P : R n, ∀ x, B x → eval x P = G (mix s x b) := by
    induction s using Finset.induction_on generalizing b with
    | empty =>
      exact ⟨C (G b),fun x _ => by simp [mix]⟩
    | @insert i s hi ih =>
      let b' (z : ℂ) := Function.update b i (a i + z)
      have hb' (z) (hz : z ∈ T) : B (b' z) := by
        intro j
        by_cases hj : j = i
        · subst j
          have he : dist z 0 < r := hT hz
          simpa [b',dist_eq_norm] using he
        · simpa [b',hj] using hb j
      choose P hP using fun z hz => ih (b' z) (hb' z hz)
      let Q (z : ℂ) := if hz : z ∈ T then P z hz else 0
      let L (z : ℂ) := Polynomial.eval₂ C (X i - C (a i)) (Lagrange.basis T id z)
      refine ⟨∑ z ∈ T, Q z * L z,fun x hx => ?_⟩
      let u := mix s x (b' 0)
      let e : Vec n := Pi.single i 1
      have hu : B u := by
        apply hm s hx
        intro j
        by_cases hj : j = i
        · subst j; simpa [b'] using hr
        · simpa [b',hj] using hb j
      have he (z : ℂ) : u + z • e = mix s x (b' z) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [u,e,mix,b',hi]
        · simp [u,e,mix,b',hj]
      have hlast : u + (x i - a i) • e = mix (insert i s) x b := by
        rw [he]
        funext j
        by_cases hj : j = i
        · subst j; simp [mix,b',hi]
        · simp [mix,b',hj]
      obtain ⟨p,hp,hp'⟩ := h u hu e
      have hdeg : p.degree < (T.card : WithBot ℕ) := by
        apply Polynomial.degree_le_natDegree.trans_lt
        exact WithBot.coe_lt_coe.mpr (by rw [ht]; exact Nat.lt_succ_of_le hp)
      have hint : p = Lagrange.interpolate T id (fun z => eval x (Q z)) := by
        refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id (T : Set ℂ)) hdeg ?_
        intro z hz
        have hmem : B (u + z • e) := by rw [he]; exact hm s hx (hb' z hz)
        change p.eval z = _
        rw [hp' z hmem,he,show Q z = P z hz from dif_pos hz,hP z hz x hx]
      have hL (z) : eval x (L z) = (Lagrange.basis T id z).eval (x i - a i) := by
        unfold L
        rw [Polynomial.hom_eval₂, map_sub, eval_X, eval_C]
        have hid : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C ..
        rw [hid, Polynomial.eval₂_id]
      have hl : B (u + (x i - a i) • e) := by rw [hlast]; exact hm _ hx hb
      have hend := hp' _ hl
      rw [hlast,hint,Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at hend
      simp only [map_sum,map_mul,hL,Polynomial.eval_C_mul] at hend ⊢
      exact hend
  obtain ⟨P,hP⟩ := aux Finset.univ a ha
  exact ⟨P,fun x hx => by simpa [mix] using hP x hx⟩

private lemma algebraize {D : R n} {G : Vec n → ℂ} {k : ℕ} {M : ℝ}
    (hD : D ≠ 0) (hM : 0 ≤ M)
    (hg : ∀ w, eval w D ≠ 0 → DifferentiableAt ℂ G w ∧ ‖G w‖ ≤ M * ‖w‖ ^ k) :
    ∃ P : R n, ∀ w, eval w D ≠ 0 → eval w P = G w := by
  obtain ⟨a,ha⟩ := (eval_dense hD).nonempty
  have ho : IsOpen {w | eval w D ≠ 0} := isOpen_ne_fun D.continuous_eval continuous_const
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho a ha
  have hb (x : Vec n) : x ∈ Metric.ball a r ↔ ∀ i, dist (x i) (a i) < r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
  obtain ⟨P,hP⟩ := box_poly G k a r hr (fun x hx y => by
    obtain ⟨p,hp,he⟩ := extend_line hM hg x y (hsub ((hb x).mpr hx))
    exact ⟨p,hp,fun z hz => he z (hsub ((hb _).mpr hz))⟩)
  refine ⟨P,fun w hw => ?_⟩
  obtain ⟨p,_,hp⟩ := extend_line hM hg a (w-a) ha
  obtain ⟨q,hq⟩ := line_poly a (w-a) P
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℂ)
    have hc : Continuous (fun z : ℂ => a + z • (w-a)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (show a + (0 : ℂ) • (w-a) ∈ Metric.ball a r by
        simpa using hr))] with z hz
    exact (hp z (hsub hz)).trans ((hP _ ((hb _).mp hz)).symm.trans (hq z).symm)
  have hh := hp 1 (by simpa using hw)
  rw [he,hq] at hh
  simpa using hh

end Extension


section Sheets

open Filter Classical

private abbrev fiber (v : Outside f) (w : Vec n) := (pencil v).map (eval w)
private def sheets (v : Outside f) (w : Vec n) := (fiber v w).roots.toFinset

private lemma sheet_iff (hf : f.IsHomogeneous d) (v : Outside f) (w : Vec n) (s : ℂ) :
    s ∈ sheets v w ↔ (fiber v w).eval s = 0 := by
  rw [sheets, Multiset.mem_toFinset, Polynomial.mem_roots
    (((pencil_monic v hf).1.map (eval w)).ne_zero)]
  rfl

private lemma sheet_count (hf : f.IsHomogeneous d) (v : Outside f) (w : Vec n)
    (hw : (fiber v w).Separable) : (sheets v w).card = d := by
  obtain ⟨hm,hd⟩ := pencil_monic v hf
  rw [sheets, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hw),
    ← (IsAlgClosed.splits (fiber v w)).natDegree_eq_card_roots, fiber, hm.natDegree_map, hd]

private lemma sheet_prod (hf : f.IsHomogeneous d) (v : Outside f) (w : Vec n)
    (hw : (fiber v w).Separable) :
    (∏ s ∈ sheets v w, -s) = (eval v.val f)⁻¹ * eval w f := by
  have he := (IsAlgClosed.splits (fiber v w)).eval_eq_prod_roots_of_monic
    ((pencil_monic v hf).1.map (eval w)) 0
  rw [show (fiber v w).eval 0 = _ from pencil_eval v w 0, zero_smul, add_zero] at he
  rw [he]
  change ((sheets v w).val.map (fun s => -s)).prod = _
  rw [sheets, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hw)]
  simp only [zero_sub]

private lemma eval_smooth (p : R n) : ContDiff ℂ 1 (fun w => eval w p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

private lemma sheet_at (hf : f.IsHomogeneous d) (v : Outside f) {w : Vec n}
    (hw : (fiber v w).Separable) (s : ℂ) (hs : s ∈ sheets v w) :
    ∃ g : Vec n → ℂ, g w = s ∧ DifferentiableAt ℂ g w ∧
      (∀ᶠ x in 𝓝 w, g x ∈ sheets v x) ∧
      (∀ᶠ x in 𝓝 w, ContinuousAt g x) ∧
      ∀ᶠ x in 𝓝 (w,s), x.2 ∈ sheets v x.1 ↔ g x.1 = x.2 := by
  let F (x : Vec n × ℂ) := (fiber v x.1).eval x.2
  have hc : ContDiff ℂ 1 F := by
    have he : F = fun x : Vec n × ℂ =>
        (eval v.val f)⁻¹ * eval (x.1 + x.2 • v.val) f :=
      funext fun x => pencil_eval v x.1 x.2
    rw [he]
    exact contDiff_const.mul ((eval_smooth f).comp
      (contDiff_fst.add (contDiff_snd.smul contDiff_const)))
  have hd := hc.hasStrictFDerivAt (x := (w,s)) one_ne_zero
  have h0 : F (w,s) = 0 := (sheet_iff hf v w s).mp hs
  have hn : (fiber v w).derivative.eval s ≠ 0 :=
    hw.eval₂_derivative_ne_zero (RingHom.id ℂ) h0
  have hp := ((fiber v w).hasStrictDerivAt s).hasStrictFDerivAt_equiv hn
  have hi : (fderiv ℂ F (w,s) ∘L ContinuousLinearMap.inr ℂ (Vec n) ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn),
      hp.hasFDerivAt.unique (hd.hasFDerivAt.comp s (hasFDerivAt_prodMk_right w s))⟩
  have h := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  refine ⟨hd.implicitFunctionOfProdDomain hi, h.self_of_nhds.mp rfl,
    (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.differentiableAt, ?_, ?_, ?_⟩
  · filter_upwards [hd.eventually_apply_implicitFunctionOfProdDomain hi] with x hx
    exact (sheet_iff hf _ _ _).mpr (hx.trans h0)
  · let φ := hd.implicitFunctionDataOfProdDomain hi
    let i : Vec n → ℂ × Vec n := fun y => (F (w,s),y)
    have ci : Continuous i := continuous_const.prodMk continuous_id
    have hm : i w ∈ φ.toOpenPartialHomeomorph.target :=
      φ.map_pt_mem_toOpenPartialHomeomorph_target
    filter_upwards [ci.continuousAt.eventually_mem
      (φ.toOpenPartialHomeomorph.open_target.mem_nhds hm)] with y hy
    exact ((φ.toOpenPartialHomeomorph.continuousAt_symm hy).comp
      (x := y) ci.continuousAt).snd
  · filter_upwards [h] with x hx
    rw [sheet_iff hf, ← h0]
    exact hx

private def Stable (v : Outside f) (D : R n) (P : Vec n → ℂ → Prop) :=
  ∀ w, eval w D ≠ 0 → ∀ s ∈ sheets v w, ∀ᶠ x in 𝓝 (w,s),
    x.2 ∈ sheets v x.1 → (P x.1 x.2 ↔ P w s)

private def part (v : Outside f) (P : Vec n → ℂ → Prop) (w : Vec n) :=
  (sheets v w).filter (P w)

private lemma enumerate_part {v : Outside f} {D : R n} {P : Vec n → ℂ → Prop}
    (hf : f.IsHomogeneous d) (hp : Stable v D P)
    (hs : ∀ w, eval w D ≠ 0 → (fiber v w).Separable)
    {w : Vec n} (hw : eval w D ≠ 0) :
    ∃ g : ℂ → Vec n → ℂ, (∀ s ∈ sheets v w, DifferentiableAt ℂ (g s) w) ∧
      ∀ᶠ x in 𝓝 w, Set.InjOn (fun s => g s x) ↑(sheets v w) ∧
        part v P x = (part v P w).image (fun s => g s x) := by
  choose! g hg using sheet_at hf v (hs w hw)
  refine ⟨g,fun s h => (hg s h).2.1,?_⟩
  have hgood : ∀ᶠ x in 𝓝 w, ∀ s ∈ sheets v w,
      g s x ∈ sheets v x ∧ (P x (g s x) ↔ P w s) := by
    refine (eventually_all_finset _).mpr fun s h => ?_
    have ht : Tendsto (fun x => (x,g s x)) (𝓝 w) (𝓝 (w,s)) :=
      tendsto_id.prodMk_nhds (by
        simpa only [(hg s h).1] using (hg s h).2.1.continuousAt.tendsto)
    filter_upwards [(hg s h).2.2.1,ht.eventually (hp w hw s h)] with x hx hy
    exact ⟨hx,hy hx⟩
  have hin : ∀ᶠ x in 𝓝 w, ∀ s ∈ sheets v w, ∀ t ∈ sheets v w,
      g s x = g t x → s = t := by
    refine (eventually_all_finset _).mpr fun s h =>
      (eventually_all_finset _).mpr fun t ht => ?_
    by_cases he : s = t
    · exact Eventually.of_forall fun _ _ => he
    have hn : g s w - g t w ≠ 0 := by rw [(hg s h).1,(hg t ht).1]; exact sub_ne_zero.mpr he
    filter_upwards [((hg s h).2.1.continuousAt.sub
      (hg t ht).2.1.continuousAt).eventually_ne hn] with x hx
    exact fun e => False.elim (hx (sub_eq_zero.mpr e))
  filter_upwards [hin,hgood,D.continuous_eval.continuousAt.eventually_ne hw] with x hi ha hx
  have hj : Set.InjOn (fun s => g s x) ↑(sheets v w) := fun _ h _ ht => hi _ h _ ht
  have he : (sheets v w).image (fun s => g s x) = sheets v x := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun s h => (ha s h).1
    rw [Finset.card_image_of_injOn hj,sheet_count hf v x (hs x hx),sheet_count hf v w (hs w hw)]
  refine ⟨hj,Finset.ext fun t => ?_⟩
  simp only [part,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨h,hP⟩
    rw [← he] at h
    obtain ⟨s,hs,hgs⟩ := Finset.mem_image.mp h
    have hPg : P x (g s x) := by simpa [hgs] using hP
    exact ⟨s,⟨hs,(ha s hs).2.mp hPg⟩,hgs⟩
  · rintro ⟨s,⟨h,hP⟩,rfl⟩
    exact ⟨(ha s h).1,(ha s h).2.mpr hP⟩

private lemma part_card {v : Outside f} {D : R n} {P : Vec n → ℂ → Prop}
    (hf : f.IsHomogeneous d) (hp : Stable v D P)
    (hs : ∀ w, eval w D ≠ 0 → (fiber v w).Separable) {w x : Vec n}
    (hw : eval w D ≠ 0) (hx : eval x D ≠ 0) : (part v P x).card = (part v P w).card := by
  obtain ⟨a⟩ := outside_joined (f := D) ⟨x,hx⟩ ⟨w,hw⟩
  have hc : IsLocallyConstant (fun t => (part v P (a t).val).card) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    obtain ⟨g,_,he⟩ := enumerate_part hf hp hs (w := (a t).val) (a t).property
    filter_upwards [((continuous_subtype_val.comp a.continuous).tendsto t).eventually he]
      with u hu
    simp only [Function.comp_apply] at hu
    rw [show (part v P (a u).val) =
      (part v P (a t).val).image (fun s => g s (a u).val) from hu.2]
    exact Finset.card_image_of_injOn (hu.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  simpa using hc.apply_eq_of_preconnectedSpace 0 1

private lemma sheet_bound (hf : f.IsHomogeneous d) (v : Outside f) :
    ∃ B : ℝ, 0 < B ∧ ∀ w, ∀ s ∈ sheets v w, ‖s‖ ≤ B * ‖w‖ := by
  have hv : eval v.val f ≠ 0 := v.property
  have ho : IsOpen {x | eval x f ≠ 0} := isOpen_ne_fun f.continuous_eval continuous_const
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho v.val hv
  refine ⟨r⁻¹,inv_pos.mpr hr,fun w s hs => ?_⟩
  by_contra! h
  have hpos : 0 < ‖s‖ := lt_of_le_of_lt (by positivity) h
  have hne := norm_pos_iff.mp hpos
  have hmem : s⁻¹ • w + v.val ∈ Metric.ball v.val r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,norm_inv,
      inv_mul_lt_iff₀ hpos, mul_comm]
    exact (inv_mul_lt_iff₀ hr).mp h
  have he := (sheet_iff hf v w s).mp hs
  rw [fiber,pencil_eval,mul_eq_zero] at he
  apply hr' hmem
  have he' := eval_scale hf s⁻¹ (w + s • v.val)
  rwa [smul_add,inv_smul_smul₀ hne,he.resolve_left (inv_ne_zero hv),mul_zero] at he'

private def factorValue (v : Outside f) (P : Vec n → ℂ → Prop) (w : Vec n) :=
  ∏ s ∈ part v P w, -s

private lemma part_diff {v : Outside f} {D : R n} {P : Vec n → ℂ → Prop}
    (hf : f.IsHomogeneous d) (hp : Stable v D P)
    (hs : ∀ w, eval w D ≠ 0 → (fiber v w).Separable)
    {w : Vec n} (hw : eval w D ≠ 0) : DifferentiableAt ℂ (factorValue v P) w := by
  obtain ⟨g,hg,he⟩ := enumerate_part hf hp hs hw
  have aux (T : Finset ℂ) (ht : T ⊆ sheets v w) :
      DifferentiableAt ℂ (fun x => ∏ s ∈ T, -g s x) w := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiableAt_const _
    | @insert s T h ih =>
      simp only [Finset.prod_insert h]
      exact (hg s (ht (Finset.mem_insert_self ..))).neg.mul
        (ih (Finset.Subset.trans (Finset.subset_insert ..) ht))
  apply (aux (part v P w) (Finset.filter_subset _ _)).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  unfold factorValue
  rw [hx.2]
  exact Finset.prod_image (s := part v P w) (g := fun s => g s x)
    (f := fun s => -s) (hx.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))

private lemma nonunit_factor {v : Outside f} {D : R n} {P : Vec n → ℂ → Prop}
    (hf : f.IsHomogeneous d) (hp : Stable v D P)
    (hs : ∀ w, eval w D ≠ 0 → (fiber v w).Separable)
    {w : Vec n} (hw : eval w D ≠ 0) (hne : (part v P w).Nonempty) :
    ∃ p : R n, ¬ IsUnit p ∧ ∀ x, eval x D ≠ 0 → eval x p = factorValue v P x := by
  have hD : D ≠ 0 := fun h => hw (by rw [h,map_zero])
  let k := (part v P w).card
  have hk : k ≠ 0 := (Finset.card_pos.mpr hne).ne'
  obtain ⟨B,hB,hb⟩ := sheet_bound hf v
  have h (x) (hx : eval x D ≠ 0) : ‖factorValue v P x‖ ≤ B ^ k * ‖x‖ ^ k := by
    rw [factorValue,norm_prod,← mul_pow]
    calc
      _ ≤ ∏ _s ∈ part v P x, B * ‖x‖ :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun s h => by
          rw [norm_neg]; exact hb _ _ (Finset.mem_filter.mp h).1
      _ = _ := by rw [Finset.prod_const,part_card hf hp hs hw hx]
  obtain ⟨p,he⟩ := algebraize hD (pow_nonneg hB.le k) (fun x hx =>
    ⟨part_diff hf hp hs hx,h x hx⟩)
  refine ⟨p,?_,he⟩
  have hz : (0 : Vec n) ∈ {x | ‖eval x p‖ ≤ B ^ k * ‖x‖ ^ k} := by
    refine closure_minimal (s := {x | eval x D ≠ 0}) ?_
      (isClosed_le p.continuous_eval.norm (continuous_const.mul (continuous_norm.pow k)))
      (eval_dense hD 0)
    intro x hx
    change ‖eval x p‖ ≤ _
    rw [he x hx]
    exact h x hx
  have h0 : eval 0 p = 0 := by
    change ‖eval 0 p‖ ≤ _ at hz
    simpa [hk] using hz
  exact fun hu => (hu.map (eval 0)).ne_zero h0

private lemma no_partition {v : Outside f} {D : R n} {P : Vec n → ℂ → Prop}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) (hp : Stable v D P)
    (hs : ∀ w, eval w D ≠ 0 → (fiber v w).Separable)
    {w : Vec n} (hw : eval w D ≠ 0) {s : ℂ} (hws : s ∈ sheets v w) (hP : P w s)
    {x : Vec n} (hx : eval x D ≠ 0) {t : ℂ} (hxt : t ∈ sheets v x) : P x t := by
  by_contra ht
  have hn : Stable v D (fun y z => ¬ P y z) :=
    fun y hy z hz => (hp y hy z hz).mono fun _ h h' => not_congr (h h')
  obtain ⟨p,hp',he⟩ := nonunit_factor hf hp hs hw ⟨s,Finset.mem_filter.mpr ⟨hws,hP⟩⟩
  have hmem : t ∈ part v (fun y z => ¬ P y z) x := by
    simp [part, hxt, ht]
  obtain ⟨q,hq',he'⟩ := nonunit_factor hf hn hs hx ⟨t,hmem⟩
  have hD : D ≠ 0 := fun h => hw (by rw [h,map_zero])
  have hv : eval v.val f ≠ 0 := v.property
  have hfac : f = C (eval v.val f) * (p * q) := by
    apply MvPolynomial.funext
    intro y
    refine closure_minimal (s := {x | eval x D ≠ 0})
      (t := {x | eval x f = eval x (C (eval v.val f) * (p * q))}) ?_
      (isClosed_eq f.continuous_eval (MvPolynomial.continuous_eval _)) (eval_dense hD y)
    intro u hu
    change eval u f = _
    rw [map_mul,map_mul,eval_C,he u hu,he' u hu]
    unfold factorValue part
    rw [Finset.prod_filter_mul_prod_filter_not,sheet_prod hf v u (hs u hu),
      mul_inv_cancel_left₀ hv]
  rw [← mul_assoc] at hfac
  exact (hi.isUnit_or_isUnit hfac).elim (fun h => hp' (isUnit_of_mul_isUnit_right h)) hq'

end Sheets


section Transport

open Path.Homotopic.Quotient
private abbrev GroupAt (v : Outside f) := FundamentalGroup (Outside f) v
private abbrev Ab (v : Outside f) := Abelianization (GroupAt v)

private def stem (v x : Outside f) : Path.Homotopic.Quotient v x :=
  Path.Homotopic.Quotient.mk (outside_joined v x).somePath

private def carry (v : Outside f) {x y : Outside f} (p : Path.Homotopic.Quotient x y) :
    Ab v := Abelianization.of (FundamentalGroup.fromPath
      (((stem v x).trans p).trans (stem v y).symm))

private lemma carry_trans (v : Outside f) {x y z : Outside f}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    carry v (p.trans q) = carry v p * carry v q := by
  unfold carry
  rw [mul_comm, ← map_mul, FundamentalGroup.mul_def]
  apply congrArg Abelianization.of
  change (((stem v x).trans (p.trans q)).trans (stem v z).symm) =
    (((stem v x).trans p).trans (stem v y).symm).trans
      (((stem v y).trans q).trans (stem v z).symm)
  simp only [trans_assoc]
  rw [← trans_assoc (stem v y).symm, symm_trans, refl_trans]

private lemma carry_refl (v x : Outside f) : carry v (.refl x) = 1 := by
  unfold carry
  rw [trans_refl, trans_symm]
  exact map_one Abelianization.of

private lemma carry_base (v : Outside f) (p : GroupAt v) :
    carry v p = Abelianization.of p := by
  let a : GroupAt v := FundamentalGroup.fromPath (stem v v)
  change Abelianization.of (a⁻¹ * (p * a)) = _
  rw [map_mul, map_inv, map_mul, mul_comm _ (Abelianization.of a), inv_mul_cancel_left]

private def travel (v : Outside f) (c : I → Vec n) : Ab v := by
  classical
  exact if h : Continuous c ∧ ∀ t, eval (c t) f ≠ 0 then
    let x : I → Outside f := fun t => ⟨c t,h.2 t⟩
    carry v (Path.Homotopic.Quotient.mk
      (⟨⟨x,h.1.subtype_mk _⟩,rfl,rfl⟩ : Path (x 0) (x 1)))
  else 1

private lemma travel_path (v : Outside f) {x y : Outside f} (p : Path x y)
    {c : I → Vec n} (h : ∀ t, c t = (p t).val) :
    travel v c = carry v (Path.Homotopic.Quotient.mk p) := by
  have he : c = fun t => (p t).val := funext h
  subst c
  have hc : Continuous (fun t => (p t).val) ∧ ∀ t, eval (p t).val f ≠ 0 :=
    ⟨continuous_subtype_val.comp p.continuous,fun t => (p t).property⟩
  unfold travel
  rw [dif_pos hc]
  change carry v (Path.Homotopic.Quotient.mk (p.cast p.source p.target)) = _
  exact (show ∀ {a b : Outside f} (ha : a = x) (hb : b = y),
    carry v (Path.Homotopic.Quotient.mk (p.cast ha hb)) =
    carry v (Path.Homotopic.Quotient.mk p) from by
      rintro _ _ rfl rfl; rfl) p.source p.target

private lemma travel_const (v : Outside f) {x : Vec n} (hx : eval x f ≠ 0) :
    travel v (fun _ => x) = 1 := by
  rw [travel_path v (Path.refl (⟨x,hx⟩ : Outside f)) (c := fun _ => x) (fun _ => rfl),
    mk_refl,carry_refl]

private lemma square_paths {x y : I × I} (p q : Path x y) : p.Homotopic q := by
  let H (u : I × I) := (Set.Icc.convexComb (p u.2).1 (q u.2).1 u.1,
    Set.Icc.convexComb (p u.2).2 (q u.2).2 u.1)
  have hc : Continuous H := by
    exact (Set.Icc.continuous_convexComb_prod.comp ((p.continuous.comp continuous_snd).fst.prodMk
      ((q.continuous.comp continuous_snd).fst.prodMk continuous_fst))).prodMk
      (Set.Icc.continuous_convexComb_prod.comp ((p.continuous.comp continuous_snd).snd.prodMk
      ((q.continuous.comp continuous_snd).snd.prodMk continuous_fst)))
  refine ⟨{ toFun := H, continuous_toFun := hc
            map_zero_left := fun t => by change H (0,t) = p t; simp [H]
            map_one_left := fun t => by change H (1,t) = q t; simp [H]
            prop' := ?_ }⟩
  intro s t ht
  change H (s,t) = p t
  rcases ht with rfl|rfl <;> simp [H]

private lemma free_square (v : Outside f) (H : I × I → Vec n) (hc : Continuous H)
    (hn : ∀ u, eval (H u) f ≠ 0) (he : ∀ s, H (s,0) = H (s,1)) :
    travel v (fun t => H (0,t)) = travel v (fun t => H (1,t)) := by
  let F : C(I × I, Outside f) := ⟨fun u => ⟨H u,hn u⟩,hc.subtype_mk _⟩
  let j : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
  let a := (Path.refl (0 : I)).prod j
  let b := j.prod (Path.refl (1 : I))
  let c := j.prod (Path.refl (0 : I))
  let e := (Path.refl (1 : I)).prod j
  have h := (square_paths (a.trans b) (c.trans e)).map F
  rw [Path.map_trans,Path.map_trans] at h
  have h' := congrArg (carry v) (Path.Homotopic.Quotient.eq.mpr h)
  rw [mk_trans,mk_trans,carry_trans,carry_trans] at h'
  have hbc : carry v (Path.Homotopic.Quotient.mk (b.map F.continuous)) =
      carry v (Path.Homotopic.Quotient.mk (c.map F.continuous)) :=
    (travel_path v (b.map F.continuous) (c := fun t => H (t,0)) he).symm.trans
      (travel_path v (c.map F.continuous) (c := fun t => H (t,0)) (fun _ => rfl))
  rw [hbc,mul_comm] at h'
  rw [travel_path v (a.map F.continuous) (c := fun t => H (0,t)) (fun _ => rfl),
    travel_path v (e.map F.continuous) (c := fun t => H (1,t)) (fun _ => rfl)]
  exact mul_left_cancel h'

private def cut (c : I → Vec n) (u s t : I) := c (Set.Icc.convexComb u s t)

private lemma travel_cut (v : Outside f) {c : I → Vec n} (hc : Continuous c)
    (hn : ∀ t, eval (c t) f ≠ 0) (s u : I) :
    travel v (cut c 0 u) = travel v (cut c 0 s) * travel v (cut c s u) := by
  let x : I → Outside f := fun t => ⟨c t,hn t⟩
  let p : Path (x 0) (x 1) := ⟨⟨x,hc.subtype_mk _⟩,rfl,rfl⟩
  have he (a b) : travel v (cut c a b) =
      carry v (Path.Homotopic.Quotient.mk (p.subpath a b)) :=
    travel_path v (p.subpath a b) (c := cut c a b) (fun _ => rfl)
  rw [he,he,he,← carry_trans,← mk_trans,
    Path.Homotopic.Quotient.eq.mpr (show ((p.subpath 0 s).trans (p.subpath s u)).Homotopic
      (p.subpath 0 u) from ⟨Path.Homotopy.subpathTransSubpath p 0 s u⟩)]

private lemma travel_exchange (v : Outside f) (a b c e : I → Vec n)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (he : Continuous e)
    (na : ∀ t, eval (a t) f ≠ 0) (nb : ∀ t, eval (b t) f ≠ 0)
    (nc : ∀ t, eval (c t) f ≠ 0) (ne : ∀ t, eval (e t) f ≠ 0)
    (h : ∀ s, ∀ᶠ u in 𝓝 s, (cut a s u = cut c s u ∧ cut b s u = cut e s u) ∨
      (cut a s u = cut e s u ∧ cut b s u = cut c s u)) :
    travel v a * travel v b = travel v c * travel v e := by
  let T (s : I) := travel v (cut a 0 s) * travel v (cut b 0 s) /
    (travel v (cut c 0 s) * travel v (cut e 0 s))
  have ht : IsLocallyConstant T := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
    filter_upwards [h s] with u hu
    unfold T
    rw [travel_cut v ha na s u,travel_cut v hb nb s u,travel_cut v hc nc s u,travel_cut v he ne s u]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (travel v (cut c 0 s))]
    rcases hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂,mul_div_mul_right_eq_div]
    · rw [h₁,h₂,mul_comm (travel v (cut e s u)),mul_div_mul_right_eq_div]
  have h₁ (p : I → Vec n) : cut p 0 1 = p := by funext t; simp [cut]
  have h₀ {p : I → Vec n} (hn : ∀ t, eval (p t) f ≠ 0) :
      travel v (cut p 0 0) = 1 := by
    rw [show cut p 0 0 = fun _ => p 0 by funext t; simp [cut]]
    exact travel_const v (hn 0)
  have hh := ht.apply_eq_of_preconnectedSpace 1 0
  unfold T at hh
  simp only [h₁, h₀ na, h₀ nb, h₀ nc, h₀ ne, one_mul, div_one] at hh
  exact div_eq_one.mp hh

end Transport


section Plane

open Filter

private def Small (v : Outside f) (S : Subgroup (Ab v)) (F : ℂ → Vec n) (r : ℂ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ u : I → ℂ, Continuous u → u 0 = u 1 →
    (∀ t, u t ≠ 0 ∧ ‖u t‖ < ε) → travel v (fun t => F (r + u t)) ∈ S

private lemma small_congr {v : Outside f} {S : Subgroup (Ab v)} {F G : ℂ → Vec n}
    {r s : ℂ} (he : ∀ᶠ u in 𝓝 (0 : ℂ), F (r+u) = G (s+u))
    (h : Small v S F r) : Small v S G s := by
  obtain ⟨ε,hε,h⟩ := h
  obtain ⟨δ,hδ,h'⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ε δ,lt_min hε hδ,fun u hu hh hn => ?_⟩
  have he' : (fun t => F (r + u t)) = (fun t => G (s + u t)) := by
    funext t
    apply h'
    rw [Metric.mem_ball,dist_zero_right]
    exact (lt_min_iff.mp (hn t).2).2
  rw [← he']
  exact h u hu hh fun t => ⟨(hn t).1,(lt_min_iff.mp (hn t).2).1⟩

private def holes (f : R n) (F : ℂ → Vec n) : Set ℂ := {z | eval (F z) f = 0}

private lemma no_holes {v : Outside f} {F : ℂ → Vec n} (hc : Continuous F)
    (hn : ∀ z, eval (F z) f ≠ 0) (z : I → ℂ) (hz : Continuous z) (he : z 0 = z 1) :
    travel v (F ∘ z) = 1 := by
  let H (x : I × I) := F ((x.1 : ℝ) • z x.2)
  have h := free_square v H (hc.comp
    ((continuous_subtype_val.comp continuous_fst).smul (hz.comp continuous_snd)))
    (fun _ => hn _) (fun s => by simp only [H,he])
  simpa [H,travel_const v (hn 0),Function.comp_def] using h.symm

private lemma one_hole {v : Outside f} {S : Subgroup (Ab v)} {F : ℂ → Vec n}
    (hc : Continuous F) (r : ℂ) (hr : ∀ x ∈ holes f F, x = r) (hs : Small v S F r)
    (z : I → ℂ) (hz : Continuous z) (he : z 0 = z 1) (hn : ∀ t, z t ≠ r) :
    travel v (F ∘ z) ∈ S := by
  obtain ⟨ε,hε,h⟩ := hs
  let u (t : I) := z t - r
  have hu : Continuous u := hz.sub continuous_const
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hB' : 0 ≤ B := (norm_nonneg _).trans (hB 0 trivial)
  let c := ε / (B + 1)
  have hpos : 0 < c := by unfold c; positivity
  let l (s : I) : ℝ := (1 - (s : ℝ)) + s.val * c
  have hl (s : I) : 0 < l s := by
    rcases s.2.1.eq_or_lt with hs|hs
    · unfold l; rw [← hs]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.2.2) (mul_pos hs hpos)
  let H (x : I × I) := F (r + l x.1 • u x.2)
  have hc' : Continuous H := by
    have hl' : Continuous l := by unfold l; fun_prop
    exact hc.comp (continuous_const.add ((hl'.comp continuous_fst).smul (hu.comp continuous_snd)))
  have hn' (x : I × I) : eval (H x) f ≠ 0 := by
    intro h0
    have hh := hr (r + l x.1 • u x.2) h0
    exact smul_ne_zero (hl x.1).ne' (sub_ne_zero.mpr (hn x.2)) (add_eq_left.mp hh)
  have he' := free_square v H hc' hn' (fun s => by simp only [H,u,he])
  have hsmall := h (fun t => c • u t) (hu.const_smul c)
    (by simp only [u,he]) (fun t => by
      refine ⟨smul_ne_zero hpos.ne' (sub_ne_zero.mpr (hn t)),?_⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
      calc
        _ < c * (B+1) := mul_lt_mul_of_pos_left
          ((hB t trivial).trans_lt (lt_add_one B)) hpos
        _ = ε := div_mul_cancel₀ _ (by positivity))
  have hh : F ∘ z = fun t => H (0,t) := by funext t; simp [H,l,u]
  rw [hh,he']
  simpa [H,l] using hsmall

private lemma local_cut {L : ℂ → ℝ} (hc : Continuous L) {z : I → ℂ} (hz : Continuous z)
    {s : I} {b : ℝ} (h : L (z s) < b) :
    ∀ᶠ u in 𝓝 s, ∀ t : I, L (z (Set.Icc.convexComb s u t)) < b := by
  let G (p : I × I) := L (z (Set.Icc.convexComb s p.1 p.2))
  have hg : Continuous G := hc.comp (hz.comp (Set.Icc.continuous_convexComb_prod.comp
    ((continuous_const (y := s)).prodMk continuous_id)))
  have hn : ({s} : Set I) ×ˢ (Set.univ : Set I) ⊆ G ⁻¹' Set.Iio b := by
    rintro ⟨u,t⟩ ⟨hu,_⟩
    change L (z (Set.Icc.convexComb s u t)) < b
    rw [show u = s from hu, Set.Icc.convexComb_eq]
    exact h
  obtain ⟨U,V,hU,_,hs,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_Iio.preimage hg) hn
  filter_upwards [hU.mem_nhds (hs (Set.mem_singleton _))] with u hu
  intro t
  exact hUV (show (u,t) ∈ U ×ˢ V from ⟨hu,hv trivial⟩)

private lemma separate_holes {s : Set ℂ} (hs : s.Finite) (ht : s.Nontrivial) :
    ∃ (L : ℂ →L[ℝ] ℝ) (e a b : ℂ) (l u : ℝ),
      L e = 1 ∧ a ∈ s ∧ b ∈ s ∧ L a < l ∧ l < u ∧ u < L b ∧
      ∀ x ∈ s, L x < l ∨ u < L x := by
  obtain ⟨a,ha,b,hb,hne⟩ := ht
  obtain ⟨L,e,h₁,h₂⟩ : ∃ (L : ℂ →L[ℝ] ℝ) (e : ℂ), L e = 1 ∧ L a ≠ L b := by
    by_cases h : a.re = b.re
    · exact ⟨Complex.imCLM,Complex.I,by simp,fun h' => hne (Complex.ext h h')⟩
    · exact ⟨Complex.reCLM,1,by simp,h⟩
  obtain ⟨x,hx,y,hy,hlt⟩ : ∃ x ∈ s, ∃ y ∈ s, L x < L y :=
    h₂.lt_or_gt.elim (fun h => ⟨a,ha,b,hb,h⟩) (fun h => ⟨b,hb,a,ha,h⟩)
  obtain ⟨c,hc,hc'⟩ := (Set.Ioo_infinite hlt).exists_notMem_finite (hs.image L)
  obtain ⟨d,g,hdg,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hs.image L).isClosed.isOpen_compl.mem_nhds hc')
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt hc.1 hdg.1)
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hc.2 hdg.2)
  refine ⟨L,e,x,y,l,u,h₁,hx,hy,(max_lt_iff.mp hl).1,hl'.trans hu,
    (lt_min_iff.mp hu').1,fun z hz => ?_⟩
  by_contra! h
  exact hsub (show L z ∈ Set.Ioo d g from ⟨(max_lt_iff.mp hl).2.trans_le h.1,
    h.2.trans_lt (lt_min_iff.mp hu').2⟩) (Set.mem_image_of_mem L hz)

private lemma plane_step {v : Outside f} {S : Subgroup (Ab v)}
    {F : ℂ → Vec n} (hc : Continuous F) (hs : (holes f F).Finite)
    (ht : (holes f F).Nontrivial) (hl : ∀ r ∈ holes f F, Small v S F r)
    (z : I → ℂ) (hz : Continuous z) (he : z 0 = z 1) (hn : ∀ t, z t ∉ holes f F)
    (ih : ∀ G : ℂ → Vec n, Continuous G → holes f G ⊂ holes f F →
      (∀ r ∈ holes f G, Small v S G r) → travel v (G ∘ z) ∈ S) :
    travel v (F ∘ z) ∈ S := by
  obtain ⟨L,e,a,b,l,u,h₁,ha,hb,hal,hlu,hub,hgap⟩ := separate_holes hs ht
  let A (x : ℂ) := x + (min u (L x) - L x) • e
  let B (x : ℂ) := x + (max l (L x) - L x) • e
  have ca : Continuous A := by unfold A; fun_prop
  have cb : Continuous B := by unfold B; fun_prop
  have la (x) : L (A x) = min u (L x) := by
    simp only [A, map_add, map_smul, h₁, smul_eq_mul, mul_one]
    ring
  have lb (x) : L (B x) = max l (L x) := by
    simp only [B, map_add, map_smul, h₁, smul_eq_mul, mul_one]
    ring
  have ea (x) (h : L x ≤ u) : A x = x := by simp [A,min_eq_right h]
  have eb (x) (h : l ≤ L x) : B x = x := by simp [B,max_eq_right h]
  have hlA (x) (h : A x ∈ holes f F) : L x < u := by
    have hh := hgap _ h
    rw [la] at hh
    rcases hh with h'|h'
    · exact ((min_lt_iff.mp h').resolve_left hlu.not_gt).trans hlu
    · exact False.elim ((min_le_left _ _).not_gt h')
  have hlB (x) (h : B x ∈ holes f F) : l < L x := by
    have hh := hgap _ h
    rw [lb] at hh
    rcases hh with h'|h'
    · exact False.elim ((le_max_left _ _).not_gt h')
    · exact hlu.trans ((lt_max_iff.mp h').resolve_left hlu.not_gt)
  have sa : holes f (F ∘ A) ⊆ holes f F := fun x hx =>
    (ea x (hlA x hx).le) ▸ (show A x ∈ holes f F from hx)
  have sb : holes f (F ∘ B) ⊆ holes f F := fun x hx =>
    (eb x (hlB x hx).le) ▸ (show B x ∈ holes f F from hx)
  have aa := ih _ (hc.comp ca) ⟨sa,fun h => hub.not_gt (hlA b (h hb))⟩ (by
    intro x hx
    refine small_congr ?_ (hl x (sa hx))
    have h : Continuous (fun t => L (x+t)) := L.continuous.comp (continuous_const.add continuous_id)
    filter_upwards [h.continuousAt.eventually (eventually_lt_nhds
      (show L (x+0) < u by simpa using hlA x hx))] with t ht'
    exact congrArg F (ea _ (le_of_lt ht')).symm)
  have bb := ih _ (hc.comp cb) ⟨sb,fun h => hal.not_gt (hlB a (h ha))⟩ (by
    intro x hx
    refine small_congr ?_ (hl x (sb hx))
    have h : Continuous (fun t => L (x+t)) := L.continuous.comp (continuous_const.add continuous_id)
    filter_upwards [h.continuousAt.eventually (eventually_gt_nhds
      (show l < L (x+0) by simpa using hlB x hx))] with t ht'
    exact congrArg F (eb _ (le_of_lt ht')).symm)
  have hmid (x) : eval (F (A (B x))) f ≠ 0 := by
    intro h
    have hg := hgap (A (B x)) h
    rw [la,lb] at hg
    exact hg.elim (not_lt_of_ge (le_min hlu.le (le_max_left _ _)))
      (not_lt_of_ge (min_le_left _ _))
  have mid := no_holes (v := v) (F := F ∘ (A ∘ B)) (hc.comp (ca.comp cb)) hmid z hz he
  have hx := travel_exchange v (F ∘ z) ((F ∘ (A ∘ B)) ∘ z) ((F ∘ A) ∘ z) ((F ∘ B) ∘ z)
    (hc.comp hz) ((hc.comp (ca.comp cb)).comp hz) ((hc.comp ca).comp hz)
    ((hc.comp cb).comp hz) hn (fun t => hmid _) (fun t h => hn t (sa h))
    (fun t h => hn t (sb h)) (by
      intro s
      rcases lt_or_ge (L (z s)) u with h|h
      · filter_upwards [local_cut L.continuous hz h] with y hy
        left
        constructor
        · funext t
          exact congrArg F (ea _ (hy t).le).symm
        · funext t
          exact congrArg F (ea (B (z (Set.Icc.convexComb s y t)))
            (by rw [lb]; exact max_le hlu.le (hy t).le))
      · filter_upwards [local_cut L.continuous.neg hz (neg_lt_neg (hlu.trans_le h))] with y hy
        right
        have h' (t) := eb _ (le_of_lt (neg_lt_neg_iff.mp (hy t)))
        constructor
        · funext t
          exact congrArg F (h' t).symm
        · funext t
          exact congrArg (F ∘ A) (h' t))
  rw [mid,mul_one] at hx
  rw [hx]
  exact S.mul_mem aa bb

private lemma plane {v : Outside f} {S : Subgroup (Ab v)}
    (z : I → ℂ) (hz : Continuous z) (he : z 0 = z 1)
    (F : ℂ → Vec n) (hc : Continuous F) (hs : (holes f F).Finite)
    (hl : ∀ r ∈ holes f F, Small v S F r)
    (hn : ∀ t, z t ∉ holes f F) : travel v (F ∘ z) ∈ S := by
  induction hk : (holes f F).ncard using Nat.strong_induction_on generalizing F with
  | h k ih =>
    by_cases ht : (holes f F).Nontrivial
    · apply plane_step hc hs ht hl z hz he hn
      intro G hG hsub hsmall
      exact ih _ ((Set.ncard_lt_ncard hsub hs).trans_eq hk) G hG (hs.subset hsub.1)
        hsmall (fun t h => hn t (hsub.1 h)) rfl
    have hu := Set.not_nontrivial_iff.mp ht
    by_cases hh : (holes f F).Nonempty
    · obtain ⟨r,hr⟩ := hh
      exact one_hole hc r (fun _ h => hu h hr) (hl _ hr) z hz he
        (fun t h => hn t (h.symm ▸ hr))
    rw [no_holes (v := v) hc (fun x h => hh ⟨x,h⟩) z hz he]
    exact S.one_mem

end Plane


section Vertical

open Filter Classical

private def vertical (v : Outside f) (w : Vec n) (s : ℂ) := w + s • v.val

private lemma vertical_root (hf : f.IsHomogeneous d) (v : Outside f) (w : Vec n) (s : ℂ) :
    s ∈ sheets v w ↔ eval (vertical v w s) f = 0 := by
  rw [sheet_iff hf,fiber,pencil_eval,mul_eq_zero,
    or_iff_right (inv_ne_zero (show eval v.val f ≠ 0 from v.property))]
  rfl

private lemma move_small {v : Outside f} {S : Subgroup (Ab v)}
    {F G : ℂ → Vec n} {r s : ℂ} {δ : ℝ} (hd : 0 < δ)
    (h : ∀ u : I → ℂ, Continuous u → u 0 = u 1 → (∀ t, u t ≠ 0 ∧ ‖u t‖ < δ) →
      travel v (fun t => F (r + u t)) = travel v (fun t => G (s + u t))) :
    Small v S F r ↔ Small v S G s := by
  constructor
  · rintro ⟨ε,hε,h₁⟩
    refine ⟨min ε δ,lt_min hε hd,fun u hu he hn => ?_⟩
    rw [← h u hu he (fun t => ⟨(hn t).1,(lt_min_iff.mp (hn t).2).2⟩)]
    exact h₁ u hu he fun t => ⟨(hn t).1,(lt_min_iff.mp (hn t).2).1⟩
  · rintro ⟨ε,hε,h₁⟩
    refine ⟨min ε δ,lt_min hε hd,fun u hu he hn => ?_⟩
    rw [h u hu he (fun t => ⟨(hn t).1,(lt_min_iff.mp (hn t).2).2⟩)]
    exact h₁ u hu he fun t => ⟨(hn t).1,(lt_min_iff.mp (hn t).2).1⟩

private lemma stable_small {v : Outside f} {D : R n}
    (hf : f.IsHomogeneous d) (hs : ∀ w, eval w D ≠ 0 → (fiber v w).Separable)
    (S : Subgroup (Ab v)) : Stable v D (fun w => Small v S (vertical v w)) := by
  intro w hw s hws
  obtain ⟨g,hg,hg',_,hc,he⟩ := sheet_at hf v (hs w hw) s hws
  have ht : Tendsto (fun x : Vec n × ℂ => (x.1,g x.1 + x.2)) (𝓝 (w,0)) (𝓝 (w,s)) := by
    have h : ContinuousAt (fun x : Vec n × ℂ => (x.1,g x.1 + x.2)) (w,0) :=
      continuousAt_fst.prodMk
        ((hg'.continuousAt.comp (x := (w,(0 : ℂ))) continuousAt_fst).add continuousAt_snd)
    simpa [hg] using h.tendsto
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (ht.eventually he)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hc)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [he,continuous_fst.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds w hε)] with y hy hy' hy''
  change y.1 ∈ Metric.ball w ε at hy'
  have hgy := hy.mp hy''
  let a (t : I) := w + (t : ℝ) • (y.1 - w)
  have ha : Continuous a := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have ha' (t : I) : a t ∈ Metric.ball w ε :=
    (convex_ball w ε).add_smul_sub_mem (Metric.mem_ball_self hε) hy' t.property
  have hga : Continuous (fun t => g (a t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (show ContinuousAt g (a t) from (hsub (ha' t)).2).comp (x := t) ha.continuousAt
  apply Iff.symm
  refine move_small hδ ?_
  intro u hu hu' hn
  let H (x : I × I) := vertical v (a x.1) (g (a x.1) + u x.2)
  have hH : Continuous H := (ha.comp continuous_fst).add
    (((hga.comp continuous_fst).add (hu.comp continuous_snd)).smul continuous_const)
  have hN (x) : eval (H x) f ≠ 0 := by
    intro hz
    have hm : (a x.1,u x.2) ∈ U ×ˢ V :=
      ⟨(hsub (ha' x.1)).1,hδ' (by rw [Metric.mem_ball,dist_zero_right]; exact (hn x.2).2)⟩
    have h : g (a x.1) = g (a x.1) + u x.2 :=
      (hUV hm).mp ((vertical_root hf v _ _).mpr hz)
    exact (hn x.2).1 (add_eq_left.mp h.symm)
  have hh := free_square v H hH hN (fun t => by simp only [H,hu'])
  have h₀ : a 0 = w := by simp [a]
  have h₁ : a 1 = y.1 := by simp [a]
  simpa only [H,h₀,h₁,hg,hgy] using hh

private lemma carry_image (v : Outside f) (J : C(Punctured, Outside f)) :
    ∃ m : GroupAt v, ∀ (x : Punctured) (p : Path x x),
      travel v (fun t => (J (p t)).val) ∈ Subgroup.zpowers (Abelianization.of m) := by
  let o : Punctured := ⟨1,one_ne_zero⟩
  let E := windAt (logPoint o)
  let m₀ := E.symm (Multiplicative.ofAdd 1)
  let B : FundamentalGroup Punctured o →* Ab v :=
    { toFun := fun g => carry v (FundamentalGroup.map J o g)
      map_one' := by rw [map_one]; exact carry_refl _ _
      map_mul' := by
        intro a b
        rw [map_mul,FundamentalGroup.mul_def,carry_trans,mul_comm] }
  let h := FundamentalGroup.map J o m₀
  let m : GroupAt v := FundamentalGroup.fromPath
    (((stem v (J o)).trans h).trans (stem v (J o)).symm)
  refine ⟨m,fun x p => ?_⟩
  let : PathConnectedSpace Punctured :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank
        (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
        (0 : ℂ))
  let b := PathConnectedSpace.somePath o x
  let q := cl ((b.trans p).trans b.symm)
  have hq : B q = travel v (fun t => (J (p t)).val) := by
    rw [travel_path v (p.map J.continuous) (c := fun t => (J (p t)).val) (fun _ => rfl)]
    change carry v (Path.Homotopic.Quotient.mk
      (((b.trans p).trans b.symm).map J.continuous)) = _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
      carry_trans]
    rw [mul_comm (carry v (Path.Homotopic.Quotient.mk (b.map J.continuous))),mul_assoc,
      ← carry_trans,Path.Homotopic.Quotient.trans_symm,carry_refl,mul_one]
  have he : q = m₀ ^ (E q).toAdd := by
    apply E.injective
    rw [map_zpow,show E m₀ = _ from E.apply_symm_apply (Multiplicative.ofAdd 1),
      ← ofAdd_zsmul,Int.zsmul_eq_mul,mul_one,ofAdd_toAdd]
  rw [← hq,he,map_zpow]
  exact Subgroup.mem_zpowers_iff.mpr ⟨_,rfl⟩

private lemma local_generator {v : Outside f} (hf : f.IsHomogeneous d)
    (w : Vec n) (r : ℂ) :
    ∃ m : GroupAt v, Small v (Subgroup.zpowers (Abelianization.of m)) (vertical v w) r := by
  have ht := ((sheets v w).finite_toSet.sdiff (t := {r})).isClosed.isOpen_compl
  obtain ⟨ε,hε,hh⟩ := Metric.isOpen_iff.mp ht r (by simp)
  let b := ε / 2
  have hb : 0 < b := half_pos hε
  let a (x : Punctured) := b / max b ‖x.val‖
  have hpos (x : Punctured) : 0 < max b ‖x.val‖ := lt_max_of_lt_left hb
  have ha : Continuous a := continuous_const.div
    (continuous_const.max continuous_subtype_val.norm) (fun x => (hpos x).ne')
  let z (x : Punctured) := r + a x • x.val
  have hz (x : Punctured) : eval (vertical v w (z x)) f ≠ 0 := by
    have hx : 0 < a x := div_pos hb (hpos x)
    have hne : z x ≠ r := fun h =>
      smul_ne_zero hx.ne' x.property (add_eq_left.mp h)
    have hmem : z x ∈ Metric.ball r ε := by
      rw [Metric.mem_ball,dist_eq_norm]
      unfold z
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hx]
      calc
        _ ≤ a x * max b ‖x.val‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) hx.le
        _ = b := div_mul_cancel₀ _ (hpos x).ne'
        _ < ε := half_lt_self hε
    exact fun h => hh hmem ⟨(vertical_root hf v w _).mpr h,hne⟩
  have cz : Continuous z := continuous_const.add (ha.smul continuous_subtype_val)
  let J : C(Punctured, Outside f) := ⟨fun x => ⟨vertical v w (z x),hz x⟩,
    (continuous_const.add (cz.smul continuous_const)).subtype_mk _⟩
  obtain ⟨m,hm⟩ := carry_image v J
  refine ⟨m,b,hb,fun u hu he hn => ?_⟩
  let x (t : I) : Punctured := ⟨u t,(hn t).1⟩
  let p : Path (x 0) (x 0) := ⟨⟨x,hu.subtype_mk _⟩,rfl,Subtype.ext he.symm⟩
  have eq : (fun t => vertical v w (r + u t)) = fun t => (J (p t)).val := by
    funext t
    change vertical v w (r + u t) = vertical v w (r + (b / max b ‖u t‖) • u t)
    rw [max_eq_left (hn t).2.le,div_self hb.ne',one_smul]
  rw [eq]
  exact hm _ p

private lemma vertical_small (v : Outside f) (hi : Irreducible f) (hf : f.IsHomogeneous d)
    {D : R n} (hD : D ≠ 0) (hs : ∀ w, eval w D ≠ 0 → (fiber v w).Separable) :
    ∃ m : GroupAt v, ∀ x, eval x D ≠ 0 → ∀ t ∈ sheets v x,
      Small v (Subgroup.zpowers (Abelianization.of m)) (vertical v x) t := by
  obtain ⟨w,hw⟩ := (eval_dense hD).nonempty
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (sheets v w).card by
    rw [sheet_count hf v w (hs w hw)]; exact positive_degree hi hf)
  obtain ⟨m,hm⟩ := local_generator (v := v) hf w r
  exact ⟨m,fun _ hx _ ht =>
    no_partition hi hf (stable_small hf hs _) hs hw hr hm hx ht⟩

end Vertical


section Comparison

private lemma scale_travel (v : Outside f) (hf : f.IsHomogeneous d)
    (p : I → Vec n) (hp : Continuous p) (hn : ∀ t, eval (p t) f ≠ 0) (he : p 0 = p 1)
    (b : I × I → ℂ) (hb : Continuous b) (hz : ∀ x, b x ≠ 0)
    (hloop : ∀ s, b (s,0) = b (s,1)) :
    travel v (fun t => b (0,t) • p t) = travel v (fun t => b (1,t) • p t) := by
  refine free_square v (fun x => b x • p x.2) (hb.smul (hp.comp continuous_snd)) ?_ ?_
  · intro x
    rw [eval_scale hf]
    exact mul_ne_zero (pow_ne_zero _ (hz x)) (hn _)
  · intro s
    rw [he,hloop]

private def ray (v : Outside f) (w : Vec n) (r : ℂ) := v.val + r • w

private lemma ray_eq (v : Outside f) (w : Vec n) {r : ℂ} (hr : r ≠ 0) :
    ray v w r = r • vertical v w r⁻¹ := by
  rw [ray,vertical,smul_add,smul_inv_smul₀ hr,add_comm]

private lemma ray_travel (v : Outside f) (hf : f.IsHomogeneous d)
    (w : Vec n) {r : ℂ} (hr : r ≠ 0) (u : I → ℂ) (hu : Continuous u)
    (he : u 0 = u 1) (hb : ∀ t, ‖u t‖ < ‖r‖)
    (hn : ∀ t, eval (ray v w (r + u t)) f ≠ 0) :
    travel v (fun t => ray v w (r + u t)) =
      travel v (fun t => vertical v w (r + u t)⁻¹) := by
  let b (x : I × I) := r + (x.1 : ℝ) • u x.2
  have hc : Continuous b := continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).smul (hu.comp continuous_snd))
  have hz (x : I × I) : b x ≠ 0 := by
    intro h
    have he' : (x.1 : ℝ) • u x.2 = -r := eq_neg_of_add_eq_zero_left
      ((add_comm ..).trans h)
    have hh : ‖(x.1 : ℝ) • u x.2‖ < ‖r‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) x.1.property.2).trans_lt (hb x.2)
    rw [he',norm_neg] at hh
    exact (lt_irrefl _ hh)
  have hr' (t) : r + u t ≠ 0 := by simpa [b] using hz (1,t)
  let p (t) := vertical v w (r + u t)⁻¹
  have cp : Continuous p := continuous_const.add
    (((continuous_const.add hu).inv₀ hr').smul continuous_const)
  have np (t) : eval (p t) f ≠ 0 := by
    have h := hn t
    rw [ray_eq v w (hr' t),eval_scale hf] at h
    exact (mul_ne_zero_iff.mp h).2
  have ep : p 0 = p 1 := by simp only [p,he]
  have h₁ := scale_travel v hf p cp np ep b hc hz (fun s => by simp only [b,he])
  obtain ⟨a,ha⟩ := (isPathConnected_compl_singleton_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    (0 : ℂ)).joinedIn 1 one_ne_zero r hr
  have h₀ := scale_travel v hf p cp np ep (fun x => a x.1)
    (a.continuous.comp continuous_fst) (fun x => ha x.1) (fun _ => rfl)
  have ha' : travel v p = travel v (fun t => r • p t) := by simpa using h₀
  have hb' : travel v (fun t => r • p t) =
      travel v (fun t => (r + u t) • p t) := by simpa [b] using h₁
  have heq : (fun t => ray v w (r + u t)) = fun t => (r + u t) • p t :=
    funext fun t => ray_eq v w (hr' t)
  rw [heq]
  exact (ha'.trans hb').symm

private lemma ray_small {v : Outside f} {S : Subgroup (Ab v)}
    (hf : f.IsHomogeneous d) (w : Vec n)
    (hs : ∀ t ∈ sheets v w, Small v S (vertical v w) t) :
    ∀ r ∈ holes f (ray v w), Small v S (ray v w) r := by
  intro r h
  change eval (ray v w r) f = 0 at h
  have hr : r ≠ 0 := by
    rintro rfl
    have hv0 : v.val ∈ zeroSet f := by
      change eval v.val f = 0
      simpa [ray] using h
    exact v.property hv0
  rw [ray_eq v w hr,eval_scale hf] at h
  have hm := (vertical_root hf v w _).mpr
    ((mul_eq_zero.mp h).resolve_left (pow_ne_zero d hr))
  obtain ⟨ε,hε,he⟩ := hs _ hm
  have hc : ContinuousAt (fun z : ℂ => (r + z)⁻¹) 0 :=
    (continuousAt_const.add continuousAt_id).inv₀ (by simpa using hr)
  obtain ⟨δ,hδ,hsub⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min δ ‖r‖,lt_min hδ (norm_pos_iff.mpr hr), fun u hu hu' hn => ?_⟩
  have hb (t) := (lt_min_iff.mp (hn t).2).2
  have hp (t) : r + u t ≠ 0 := by
    intro e
    have hh := hb t
    rw [eq_neg_of_add_eq_zero_right e,norm_neg] at hh
    exact (lt_irrefl _ hh)
  let a (t) := (r + u t)⁻¹ - r⁻¹
  have ca : Continuous a := ((continuous_const.add hu).inv₀ hp).sub continuous_const
  have ha (t) : a t ≠ 0 ∧ ‖a t‖ < ε := by
    constructor
    · exact sub_ne_zero.mpr fun e => (hn t).1 (add_eq_left.mp (inv_injective e))
    · have hh := hsub (show dist (u t) 0 < δ by
        rw [dist_zero_right]; exact (lt_min_iff.mp (hn t).2).1)
      simpa [a,dist_eq_norm] using hh
  by_cases hz : ∀ t, eval (ray v w (r + u t)) f ≠ 0
  · rw [ray_travel v hf w hr u hu hu' hb hz]
    simpa [a] using he a ca (by simp only [a,hu']) ha
  · unfold travel
    rw [dif_neg (fun h => hz h.2)]
    exact S.one_mem

private lemma generates (v : Outside f) (hi : Irreducible f) (hf : f.IsHomogeneous d) :
    ∃ m : GroupAt v, ∀ g : GroupAt v,
      Abelianization.of g ∈ Subgroup.zpowers (Abelianization.of m) := by
  obtain ⟨D,hD,hd,hs⟩ := generic_pencil v hi hf
  obtain ⟨m,hm⟩ := vertical_small v hi hf hD (fun w hw => (hs w hw).2)
  let S := Subgroup.zpowers (Abelianization.of m)
  refine ⟨m,pencil_generation (S.comap Abelianization.of) ?_⟩
  intro p hp
  obtain ⟨w,hw,q,z,hz,he⟩ := perturb_line v hd p hp
  rw [he]
  change Abelianization.of (cl q) ∈ S
  have hc : Continuous (ray v w) := continuous_const.add (continuous_id.smul continuous_const)
  have hfin : (holes f (ray v w)).Finite := by
    obtain ⟨P,hP⟩ := line_poly v.val w f
    have hne : P ≠ 0 := by
      intro e
      have hv0 : v.val ∈ zeroSet f := by
        change eval v.val f = 0
        simpa [e] using (hP 0).symm
      exact v.property hv0
    apply (Polynomial.finite_setOfPred_isRoot hne).subset
    intro t ht
    change P.eval t = 0
    rw [hP]
    exact ht
  have hn (t : I) : z t ∉ holes f (ray v w) := by
    change eval (v.val + z t • w) f ≠ 0
    rw [← hz]
    exact (q t).property
  have h := plane z z.continuous (z.source.trans z.target.symm) (ray v w)
    hc hfin (ray_small hf w (hm w hw)) hn
  rw [travel_path v q (c := ray v w ∘ z) (fun t => (hz t).symm)] at h
  rw [← carry_base v (cl q)]
  exact h

theorem meridian_condition : MeridianCondition := by
  intro n d f _ _ hi hf v
  obtain ⟨a,ha⟩ := generates v hi hf
  obtain ⟨m,hm⟩ := winding_one hi hf v
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (ha m)
  have e := congrArg (Abelianization.lift (winding v)) hk
  rw [map_zpow,Abelianization.lift_apply_of,Abelianization.lift_apply_of,hm] at e
  have e' : k * (winding v a).toAdd = 1 := by
    simpa only [toAdd_zpow,Int.zsmul_eq_mul,toAdd_ofAdd] using congrArg Multiplicative.toAdd e
  have hle : Subgroup.zpowers (Abelianization.of a) ≤
      Subgroup.zpowers (Abelianization.of m) := by
    apply Subgroup.zpowers_le.mpr
    refine Subgroup.mem_zpowers_iff.mpr ⟨(winding v a).toAdd,?_⟩
    rw [← hk,← zpow_mul,e',zpow_one]
  refine ⟨m,hm,dense_univ.mono ?_⟩
  exact fun _ _ q _ _ => hle (ha (cl q))

end Comparison

end OMA.Meridian

end

theorem OMA.solution : OMA.R_mo_199606_R2.H2 :=
  OMA.Meridian.h2_of_meridians OMA.Meridian.meridian_condition
