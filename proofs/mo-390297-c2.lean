import OMAStatements.S_mo_390297_c2

open OMA.S_mo_390297_c2
open MvPolynomial
open scoped Nat

namespace OMA.P_mo_390297_c2

/-! ### Part 1: Lifting residues from `ZMod (2 * m + 1) \ {1}` to `Finset.Icc 2 (2 * m + 1)` -/

/-- Lift any element of `ZMod (2 * m + 1)` other than `1` to its representative in
`Finset.Icc 2 (2 * m + 1)`. -/
def liftIcc (m : ℕ) (z : ZMod (2 * m + 1)) : ℕ :=
  if z.val = 0 then 2 * m + 1 else z.val

lemma liftIcc_mem (m : ℕ) (z : ZMod (2 * m + 1)) (hz : z ≠ 1) :
    liftIcc m z ∈ Finset.Icc 2 (2 * m + 1) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  unfold liftIcc
  split_ifs with h0
  · refine Finset.mem_Icc.mpr ⟨?_, le_rfl⟩
    cases m with
    | zero => exact absurd (Subsingleton.elim (α := ZMod 1) z 1) hz
    | succ m' => omega
  · have hpos : 0 < z.val := Nat.pos_of_ne_zero h0
    have hlt : z.val < 2 * m + 1 := ZMod.val_lt z
    have hne1 : z.val ≠ 1 := by
      intro h1
      apply hz
      have := ZMod.natCast_zmod_val z
      rw [h1] at this
      simpa using this.symm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma liftIcc_cast (m : ℕ) (z : ZMod (2 * m + 1)) :
    (liftIcc m z : ZMod (2 * m + 1)) = z := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  unfold liftIcc
  split_ifs with h0
  · rw [ZMod.natCast_self]
    have := ZMod.natCast_zmod_val z
    rw [h0] at this
    simpa using this
  · exact ZMod.natCast_zmod_val z

lemma hasIccPairing_of_zmod (m : ℕ) (d : Fin m → ZMod (2 * m + 1))
    (a b : Fin m → ZMod (2 * m + 1))
    (hne0 : ∀ i, a i ≠ 0 ∧ b i ≠ 0)
    (hinj : Function.Injective (Sum.elim a b))
    (hdiff : ∀ i, a i - b i = d i) :
    HasIccPairing m d := by
  let a' : Fin m → ℕ := fun i => liftIcc m (a i + 1)
  let b' : Fin m → ℕ := fun i => liftIcc m (b i + 1)
  refine ⟨a', b', ?_, ?_, ?_⟩
  · intro i
    refine ⟨liftIcc_mem m _ ?_, liftIcc_mem m _ ?_⟩
    · intro h; exact (hne0 i).1 (add_right_cancel (b := 1) (by simpa using h))
    · intro h; exact (hne0 i).2 (add_right_cancel (b := 1) (by simpa using h))
  · intro u v huv
    apply hinj
    have hcast : ((Sum.elim a' b' u : ℕ) : ZMod (2 * m + 1)) =
        ((Sum.elim a' b' v : ℕ) : ZMod (2 * m + 1)) := by rw [huv]
    cases u <;> cases v <;> simp only [Sum.elim_inl, Sum.elim_inr, a', b', liftIcc_cast] at hcast ⊢
    · exact add_right_cancel hcast
    · exact add_right_cancel hcast
    · exact add_right_cancel hcast
    · exact add_right_cancel hcast
  · intro i
    simp only [a', b', liftIcc_cast]
    rw [add_sub_add_right_eq_sub, hdiff i]

/-! ### Part 2: Good's proof of Dyson's constant-term identity in `MvPolynomial (Fin m) ℤ` -/

/-- Lagrange identity in `MvPolynomial (Fin m) ℤ`:
`∏_{i ≠ j} (X_j - X_i) = ∑_k (∏_{j ≠ k} X_j) * ∏_{i ≠ k} ∏_{j ≠ i} (X_j - X_i)`. -/
lemma dyson_good_identity (m : ℕ) (hm : 1 ≤ m) :
    (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (X j - X i : MvPolynomial (Fin m) ℤ)) =
    ∑ k : Fin m,
      (∏ j ∈ Finset.univ.erase k, (X j : MvPolynomial (Fin m) ℤ)) *
      (∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (X j - X i)) := by
  let K := FractionRing (MvPolynomial (Fin m) ℤ)
  let ι : MvPolynomial (Fin m) ℤ →+* K := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let x : Fin m → K := fun i => ι (X i)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hX : (X i : MvPolynomial (Fin m) ℤ) = X j := hι hij
    by_contra hne
    have h := congrArg (MvPolynomial.eval (fun r => if r = i then (1 : ℤ) else 0)) hX
    simp [Ne.symm hne] at h
  have hne : ∀ i j : Fin m, i ≠ j → x j - x i ≠ 0 := by
    intro i j hij h
    exact hij (hx_inj (sub_eq_zero.mp h).symm)
  -- Lagrange interpolation polynomial for the constant `1` at the `m` distinct nodes `x k`
  let Q : Polynomial K :=
    ∑ k : Fin m,
      Polynomial.C (∏ j ∈ Finset.univ.erase k, (x j - x k)⁻¹) *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.C (x j) - Polynomial.X)
  have hQ_eval : ∀ r : Fin m, Q.eval (x r) = (1 : Polynomial K).eval (x r) := by
    intro r
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [Finset.sum_eq_single r]
    · rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro j hj
      exact inv_mul_cancel₀ (hne r j (Finset.ne_of_mem_erase hj).symm)
    · intro k _ hkr
      have hmem : r ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkr.symm, Finset.mem_univ r⟩
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hmem (sub_self (x r)))
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hQ_deg : Q.natDegree < m := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hm, ?_⟩
    intro k _
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
    have hcard : (Finset.univ.erase k).card = m - 1 := by simp
    have hsum : ∑ j ∈ Finset.univ.erase k,
        (Polynomial.C (x j) - Polynomial.X : Polynomial K).natDegree ≤
        ∑ _j ∈ Finset.univ.erase k, 1 := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hsum
    omega
  have hQ_eq : Q = 1 := by
    by_contra hne1
    let R : Polynomial K := Q - 1
    have hR0 : R ≠ 0 := sub_ne_zero.mpr hne1
    have hRdeg : R.natDegree < m := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      exact max_lt hQ_deg (by simp only [Polynomial.natDegree_one]; omega)
    have hsub : (Finset.univ.image x) ⊆ R.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hQ_eval r, sub_self]
    have hcard_le : (Finset.univ.image x).card ≤ R.natDegree :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' R))
    have hcard_eq : (Finset.univ.image x).card = m := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
    omega
  have heval0 : ∑ k : Fin m, ∏ j ∈ Finset.univ.erase k, ((x j - x k)⁻¹ * x j) = 1 := by
    have h := congrArg (Polynomial.eval 0) hQ_eq
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, sub_zero,
      Polynomial.eval_one] at h
    convert h using 1
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.prod_mul_distrib]
  -- Apply injective `ι` and clear denominators
  apply hι
  rw [map_prod, map_sum]
  simp only [map_mul, map_prod, map_sub]
  have hmul := congrArg
    (fun s : K => s * ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (x j - x i)) heval0
  rw [one_mul, Finset.sum_mul] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsplit : (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (x j - x i)) =
      (∏ j ∈ Finset.univ.erase k, (x j - x k)) *
      (∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (x j - x i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [hsplit]
  rw [show (∏ j ∈ Finset.univ.erase k, (x j - x k)⁻¹ * x j) =
      (∏ j ∈ Finset.univ.erase k, (x j - x k)⁻¹) * (∏ j ∈ Finset.univ.erase k, x j) from
    Finset.prod_mul_distrib]
  have hcancel : (∏ j ∈ Finset.univ.erase k, (x j - x k)⁻¹) *
      (∏ j ∈ Finset.univ.erase k, (x j - x k)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj => inv_mul_cancel₀ (hne k j (Finset.ne_of_mem_erase hj).symm)
  change ((∏ j ∈ Finset.univ.erase k, (x j - x k)⁻¹) * (∏ j ∈ Finset.univ.erase k, x j)) *
      ((∏ j ∈ Finset.univ.erase k, (x j - x k)) *
        (∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (x j - x i))) =
      (∏ j ∈ Finset.univ.erase k, x j) *
        (∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (x j - x i))
  calc ((∏ j ∈ Finset.univ.erase k, (x j - x k)⁻¹) * (∏ j ∈ Finset.univ.erase k, x j)) *
        ((∏ j ∈ Finset.univ.erase k, (x j - x k)) *
          (∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (x j - x i)))
      = ((∏ j ∈ Finset.univ.erase k, (x j - x k)⁻¹) *
          (∏ j ∈ Finset.univ.erase k, (x j - x k))) *
        ((∏ j ∈ Finset.univ.erase k, x j) *
          (∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (x j - x i))) := by ring
    _ = (∏ j ∈ Finset.univ.erase k, x j) *
        (∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (x j - x i)) := by
          rw [hcancel, one_mul]

/-- Multiplying `dysonPoly` by a monomial shifts the extracted coefficient. -/
lemma coeff_monomial_mul_one {σ : Type*} [DecidableEq σ] (s t : σ →₀ ℕ) (p : MvPolynomial σ ℤ) :
    coeff (s + t) (monomial s 1 * p) = coeff t p := by
  classical
  rw [coeff_monomial_mul']
  simp

/-- Express `∏_{j ∈ s} X j` as a single monomial. -/
lemma prod_X_eq_monomial {σ : Type*} [DecidableEq σ] (s : Finset σ) :
    (∏ j ∈ s, (X j : MvPolynomial σ ℤ)) = monomial (∑ j ∈ s, Finsupp.single j 1) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul, one_mul]

/-- Relabeling invariance of `dysonPoly` under a permutation of `Fin m`. -/
lemma rename_dysonPoly {m : ℕ} (e : Fin m ≃ Fin m) (a : Fin m → ℕ) :
    MvPolynomial.rename e (dysonPoly m a) = dysonPoly m (a ∘ e.symm) := by
  unfold dysonPoly
  rw [map_prod]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [map_prod]
  have heq_set : (Finset.univ.erase i).image e = Finset.univ.erase (e i) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨x, hxi, rfl⟩
      exact fun h => hxi (e.injective h)
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      intro h
      exact hy (by rw [← h, e.apply_symm_apply])
  rw [← heq_set, Finset.prod_image (fun x _ y _ h => e.injective h)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [map_pow, map_sub, rename_X]

/-- Evaluation lemma for `dysonExp`. -/
lemma dysonExp_apply {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    dysonExp m a j = ∑ i ∈ Finset.univ.erase j, a i := by
  simp [dysonExp]

/-- Relabeling invariance of `dysonExp` under a permutation of `Fin m`. -/
lemma mapDomain_dysonExp {m : ℕ} (e : Fin m ≃ Fin m) (a : Fin m → ℕ) :
    Finsupp.mapDomain e (dysonExp m a) = dysonExp m (a ∘ e.symm) := by
  ext y
  rw [Finsupp.mapDomain_equiv_apply, dysonExp_apply, dysonExp_apply]
  have heq_set : (Finset.univ.erase (e.symm y)).image e = Finset.univ.erase y := by
    ext z
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h => hx (by rw [← h, e.symm_apply_apply])
    · intro hz
      refine ⟨e.symm z, fun h => hz (e.symm.injective h), e.apply_symm_apply z⟩
  rw [← heq_set, Finset.sum_image (fun x _ z _ h => e.injective h)]
  refine Finset.sum_congr rfl fun i _ => by simp

/-- Extracting the `dysonExp` coefficient when `a 0 = 0` reduces from `m + 1` to `m`. -/
lemma dyson_coeff_zero_head (m : ℕ) (a : Fin (m + 1) → ℕ) (h0 : a 0 = 0) :
    coeff (dysonExp (m + 1) a) (dysonPoly (m + 1) a) =
    coeff (dysonExp m (fun i => a i.succ)) (dysonPoly m (fun i => a i.succ)) := by
  let a' : Fin m → ℕ := fun i => a i.succ
  let e := MvPolynomial.finSuccEquiv ℤ m
  -- Decompose `dysonPoly (m + 1) a` into factors containing `X 0` and `dysonPoly m a'`
  have hpoly : e (dysonPoly (m + 1) a) =
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin m) ℤ)) ^ a' i) *
      Polynomial.C (dysonPoly m a') := by
    unfold dysonPoly
    rw [Fin.prod_univ_succ]
    simp only [h0, pow_zero, Finset.prod_const_one, one_mul, map_prod]
    have hsplit : ∀ i : Fin m,
        e (∏ j ∈ Finset.univ.erase i.succ, (X j - X i.succ) ^ a i.succ) =
        (Polynomial.X - Polynomial.C (X i)) ^ a' i *
        Polynomial.C (∏ j ∈ Finset.univ.erase i, (X j - X i) ^ a' i) := by
      intro i
      have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase i.succ := by
        simp [(Fin.succ_ne_zero i).symm]
      rw [← Finset.mul_prod_erase _ _ h0mem, map_mul]
      have hhead : e ((X 0 - X i.succ : MvPolynomial (Fin (m + 1)) ℤ) ^ a i.succ) =
          (Polynomial.X - Polynomial.C (X i)) ^ a' i := by
        rw [map_pow, map_sub, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
      rw [hhead]
      have htail : e (∏ j ∈ (Finset.univ.erase i.succ).erase 0, (X j - X i.succ) ^ a i.succ) =
          Polynomial.C (∏ j ∈ Finset.univ.erase i, (X j - X i) ^ a' i) := by
        have htail_set : (Finset.univ.erase i.succ).erase 0 =
            (Finset.univ.erase i).image Fin.succ := by
          ext x
          refine Fin.cases ?_ ?_ x
          · simp
          · intro j
            simp [Fin.succ_ne_zero, Fin.succ_inj]
        rw [htail_set, Finset.prod_image (fun x _ y _ h => Fin.succ_injective _ h),
          map_prod, map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow, map_sub, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ,
          ← Polynomial.C_sub, ← Polynomial.C_pow]
      rw [htail]
    rw [Finset.prod_congr rfl fun i _ => (map_prod e _ _).symm]
    rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib]
    congr 1
    rw [show (∏ i : Fin m, Polynomial.C (∏ j ∈ Finset.univ.erase i, (X j - X i) ^ a' i)) =
        ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, Polynomial.C ((X j - X i) ^ a' i) from
      Finset.prod_congr rfl fun i _ => map_prod Polynomial.C _ _]
  let P : Polynomial (MvPolynomial (Fin m) ℤ) :=
    ∏ i : Fin m, (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin m) ℤ)) ^ a' i
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow _
  have hP_deg : P.natDegree = ∑ i : Fin m, a' i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hd0 : dysonExp (m + 1) a 0 = ∑ i : Fin m, a' i := by
    rw [dysonExp_apply]
    have hset : Finset.univ.erase (0 : Fin (m + 1)) = Finset.univ.image Fin.succ := by
      ext x
      refine Fin.cases ?_ ?_ x <;> simp [Fin.succ_ne_zero]
    rw [hset, Finset.sum_image (fun x _ y _ h => Fin.succ_injective _ h)]
  have hdtail : (dysonExp (m + 1) a).tail = dysonExp m a' := by
    ext j
    rw [Finsupp.tail_apply, dysonExp_apply, dysonExp_apply]
    have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase j.succ := by
      simp [(Fin.succ_ne_zero j).symm]
    rw [← Finset.add_sum_erase _ _ h0mem, h0, zero_add]
    have hset : (Finset.univ.erase j.succ).erase 0 = (Finset.univ.erase j).image Fin.succ := by
      ext x
      refine Fin.cases ?_ ?_ x <;> simp [Fin.succ_ne_zero, Fin.succ_inj]
    rw [hset, Finset.sum_image (fun x _ y _ h => Fin.succ_injective _ h)]
  have hcoeff := MvPolynomial.finSuccEquiv_coeff_coeff (R := ℤ) (n := m)
    (dysonExp m a') (dysonPoly (m + 1) a) (∑ i : Fin m, a' i)
  have hcons : (dysonExp m a').cons (∑ i : Fin m, a' i) = dysonExp (m + 1) a := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [Finsupp.cons_zero, hd0]
    · intro k
      have hk := congrArg (fun f : Fin m →₀ ℕ => f k) hdtail
      simpa [Finsupp.cons_succ, Finsupp.tail_apply] using hk.symm
  rw [hcons, hpoly, Polynomial.coeff_mul_C, ← hP_deg, hP_monic.coeff_natDegree, one_mul] at hcoeff
  exact hcoeff.symm

/-- Pascal recurrence for `Nat.multinomial` when all exponents are positive. -/
lemma multinomial_pascal {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (hpos : ∀ k, 1 ≤ a k) :
    (∑ k : Fin m, Nat.multinomial Finset.univ (Function.update a k (a k - 1))) =
    Nat.multinomial Finset.univ a := by
  have hprod_pos : 0 < ∏ i : Fin m, (a i)! :=
    Finset.prod_pos fun i _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left hprod_pos
  rw [Nat.multinomial_spec, Finset.mul_sum]
  have hterm : ∀ k : Fin m,
      (∏ i : Fin m, (a i)!) * Nat.multinomial Finset.univ (Function.update a k (a k - 1)) =
      a k * (∑ i : Fin m, a i - 1)! := by
    intro k
    have hfac : (∏ i : Fin m, (a i)!) =
        a k * (∏ i : Fin m, (Function.update a k (a k - 1) i)!) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (a i)!) (Finset.mem_univ k)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => (Function.update a k (a k - 1) i)!) (Finset.mem_univ k)]
      simp only [Function.update_self]
      have heq : ∏ i ∈ Finset.univ.erase k, (Function.update a k (a k - 1) i)! =
          ∏ i ∈ Finset.univ.erase k, (a i)! :=
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [heq]
      have hak : (a k)! = a k * (a k - 1)! := by
        cases h : a k with
        | zero => have := hpos k; omega
        | succ n => simp [Nat.factorial_succ]
      rw [hak, mul_assoc]
    have hsum : (∑ i : Fin m, Function.update a k (a k - 1) i) = (∑ i : Fin m, a i) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update a k (a k - 1)) (Finset.mem_univ k)]
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)]
      simp only [Function.update_self]
      have heq : ∑ i ∈ Finset.univ.erase k, Function.update a k (a k - 1) i =
          ∑ i ∈ Finset.univ.erase k, a i :=
        Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [heq]
      have := hpos k
      omega
    rw [hfac, mul_assoc, Nat.multinomial_spec, hsum]
  simp_rw [hterm, ← Finset.sum_mul]
  cases m with
  | zero => omega
  | succ m' =>
    have hSpos : 1 ≤ ∑ i : Fin (m' + 1), a i :=
      le_trans (hpos 0) (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ 0))
    cases hS : ∑ i : Fin (m' + 1), a i with
    | zero => omega
    | succ s => simp [Nat.factorial_succ]



/-- Good's proof of Dyson's constant-term identity:
`coeff (dysonExp m a) (dysonPoly m a) = Nat.multinomial univ a`. -/
lemma dyson_coeff (m : ℕ) (a : Fin m → ℕ) :
    coeff (dysonExp m a) (dysonPoly m a) = (Nat.multinomial Finset.univ a : ℤ) := by
  suffices h : ∀ (N m : ℕ) (a : Fin m → ℕ), m + ∑ i : Fin m, a i = N →
      coeff (dysonExp m a) (dysonPoly m a) = (Nat.multinomial Finset.univ a : ℤ) by
    exact h (m + ∑ i : Fin m, a i) m a rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m a hN
    cases m with
    | zero =>
      have h0 : dysonExp 0 a = 0 := Subsingleton.elim _ _
      rw [h0]; simp [dysonPoly, Nat.multinomial]
    | succ m' =>
      by_cases hex : ∃ k : Fin (m' + 1), a k = 0
      · rcases hex with ⟨k, hk⟩
        let e : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.swap 0 k
        let b : Fin (m' + 1) → ℕ := a ∘ e.symm
        have hb0 : b 0 = 0 := by simp [b, e, hk]
        have hrel : coeff (dysonExp (m' + 1) a) (dysonPoly (m' + 1) a) =
            coeff (dysonExp (m' + 1) b) (dysonPoly (m' + 1) b) := by
          have h1 := coeff_rename_mapDomain e e.injective (dysonPoly (m' + 1) a) (dysonExp (m' + 1) a)
          rw [rename_dysonPoly, mapDomain_dysonExp] at h1
          exact h1.symm
        rw [hrel, dyson_coeff_zero_head m' b hb0]
        have hsum_b : ∑ i : Fin m', b i.succ = ∑ i : Fin (m' + 1), a i := by
          have htot : ∑ i : Fin (m' + 1), b i = ∑ i : Fin (m' + 1), a i :=
            Fintype.sum_equiv e.symm _ _ fun _ => rfl
          rw [Fin.sum_univ_succ, hb0, zero_add] at htot
          exact htot
        have hlt : m' + ∑ i : Fin m', b i.succ < N := by omega
        rw [ih _ hlt m' (fun i : Fin m' => b i.succ) rfl]
        congr 1
        have hmul_eq : Nat.multinomial Finset.univ b = Nat.multinomial Finset.univ a := by
          have h1 : ∏ i : Fin (m' + 1), (b i)! = ∏ i : Fin (m' + 1), (a i)! :=
            Fintype.prod_equiv e.symm _ _ fun _ => rfl
          have h2 : ∑ i : Fin (m' + 1), b i = ∑ i : Fin (m' + 1), a i :=
            Fintype.sum_equiv e.symm _ _ fun _ => rfl
          apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => Nat.factorial_pos (a i))
          rw [Nat.multinomial_spec, ← h1, Nat.multinomial_spec, h2]
        have hmul_tail : Nat.multinomial Finset.univ (fun i : Fin m' => b i.succ) =
            Nat.multinomial Finset.univ b := by
          have h1 : ∏ i : Fin (m' + 1), (b i)! = ∏ i : Fin m', (b i.succ)! := by
            rw [Fin.prod_univ_succ, hb0, Nat.factorial_zero, one_mul]
          have h2 : ∑ i : Fin (m' + 1), b i = ∑ i : Fin m', b i.succ := by
            rw [Fin.sum_univ_succ, hb0, zero_add]
          apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun (i : Fin m') _ => Nat.factorial_pos (b i.succ))
          rw [Nat.multinomial_spec, ← h1, Nat.multinomial_spec, h2]
        rw [hmul_tail, hmul_eq]
      · push Not at hex
        have hpos : ∀ k : Fin (m' + 1), 1 ≤ a k := fun k => Nat.pos_of_ne_zero (hex k)
        have hsplit : dysonPoly (m' + 1) a =
            ∑ k : Fin (m' + 1),
              (∏ j ∈ Finset.univ.erase k, (X j : MvPolynomial (Fin (m' + 1)) ℤ)) *
              dysonPoly (m' + 1) (Function.update a k (a k - 1)) := by
          have hgood := dyson_good_identity (m' + 1) (by omega)
          have hbase : dysonPoly (m' + 1) a =
              dysonPoly (m' + 1) (fun i => a i - 1) *
              (∏ i : Fin (m' + 1), ∏ j ∈ Finset.univ.erase i, (X j - X i)) := by
            unfold dysonPoly
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hi := hpos i
            rw [← pow_succ, Nat.sub_add_cancel hi]
          rw [hbase, hgood, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show dysonPoly (m' + 1) (fun i => a i - 1) *
                ((∏ j ∈ Finset.univ.erase k, X j) *
                  ∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (X j - X i)) =
              (∏ j ∈ Finset.univ.erase k, X j) *
                (dysonPoly (m' + 1) (fun i => a i - 1) *
                  ∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i, (X j - X i)) by ring]
          congr 1
          unfold dysonPoly
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i => ∏ j ∈ Finset.univ.erase i, (X j - X i) ^ Function.update a k (a k - 1) i)
            (Finset.mem_univ k)]
          simp only [Function.update_self]
          rw [mul_assoc]
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← pow_succ, Nat.sub_add_cancel (hpos i)]
        rw [hsplit, coeff_sum]
        have hstep : ∀ k : Fin (m' + 1),
            coeff (dysonExp (m' + 1) a)
              ((∏ j ∈ Finset.univ.erase k, (X j : MvPolynomial (Fin (m' + 1)) ℤ)) *
                dysonPoly (m' + 1) (Function.update a k (a k - 1))) =
            (Nat.multinomial Finset.univ (Function.update a k (a k - 1)) : ℤ) := by
          intro k
          let sk : Fin (m' + 1) →₀ ℕ := ∑ j ∈ Finset.univ.erase k, Finsupp.single j 1
          have hexp : dysonExp (m' + 1) a =
              sk + dysonExp (m' + 1) (Function.update a k (a k - 1)) := by
            ext j
            simp only [sk, Finsupp.add_apply, dysonExp_apply,
              Finsupp.finsetSum_apply, Finsupp.single_apply]
            by_cases hjk : j = k
            · subst hjk
              simp only [Finset.sum_ite_eq', Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
                ↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun i hi =>
                (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm
            · have hkmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
              have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
              rw [Finset.sum_ite_eq', if_pos hjmem]
              rw [← Finset.add_sum_erase (Finset.univ.erase j) a hkmem]
              rw [← Finset.add_sum_erase (Finset.univ.erase j) (Function.update a k (a k - 1)) hkmem]
              simp only [Function.update_self]
              have heq : ∑ i ∈ (Finset.univ.erase j).erase k, Function.update a k (a k - 1) i =
                  ∑ i ∈ (Finset.univ.erase j).erase k, a i :=
                Finset.sum_congr rfl fun i hi =>
                  Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
              rw [heq]
              have := hpos k
              omega
          rw [prod_X_eq_monomial, hexp, coeff_monomial_mul_one]
          have hsum_lt : m' + 1 + ∑ i : Fin (m' + 1), Function.update a k (a k - 1) i < N := by
            rw [← hN]
            have hs : ∑ i : Fin (m' + 1), Function.update a k (a k - 1) i < ∑ i : Fin (m' + 1), a i := by
              rw [← Finset.add_sum_erase Finset.univ (Function.update a k (a k - 1)) (Finset.mem_univ k)]
              rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ k)]
              simp only [Function.update_self]
              have heq : ∑ i ∈ Finset.univ.erase k, Function.update a k (a k - 1) i =
                  ∑ i ∈ Finset.univ.erase k, a i :=
                Finset.sum_congr rfl fun i hi =>
                  Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
              rw [heq]
              have := hpos k
              omega
            omega
          exact ih _ hsum_lt (m' + 1) _ rfl
        simp_rw [hstep]
        exact_mod_cast multinomial_pascal (by omega) a hpos

/-! ### Part 3: Top-degree homogeneous component helpers -/

lemma totalDegree_le_of_mul {R : Type*} [CommSemiring R] {σ : Type*}
    {p q : MvPolynomial σ R} {dp dq : ℕ} (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) :
    (p * q).totalDegree ≤ dp + dq :=
  le_trans (totalDegree_mul p q) (Nat.add_le_add hp hq)

lemma homogeneousComponent_mul_of_le {R : Type*} [CommSemiring R] {σ : Type*}
    {p q : MvPolynomial σ R} {dp dq : ℕ} (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) :
    homogeneousComponent (dp + dq) (p * q) =
    homogeneousComponent dp p * homogeneousComponent dq q := by
  classical
  ext u
  rw [coeff_homogeneousComponent]
  by_cases hu : u.degree = dp + dq
  · rw [if_pos hu, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun st hst => ?_
    have hst_eq : st.1 + st.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hst
    have hdeg_sum : st.1.degree + st.2.degree = dp + dq := by
      rw [← map_add, hst_eq, hu]
    by_cases h1 : coeff st.1 p = 0
    · simp [h1, coeff_homogeneousComponent]
    · by_cases h2 : coeff st.2 q = 0
      · simp [h2, coeff_homogeneousComponent]
      · have hle1 : st.1.degree ≤ dp := le_trans (le_totalDegree (mem_support_iff.mpr h1)) hp
        have hle2 : st.2.degree ≤ dq := le_trans (le_totalDegree (mem_support_iff.mpr h2)) hq
        have heq1 : st.1.degree = dp := by omega
        have heq2 : st.2.degree = dq := by omega
        rw [coeff_homogeneousComponent, coeff_homogeneousComponent, if_pos heq1, if_pos heq2]
  · rw [if_neg hu]
    symm
    have hhom : (homogeneousComponent dp p * homogeneousComponent dq q).IsHomogeneous (dp + dq) :=
      (homogeneousComponent_isHomogeneous dp p).mul (homogeneousComponent_isHomogeneous dq q)
    exact hhom.coeff_eq_zero hu

lemma homogeneousComponent_prod_of_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    homogeneousComponent (∑ i ∈ s, d i) (∏ i ∈ s, f i) =
    ∏ i ∈ s, homogeneousComponent (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact homogeneousComponent_of_mem (R := R) (σ := σ)
      (by rw [mem_homogeneousSubmodule]; exact isHomogeneous_one σ R)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : (f a).totalDegree ≤ d a := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i := by
      refine le_trans (totalDegree_finsetProd s f) ?_
      exact Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [homogeneousComponent_mul_of_le hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma totalDegree_X_le_one {R : Type*} [CommSemiring R] {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  rw [X]
  exact le_trans (totalDegree_monomial_le (Finsupp.single i 1) (1 : R)) (by simp)

lemma totalDegree_X_sq_sub_C {R : Type*} [CommRing R] {σ : Type*} (i : σ) (c : R) :
    (X i ^ 2 - C c : MvPolynomial σ R).totalDegree ≤ 2 := by
  refine le_trans (totalDegree_sub _ _) (max_le ?_ (by simp))
  have h1 := totalDegree_X_le_one (R := R) i
  exact le_trans (totalDegree_pow _ _) (by omega)

lemma homogeneousComponent_X_sq_sub_C {R : Type*} [CommRing R] {σ : Type*} (i : σ) (c : R) :
    homogeneousComponent 2 (X i ^ 2 - C c : MvPolynomial σ R) = X i ^ 2 := by
  classical
  have hx2 : (X i ^ 2 : MvPolynomial σ R) = monomial (Finsupp.single i 2) 1 := by
    rw [X, pow_two, monomial_mul, one_mul, ← Finsupp.single_add]
  rw [map_sub, hx2]
  have hmem : (monomial (Finsupp.single i 2) (1 : R)).IsHomogeneous 2 := by
    intro d hd
    have heq : d = Finsupp.single i 2 := by
      by_contra hne
      apply hd
      simp [coeff_monomial, Ne.symm hne]
    subst heq
    rw [Finsupp.weight_apply, Finsupp.sum_single_index rfl]
    simp
  rw [homogeneousComponent_of_mem (by rwa [mem_homogeneousSubmodule]), if_pos rfl]
  have hc : homogeneousComponent 2 (C c : MvPolynomial σ R) = 0 := by
    ext u
    rw [coeff_homogeneousComponent]
    split_ifs with hu
    · rw [coeff_C]
      split_ifs with h0
      · subst h0; simp at hu
      · rfl
    · rfl
  rw [hc, sub_zero]

lemma totalDegree_X_sub_X_sq_sub_C {R : Type*} [CommRing R] {σ : Type*} (i j : σ) (c : R) :
    ((X i - X j) ^ 2 - C c : MvPolynomial σ R).totalDegree ≤ 2 := by
  refine le_trans (totalDegree_sub _ _) (max_le ?_ (by simp))
  refine le_trans (totalDegree_pow _ _) ?_
  have h1 : (X i - X j : MvPolynomial σ R).totalDegree ≤ 1 :=
    le_trans (totalDegree_sub _ _) (max_le (totalDegree_X_le_one (R := R) i) (totalDegree_X_le_one (R := R) j))
  omega

lemma homogeneousComponent_X_sub_X_sq_sub_C {R : Type*} [CommRing R] {σ : Type*} (i j : σ) (c : R) :
    homogeneousComponent 2 ((X i - X j) ^ 2 - C c : MvPolynomial σ R) = (X i - X j) ^ 2 := by
  classical
  rw [map_sub]
  have hhom : ((X i - X j) ^ 2 : MvPolynomial σ R).IsHomogeneous 2 := by
    have h1 : (X i - X j : MvPolynomial σ R).IsHomogeneous 1 :=
      (isHomogeneous_X R i).sub (isHomogeneous_X R j)
    simpa [pow_two] using h1.mul h1
  rw [homogeneousComponent_of_mem (by rwa [mem_homogeneousSubmodule]), if_pos rfl]
  have hc : homogeneousComponent 2 (C c : MvPolynomial σ R) = 0 := by
    ext u
    rw [coeff_homogeneousComponent]
    split_ifs with hu
    · rw [coeff_C]
      split_ifs with h0
      · subst h0; simp at hu
      · rfl
    · rfl
  rw [hc, sub_zero]

/-! ### Part 4: Preissmann–Mischler theorem (`→` via Combinatorial Nullstellensatz, `←` via parity) -/

lemma dysonPoly_two_eq_pairs (m : ℕ) :
    ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 < q.2),
      ((X p.1 - X p.2 : MvPolynomial (Fin m) ℤ) ^ 4) =
    dysonPoly m (fun _ => 2) := by
  let Slt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 < q.2)
  let Sgt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.2 < q.1)
  let Sne := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 ≠ q.2)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : Slt ∪ Sgt = Sne := by
    ext q
    simp only [Slt, Sgt, Sne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hswap : ∏ p ∈ Sgt, ((X p.2 - X p.1 : MvPolynomial (Fin m) ℤ) ^ 2) =
      ∏ p ∈ Slt, ((X p.2 - X p.1 : MvPolynomial (Fin m) ℤ) ^ 2) := by
    refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      ring
  have hprod_ne : ∏ p ∈ Sne, ((X p.2 - X p.1 : MvPolynomial (Fin m) ℤ) ^ 2) =
      dysonPoly m (fun _ => 2) := by
    unfold dysonPoly
    dsimp only
    rw [show (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (X j - X i : MvPolynomial (Fin m) ℤ) ^ 2) =
        ∏ q ∈ Finset.univ.sigma (fun i : Fin m => Finset.univ.erase i),
          (X q.2 - X q.1 : MvPolynomial (Fin m) ℤ) ^ 2 from
      (Finset.prod_sigma Finset.univ (fun i : Fin m => Finset.univ.erase i)
        (fun q => (X q.2 - X q.1 : MvPolynomial (Fin m) ℤ) ^ 2)).symm]
    refine Finset.prod_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sne, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Finset.mem_sigma, Finset.mem_erase, Ne.symm hp]
    · intro p₁ _ p₂ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hq
      exact ⟨(q.1, q.2), by simp [Sne, Ne.symm hq], rfl⟩
    · intro _ _; rfl
  rw [← hprod_ne, ← hunion, Finset.prod_union hdisj, hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => by ring

lemma card_pairs_lt (m : ℕ) :
    2 * ((Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 < q.2)).card = m * m - m := by
  let Slt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 < q.2)
  let Sgt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.2 < q.1)
  let Sne := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 ≠ q.2)
  let Seq := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 = q.2)
  have hdisj1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion1 : Slt ∪ Sgt = Sne := by
    ext q
    simp only [Slt, Sgt, Sne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hcard_eq : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; exact ⟨(p.2, p.1), by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
  have hSne_card : Sne.card = m * m - m := by
    have hdisj2 : Disjoint Sne Seq := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Sne, Seq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    have hunion2 : Sne ∪ Seq = Finset.univ := by
      ext q
      simp only [Sne, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq _ _
    have htot := Finset.card_union_of_disjoint hdisj2
    rw [hunion2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    have hSeq : Seq.card = m := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (Finset.card_fin m)
      · intro p₁ h1 p₂ h2 heq
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Prod.ext heq (h1.symm.trans (heq.trans h2))
      · intro i _; exact ⟨(i, i), by simp [Seq], rfl⟩
    omega
  have hc := Finset.card_union_of_disjoint hdisj1
  rw [hunion1, hcard_eq, hSne_card] at hc
  change 2 * Slt.card = m * m - m
  omega

lemma preissmann_mischler_prime (m : ℕ) (hm : 1 ≤ m) (hp : (2 * m + 1).Prime)
    (d : Fin m → ZMod (2 * m + 1)) (hd : ∀ i, d i ≠ 0) :
    HasIccPairing m d := by
  let p := 2 * m + 1
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨by omega⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let Slt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1 < q.2)
  let F1 : MvPolynomial (Fin m) (ZMod p) :=
    ∏ i : Fin m, (X i ^ 2 - C (d i ^ 2))
  let F2 : MvPolynomial (Fin m) (ZMod p) :=
    ∏ q ∈ Slt, (((X q.1 - X q.2) ^ 2 - C ((d q.1 - d q.2) ^ 2)) *
      ((X q.1 - X q.2) ^ 2 - C ((d q.1 + d q.2) ^ 2)))
  let F : MvPolynomial (Fin m) (ZMod p) := F1 * F2
  have hF1_deg : F1.totalDegree ≤ 2 * m := by
    refine le_trans (totalDegree_finsetProd _ _) ?_
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (f := fun i => (X i ^ 2 - C (d i ^ 2) : MvPolynomial (Fin m) (ZMod p)).totalDegree)
      (g := fun _ => 2) (fun i _ => totalDegree_X_sq_sub_C i (d i ^ 2))
    simpa [mul_comm] using hle
  have hF2_deg : F2.totalDegree ≤ 4 * Slt.card := by
    refine le_trans (totalDegree_finsetProd _ _) ?_
    have hle := Finset.sum_le_sum (s := Slt)
      (f := fun q : Fin m × Fin m =>
        (((X q.1 - X q.2) ^ 2 - C ((d q.1 - d q.2) ^ 2)) *
          ((X q.1 - X q.2) ^ 2 - C ((d q.1 + d q.2) ^ 2)) :
            MvPolynomial (Fin m) (ZMod p)).totalDegree)
      (g := fun _ => 4) (fun q _ =>
        totalDegree_le_of_mul (totalDegree_X_sub_X_sq_sub_C _ _ _)
          (totalDegree_X_sub_X_sq_sub_C _ _ _))
    simp only [Finset.sum_const, smul_eq_mul, mul_comm Slt.card 4] at hle
    exact hle
  have hdeg_eq : 2 * m + 4 * Slt.card = 2 * m * m := by
    have hc : 2 * Slt.card = m * m - m := card_pairs_lt m
    have hle : m ≤ m * m := Nat.le_mul_self m
    have h2 : 4 * Slt.card = 2 * (m * m - m) := by omega
    rw [h2, Nat.mul_sub_left_distrib]
    have hle2 : 2 * m ≤ 2 * (m * m) := Nat.mul_le_mul_left 2 hle
    calc 2 * m + (2 * (m * m) - 2 * m) = 2 * (m * m) := Nat.add_sub_of_le hle2
      _ = 2 * m * m := by ring
  have hF_deg_le : F.totalDegree ≤ 2 * m * m := by
    rw [← hdeg_eq]
    exact totalDegree_le_of_mul hF1_deg hF2_deg
  have hF1_top : homogeneousComponent (2 * m) F1 =
      ∏ i : Fin m, (X i ^ 2 : MvPolynomial (Fin m) (ZMod p)) := by
    have h := homogeneousComponent_prod_of_le (Finset.univ : Finset (Fin m))
      (fun i => (X i ^ 2 - C (d i ^ 2) : MvPolynomial (Fin m) (ZMod p)))
      (fun _ => 2) (fun i _ => totalDegree_X_sq_sub_C i _)
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm m 2] at h
    rw [h]
    exact Finset.prod_congr rfl fun i _ => homogeneousComponent_X_sq_sub_C i _
  have hF2_top : homogeneousComponent (4 * Slt.card) F2 =
      ∏ q ∈ Slt, ((X q.1 - X q.2 : MvPolynomial (Fin m) (ZMod p)) ^ 4) := by
    have h := homogeneousComponent_prod_of_le Slt
      (fun q : Fin m × Fin m =>
        (((X q.1 - X q.2) ^ 2 - C ((d q.1 - d q.2) ^ 2)) *
          ((X q.1 - X q.2) ^ 2 - C ((d q.1 + d q.2) ^ 2)) : MvPolynomial (Fin m) (ZMod p)))
      (fun _ => 4) (fun q _ =>
        totalDegree_le_of_mul (totalDegree_X_sub_X_sq_sub_C _ _ _)
          (totalDegree_X_sub_X_sq_sub_C _ _ _))
    simp only [Finset.sum_const, smul_eq_mul, mul_comm Slt.card 4] at h
    rw [h]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hmul := homogeneousComponent_mul_of_le
      (totalDegree_X_sub_X_sq_sub_C (R := ZMod p) q.1 q.2 ((d q.1 - d q.2) ^ 2))
      (totalDegree_X_sub_X_sq_sub_C (R := ZMod p) q.1 q.2 ((d q.1 + d q.2) ^ 2))
    rw [show (2 : ℕ) + 2 = 4 by norm_num] at hmul
    rw [hmul, homogeneousComponent_X_sub_X_sq_sub_C, homogeneousComponent_X_sub_X_sq_sub_C]
    ring
  have hF_top : homogeneousComponent (2 * m * m) F =
      (∏ i : Fin m, (X i ^ 2 : MvPolynomial (Fin m) (ZMod p))) *
      MvPolynomial.map (Int.castRingHom (ZMod p)) (dysonPoly m (fun _ => 2)) := by
    rw [← hdeg_eq, homogeneousComponent_mul_of_le hF1_deg hF2_deg, hF1_top, hF2_top]
    congr 1
    rw [← dysonPoly_two_eq_pairs m, map_prod]
    exact Finset.prod_congr rfl fun q _ => by simp [map_pow, map_sub]
  let t : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 2 * m)
  have ht_deg : t.degree = 2 * m * m := by
    change ∑ i ∈ t.support, t i = 2 * m * m
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
      simpa [Finsupp.mem_support_iff] using hi)]
    simp [t]
    ring
  have hcoeff_eq : coeff t F = (Nat.multinomial Finset.univ (fun _ : Fin m => 2) : ZMod p) := by
    have h1 : coeff t F = coeff t (homogeneousComponent (2 * m * m) F) := by
      rw [coeff_homogeneousComponent, if_pos ht_deg]
    rw [h1, hF_top]
    have hprodX : (∏ i : Fin m, (X i ^ 2 : MvPolynomial (Fin m) (ZMod p))) =
        monomial (∑ i : Fin m, Finsupp.single i 2) 1 := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp [monomial_zero']
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          show (X a ^ 2 : MvPolynomial (Fin m) (ZMod p)) = monomial (Finsupp.single a 2) 1 by
            rw [X, pow_two, monomial_mul, one_mul, ← Finsupp.single_add],
          monomial_mul, one_mul]
    have ht_split : t = (∑ i : Fin m, Finsupp.single i 2) + dysonExp m (fun _ => 2) := by
      ext j
      simp only [t, Finsupp.add_apply, dysonExp_apply,
        Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_erase_of_mem, Finset.card_fin, smul_eq_mul]
      change 2 * m = 2 + (m - 1) * 2
      omega
    rw [hprodX, ht_split, coeff_monomial_mul', if_pos le_self_add]
    simp only [add_tsub_cancel_left, one_mul, coeff_map, dyson_coeff m (fun _ => 2), map_natCast]
  have hcoeff_ne : coeff t F ≠ 0 := by
    rw [hcoeff_eq]
    intro h0
    have hdvd : p ∣ Nat.multinomial Finset.univ (fun _ : Fin m => 2) :=
      (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hspec : (∏ _i : Fin m, (2)!) * Nat.multinomial Finset.univ (fun _ : Fin m => 2) =
        (∑ _i : Fin m, 2)! := Nat.multinomial_spec _ _
    have hdvd_fac : p ∣ (2 * m)! := by
      have : (∑ _i : Fin m, 2) = 2 * m := by simp [mul_comm]
      rw [← this, ← hspec]
      exact dvd_mul_of_dvd_right hdvd _
    have hle : p ≤ 2 * m := (hp.dvd_factorial).mp hdvd_fac
    omega
  have hF_deg : F.totalDegree = t.degree :=
    le_antisymm (ht_deg.symm ▸ hF_deg_le) (le_totalDegree (mem_support_iff.mpr hcoeff_ne))
  have hS : ∀ i : Fin m, t i < (Finset.univ : Finset (ZMod p)).card := by
    intro i
    simp [t, p]
  obtain ⟨y, _, hy⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
    F t hcoeff_ne hF_deg (fun _ => Finset.univ) hS
  have hF1_ne : eval y F1 ≠ 0 := left_ne_zero_of_mul (by simpa [F] using hy)
  have hF2_ne : eval y F2 ≠ 0 := right_ne_zero_of_mul (by simpa [F] using hy)
  let a : Fin m → ZMod p := fun i => (y i + d i) / 2
  let b : Fin m → ZMod p := fun i => (y i - d i) / 2
  apply hasIccPairing_of_zmod m d a b
  · intro i
    have hterm : y i ^ 2 - d i ^ 2 ≠ 0 := by
      intro h0
      apply hF1_ne
      simp only [F1, map_prod, map_sub, map_pow, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have hfac : y i ^ 2 - d i ^ 2 = (y i + d i) * (y i - d i) := by ring
    rw [hfac] at hterm
    exact ⟨div_ne_zero (left_ne_zero_of_mul hterm) h2ne,
      div_ne_zero (right_ne_zero_of_mul hterm) h2ne⟩
  · intro u v huv
    have hpair_ne : ∀ i j : Fin m, i < j →
        ((y i - y j) ^ 2 - (d i - d j) ^ 2) * ((y i - y j) ^ 2 - (d i + d j) ^ 2) ≠ 0 := by
      intro i j hij h0
      apply hF2_ne
      simp only [F2, map_prod, map_mul, map_sub, map_pow, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) h0
    have hdiff_ab : ∀ i j : Fin m, i < j →
        a i ≠ a j ∧ b i ≠ b j ∧ a i ≠ b j ∧ b i ≠ a j := by
      intro i j hij
      have hp := hpair_ne i j hij
      have h1 := left_ne_zero_of_mul hp
      have h2 := right_ne_zero_of_mul hp
      have h1' : ((y i - y j) + (d i - d j)) * ((y i - y j) - (d i - d j)) ≠ 0 := by
        convert h1 using 1; ring
      have h2' : ((y i - y j) + (d i + d j)) * ((y i - y j) - (d i + d j)) ≠ 0 := by
        convert h2 using 1; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; apply left_ne_zero_of_mul h1'
        have := congrArg (· * 2) h; simp only [a, div_mul_cancel₀ _ h2ne] at this
        linear_combination this
      · intro h; apply right_ne_zero_of_mul h1'
        have := congrArg (· * 2) h; simp only [b, div_mul_cancel₀ _ h2ne] at this
        linear_combination this
      · intro h; apply left_ne_zero_of_mul h2'
        have := congrArg (· * 2) h; simp only [a, b, div_mul_cancel₀ _ h2ne] at this
        linear_combination this
      · intro h; apply right_ne_zero_of_mul h2'
        have := congrArg (· * 2) h; simp only [a, b, div_mul_cancel₀ _ h2ne] at this
        linear_combination this
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ((hdiff_ab i j hij).1 huv).elim
        · rfl
        · exact ((hdiff_ab j i hji).1 huv.symm).elim
      | inr j =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ((hdiff_ab i j hij).2.2.1 huv).elim
        · have huv' : a i = b i := huv
          have hab : a i - b i = d i := by simp only [a, b]; rw [← sub_div]; field_simp [h2ne]; ring
          exact (hd i (by rw [← hab, huv', sub_self])).elim
        · exact ((hdiff_ab j i hji).2.2.2 huv.symm).elim
    | inr i =>
      cases v with
      | inl j =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ((hdiff_ab i j hij).2.2.2 huv).elim
        · have huv' : b i = a i := huv
          have hab : a i - b i = d i := by simp only [a, b]; rw [← sub_div]; field_simp [h2ne]; ring
          exact (hd i (by rw [← hab, huv', sub_self])).elim
        · exact ((hdiff_ab j i hji).2.2.1 huv.symm).elim
      | inr j =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ((hdiff_ab i j hij).2.1 huv).elim
        · rfl
        · exact ((hdiff_ab j i hji).2.1 huv.symm).elim
  · intro i
    simp only [a, b, ← sub_div, add_sub_sub_cancel]
    have h2d : d i + d i = d i * 2 := by ring
    rw [h2d, mul_div_cancel_right₀ _ h2ne]

lemma preissmann_mischler_composite (m : ℕ) (hm : 1 ≤ m) (hnp : ¬ (2 * m + 1).Prime) :
    ∃ d : Fin m → ZMod (2 * m + 1), (∀ i, d i ≠ 0) ∧ ¬ HasIccPairing m d := by
  let M := 2 * m + 1
  let g := M.minFac
  have hg_prime : g.Prime := Nat.minFac_prime (by omega)
  have hg_dvd : g ∣ M := Nat.minFac_dvd M
  have hg_lt : g < M := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq => by
    rw [heq] at hg_prime; exact hnp hg_prime
  have hg_ne2 : g ≠ 2 := by
    intro h2
    have h2d : 2 ∣ M := h2 ▸ hg_dvd
    omega
  have hg_ge3 : 3 ≤ g := by have := hg_prime.two_le; omega
  refine ⟨fun _ => (g : ZMod M), ?_, ?_⟩
  · intro _ h0
    have hdvd : M ∣ g := (ZMod.natCast_eq_zero_iff g M).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · rintro ⟨a, b, hmem, hinj, hdiff⟩
    let A0 := (Finset.univ : Finset (Fin m)).filter (fun i => g ∣ a i)
    let B0 := (Finset.univ : Finset (Fin m)).filter (fun i => g ∣ b i)
    have hAB : A0 = B0 := by
      ext i
      simp only [A0, B0, Finset.mem_filter, Finset.mem_univ, true_and]
      have hd_cast : ((a i : ZMod M) - (b i : ZMod M)) = (g : ZMod M) := hdiff i
      have hz : (((a i : ℤ) - (b i : ℤ) - (g : ℤ) : ℤ) : ZMod M) = 0 := by
        rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
        linear_combination hd_cast
      have hMdvd : (M : ℤ) ∣ (a i : ℤ) - (b i : ℤ) - (g : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hz
      have hgdvd : (g : ℤ) ∣ (a i : ℤ) - (b i : ℤ) := by
        have h1 : (g : ℤ) ∣ (a i : ℤ) - (b i : ℤ) - (g : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd) hMdvd
        have h2 : ((a i : ℤ) - (b i : ℤ)) = ((a i : ℤ) - (b i : ℤ) - (g : ℤ)) + g := by ring
        rw [h2]; exact dvd_add h1 (dvd_refl _)
      constructor
      · intro ha
        have hb' : (g : ℤ) ∣ (b i : ℤ) := by
          have : (b i : ℤ) = (a i : ℤ) - ((a i : ℤ) - (b i : ℤ)) := by ring
          rw [this]; exact dvd_sub (Int.natCast_dvd_natCast.mpr ha) hgdvd
        exact Int.natCast_dvd_natCast.mp hb'
      · intro hb
        have ha' : (g : ℤ) ∣ (a i : ℤ) := by
          have : (a i : ℤ) = (b i : ℤ) + ((a i : ℤ) - (b i : ℤ)) := by ring
          rw [this]; exact dvd_add (Int.natCast_dvd_natCast.mpr hb) hgdvd
        exact Int.natCast_dvd_natCast.mp ha'
    let allSet : Finset ℕ := (Finset.univ.image a) ∪ (Finset.univ.image b)
    have hdisj_ab : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      rcases Finset.mem_image.mp hxa with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hxb with ⟨j, _, heq⟩
      have := hinj (show Sum.elim a b (Sum.inl i) = Sum.elim a b (Sum.inr j) from heq.symm)
      cases this
    have hall_sub : allSet ⊆ Finset.Icc 2 M := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxa | hxb
      · rcases Finset.mem_image.mp hxa with ⟨i, _, rfl⟩; exact (hmem i).1
      · rcases Finset.mem_image.mp hxb with ⟨i, _, rfl⟩; exact (hmem i).2
    have hall_card : allSet.card = (Finset.Icc 2 M).card := by
      rw [Finset.card_union_of_disjoint hdisj_ab]
      have ha_inj : Function.Injective a := fun i j h => by
        have := hinj (show Sum.elim a b (Sum.inl i) = Sum.elim a b (Sum.inl j) from h)
        exact Sum.inl.inj this
      have hb_inj : Function.Injective b := fun i j h => by
        have := hinj (show Sum.elim a b (Sum.inr i) = Sum.elim a b (Sum.inr j) from h)
        exact Sum.inr.inj this
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_image_of_injective _ hb_inj,
        Finset.card_fin, Nat.card_Icc]
      omega
    have hall_eq : allSet = Finset.Icc 2 M := Finset.eq_of_subset_of_card_le hall_sub hall_card.ge
    let S0 := (Finset.Icc 2 M).filter (fun n => g ∣ n)
    have hS0_even : S0.card = 2 * A0.card := by
      have hS0_eq : S0 = (A0.image a) ∪ (B0.image b) := by
        ext x
        simp only [S0, Finset.mem_filter, ← hall_eq, allSet, Finset.mem_union,
          Finset.mem_image, A0, B0, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hx⟩
          · exact Or.inl ⟨i, hx, rfl⟩
          · exact Or.inr ⟨i, hx, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact ⟨Or.inl ⟨i, rfl⟩, hi⟩
          · exact ⟨Or.inr ⟨i, rfl⟩, hi⟩
      have hdisj0 : Disjoint (A0.image a) (B0.image b) :=
        hdisj_ab.mono (Finset.image_subset_image (Finset.subset_univ _))
          (Finset.image_subset_image (Finset.subset_univ _))
      have ha_inj : Function.Injective a := fun i j h => Sum.inl.inj (hinj h)
      have hb_inj : Function.Injective b := fun i j h => Sum.inr.inj (hinj h)
      rw [hS0_eq, Finset.card_union_of_disjoint hdisj0,
        Finset.card_image_of_injective _ ha_inj, Finset.card_image_of_injective _ hb_inj, hAB]
      omega
    let q := M / g
    have hS0_eq_q : S0.card = q := by
      have hbij : S0.card = (Finset.Icc 1 q).card := by
        refine Finset.card_bij (fun n _ => n / g) ?_ ?_ ?_
        · intro n hn
          simp only [S0, Finset.mem_filter, Finset.mem_Icc] at hn
          simp only [Finset.mem_Icc]
          rcases hn.2 with ⟨k, rfl⟩
          have hgq : g * q = M := Nat.mul_div_cancel' hg_dvd
          have hgk : g * k / g = k := Nat.mul_div_cancel_left k (by omega)
          rw [hgk]
          constructor
          · by_contra hk0
            have hk' : k = 0 := by omega
            have h20 : 2 ≤ 0 := by simpa [hk'] using hn.1.1
            omega
          · exact Nat.le_of_mul_le_mul_left (hgq.symm ▸ hn.1.2) (by omega)
        · intro n₁ h1 n₂ h2 heq
          simp only [S0, Finset.mem_filter] at h1 h2
          have h1' := Nat.mul_div_cancel' h1.2
          have h2' := Nat.mul_div_cancel' h2.2
          rw [← h1', ← h2', heq]
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hgq : g * q = M := Nat.mul_div_cancel' hg_dvd
          refine ⟨g * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
          simp only [S0, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, dvd_mul_right g k⟩
          · nlinarith
          · rw [← hgq]; exact Nat.mul_le_mul_left g hk.2
      rw [hbij, Nat.card_Icc]
      exact Nat.add_sub_cancel q 1
    have hq_odd : g * q = M := Nat.mul_div_cancel' hg_dvd
    rw [hS0_eq_q] at hS0_even
    rw [hS0_even] at hq_odd
    have hM_def : M = 2 * m + 1 := rfl
    have h2 : 2 * (g * A0.card) = 2 * m + 1 := by linarith
    omega

lemma coprime_const_pairing (m : ℕ) (hm : 1 ≤ m) (d : ZMod (2 * m + 1)) (hd : IsUnit d) :
    HasIccPairing m (fun _ => d) := by
  let M := 2 * m + 1
  have : NeZero M := ⟨by omega⟩
  rcases hd with ⟨u, rfl⟩
  let a : Fin m → ZMod M := fun i => ((2 * i.val + 2 : ℕ) : ZMod M) * (u : ZMod M)
  let b : Fin m → ZMod M := fun i => ((2 * i.val + 1 : ℕ) : ZMod M) * (u : ZMod M)
  apply hasIccPairing_of_zmod m (fun _ => (u : ZMod M)) a b
  · intro i
    constructor
    · intro h
      have h1 : ((2 * i.val + 2 : ℕ) : ZMod M) = 0 := by
        have h' := congrArg (· * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) h
        simp only [a, mul_assoc, Units.mul_inv, mul_one, zero_mul] at h'
        exact h'
      have hdvd := (ZMod.natCast_eq_zero_iff (2 * i.val + 2) M).mp h1
      have := Nat.le_of_dvd (by omega) hdvd
      have := i.isLt
      omega
    · intro h
      have h1 : ((2 * i.val + 1 : ℕ) : ZMod M) = 0 := by
        have h' := congrArg (· * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) h
        simp only [b, mul_assoc, Units.mul_inv, mul_one, zero_mul] at h'
        exact h'
      have hdvd := (ZMod.natCast_eq_zero_iff (2 * i.val + 1) M).mp h1
      have := Nat.le_of_dvd (by omega) hdvd
      have := i.isLt
      omega
  · intro x y hxy
    have hmul : ((Sum.elim (fun i : Fin m => 2 * i.val + 2)
        (fun i : Fin m => 2 * i.val + 1) x : ℕ) : ZMod M) =
        ((Sum.elim (fun i : Fin m => 2 * i.val + 2)
        (fun i : Fin m => 2 * i.val + 1) y : ℕ) : ZMod M) := by
      have h := congrArg (· * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) hxy
      cases x <;> cases y <;> simpa [a, b, mul_assoc] using h
    have hx_lt : Sum.elim (fun i : Fin m => 2 * i.val + 2)
        (fun i : Fin m => 2 * i.val + 1) x < M := by
      cases x with
      | inl i => have := i.isLt; simp; omega
      | inr i => have := i.isLt; simp; omega
    have hy_lt : Sum.elim (fun i : Fin m => 2 * i.val + 2)
        (fun i : Fin m => 2 * i.val + 1) y < M := by
      cases y with
      | inl i => have := i.isLt; simp; omega
      | inr i => have := i.isLt; simp; omega
    have hnat : Sum.elim (fun i : Fin m => 2 * i.val + 2)
        (fun i : Fin m => 2 * i.val + 1) x =
        Sum.elim (fun i : Fin m => 2 * i.val + 2)
        (fun i : Fin m => 2 * i.val + 1) y := by
      have h := congrArg ZMod.val hmul
      rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at h
    cases x <;> cases y <;> simp at hnat
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro i
    simp only [a, b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

end OMA.P_mo_390297_c2

theorem OMA.solution : type_of% @OMA.S_mo_390297_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨2, 5, 3, 6, 4, 7, by decide, by decide, by decide, by decide⟩
  · intro m hm
    constructor
    · exact OMA.P_mo_390297_c2.preissmann_mischler_prime m hm
    · intro hall
      by_contra hnp
      rcases OMA.P_mo_390297_c2.preissmann_mischler_composite m hm hnp with ⟨d, hd, hnot⟩
      exact hnot (hall d hd)
  · intro m hm hp d hd _
    exact OMA.P_mo_390297_c2.preissmann_mischler_prime m hm hp d hd
  · exact OMA.P_mo_390297_c2.coprime_const_pairing
  · exact OMA.P_mo_390297_c2.dyson_coeff

