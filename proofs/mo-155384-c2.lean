import OMAStatements.S_mo_155384_c2

/-!
# Proof for mo-155384-c2

Proves all seven conjuncts for the Gram determinant `det(V_N^* V_N)` of a
rectangular Vandermonde matrix with unit-circle nodes:
1. Geometric-sum entries of `V_N^* V_N`.
2. Cauchy-Binet expansion over strictly increasing row selections `Fin k ↪o Fin N`.
3. Square case `N = k` via `Matrix.det_vandermonde`.
4. Combinatorial Schur-polynomial expansion (via column/row reduction and
   multilinearity yielding the Gelfand-Tsetlin branching rule, bijected with
   semistandard Young tableaux), using the exact bound `lam_0 <= N - k`.
5. Strict positivity and zero imaginary part for `k <= N` and distinct unit-circle nodes.
6. Explicit `k = 2` Dirichlet-kernel formula.
7. Explicit equidistant `k = 3` formula for all `N : Nat` with `sin x != 0`.

Credit: @yhay81
-/

open scoped BigOperators Classical
open Matrix Equiv

namespace OMA.P_mo_155384_c2

open OMA.S_mo_155384_c2

/-! ### Part 1: Geometric-sum entries -/

private lemma conj_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have h0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
  have hmul : star z * z = 1 := by
    change starRingEnd ℂ z * z = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  exact eq_inv_of_mul_eq_one_left hmul

private lemma gram_apply_sum {k N : ℕ} (z : Fin k → ℂ) (i j : Fin k) :
    OMA.S_mo_155384_c2.gram z N i j = ∑ r : Fin N, (star (z i) * z j) ^ r.val := by
  simp only [OMA.S_mo_155384_c2.gram, mul_apply, conjTranspose_apply, vand, mul_pow, star_pow]

private lemma gram_eq_geomQuot {k N : ℕ} (z : Fin k → ℂ) (hinj : Function.Injective z)
    (hunit : ∀ j, ‖z j‖ = 1) (i j : Fin k) :
    OMA.S_mo_155384_c2.gram z N i j = geomQuot z N i j := by
  rw [gram_apply_sum, conj_eq_inv_of_norm_one (hunit i), show (z i)⁻¹ * z j = z j / z i by ring]
  simp only [geomQuot]
  by_cases hij : i = j
  · subst hij
    have hz0 : z i ≠ 0 := fun h => by have := hunit i; rw [h, norm_zero] at this; norm_num at this
    simp [div_self hz0]
  · rw [if_neg hij]
    have hne : z j / z i ≠ 1 := fun h => by
      have hz0 : z i ≠ 0 := fun h0 => by have := hunit i; rw [h0, norm_zero] at this; norm_num at this
      exact hij (hinj ((div_eq_one_iff_eq hz0).mp h).symm)
    rw [Fin.sum_univ_eq_sum_range (fun r => (z j / z i) ^ r) N]
    exact geom_sum_eq hne N

/-! ### Part 2: Cauchy-Binet formula -/

private lemma cauchy_binet {k N : ℕ} (A : Matrix (Fin k) (Fin N) ℂ) (B : Matrix (Fin N) (Fin k) ℂ) :
    (A * B).det =
      ∑ I : Fin k ↪o Fin N, (A.submatrix id I).det * (B.submatrix I id).det := by
  have hexp : (A * B).det =
      ∑ f : Fin k → Fin N, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det := by
    rw [det_apply]
    simp only [mul_apply]
    calc ∑ σ : Perm (Fin k), Perm.sign σ • ∏ i : Fin k, ∑ r : Fin N, A (σ i) r * B r i
        = ∑ σ : Perm (Fin k), ∑ g : Fin k → Fin N,
            Perm.sign σ • ∏ i : Fin k, A (σ i) (g i) * B (g i) i := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Fintype.prod_sum, Finset.smul_sum]
      _ = ∑ σ : Perm (Fin k), ∑ f : Fin k → Fin N,
            Perm.sign σ • ∏ i : Fin k, A i (f i) * B (f i) (σ⁻¹ i) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin N))) _ _ fun g => ?_
          congr 1
          refine Fintype.prod_equiv σ _ _ fun i => ?_
          simp [Equiv.arrowCongr]
      _ = ∑ f : Fin k → Fin N, (∏ i : Fin k, A i (f i)) *
            ∑ σ : Perm (Fin k), Perm.sign σ • ∏ i : Fin k, B (f i) (σ⁻¹ i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
          ring
      _ = ∑ f : Fin k → Fin N, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det := by
          refine Finset.sum_congr rfl fun f _ => ?_
          congr 1
          rw [det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [submatrix_apply, id_eq]
          congr 1
          exact Fintype.prod_equiv σ⁻¹ _ _ fun i => by simp
  rw [hexp]
  have hfilt : ∑ f : Fin k → Fin N, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin N => Function.Injective f),
        (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    have hni : ¬ Function.Injective f := fun hi => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [Function.Injective] at hni; push Not at hni
    obtain ⟨i, j, hfg, hij⟩ := hni
    have hdet0 : (B.submatrix f id).det = 0 :=
      det_zero_of_row_eq hij (by ext c; simp [hfg])
    rw [hdet0, mul_zero]
  rw [hfilt]
  -- Biject injective f : Fin k → Fin N with (I : Fin k ↪o Fin N) × Perm (Fin k)
  have hord_uniq : ∀ (I1 I2 : Fin k ↪o Fin N), Set.range I1 = Set.range I2 → I1 = I2 := by
    intro I1 I2 hrange
    have hstrong : ∀ (n : ℕ) (hn : n < k) (f g : Fin k ↪o Fin N),
        Set.range f = Set.range g → g ⟨n, hn⟩ ≤ f ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn f g hr
        have hmem : f ⟨n, hn⟩ ∈ Set.range g := hr ▸ Set.mem_range_self (⟨n, hn⟩ : Fin k)
        obtain ⟨j, hj⟩ := hmem
        have hj_ge : n ≤ j.val := by
          by_contra hlt; push Not at hlt
          have h1 : g ⟨j.val, lt_trans hlt hn⟩ ≤ f ⟨j.val, lt_trans hlt hn⟩ :=
            ih j.val hlt (lt_trans hlt hn) f g hr
          have h2 : f ⟨j.val, lt_trans hlt hn⟩ < f ⟨n, hn⟩ :=
            f.strictMono (show (⟨j.val, lt_trans hlt hn⟩ : Fin k) < ⟨n, hn⟩ from hlt)
          have hgj : g ⟨j.val, lt_trans hlt hn⟩ = g j := congrArg g (Fin.ext rfl)
          exact absurd (hj ▸ hgj ▸ h1) (not_le_of_gt h2)
        rw [← hj]; exact g.monotone (show (⟨n, hn⟩ : Fin k) ≤ j from hj_ge)
    ext i
    exact le_antisymm (hstrong i.val i.isLt I2 I1 hrange.symm) (hstrong i.val i.isLt I1 I2 hrange)
  have hbij_sum : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin N => Function.Injective f),
        (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det =
      ∑ p : (Fin k ↪o Fin N) × Perm (Fin k),
        (∏ i : Fin k, A i (p.1 (p.2 i))) * (B.submatrix (fun i => p.1 (p.2 i)) id).det := by
    symm
    refine Finset.sum_bij (fun p _ => fun i => p.1 (p.2 i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩
    · intro ⟨I1, τ1⟩ _ ⟨I2, τ2⟩ _ heq
      have hr : Set.range I1 = Set.range I2 := by
        ext x; constructor
        · rintro ⟨i, rfl⟩
          exact ⟨τ2 (τ1⁻¹ i), by
            have := congrFun heq (τ1⁻¹ i); simpa using this.symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨τ1 (τ2⁻¹ i), by
            have := congrFun heq (τ2⁻¹ i); simpa using this⟩
      have hI : I1 = I2 := hord_uniq I1 I2 hr
      subst hI
      refine Prod.ext rfl ?_
      ext i; exact congrArg Fin.val (I1.injective (congrFun heq i))
    · intro f hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let s : Finset (Fin N) := Finset.univ.image f
      have hcard : s.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let I : Fin k ↪o Fin N := s.orderEmbOfFin hcard
      have hmem : ∀ i : Fin k, ∃ j : Fin k, I j = f i := fun i => by
        have : f i ∈ Set.range I := by
          rw [Finset.range_orderEmbOfFin s hcard]
          exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        exact this
      let g : Fin k → Fin k := fun i => Classical.choose (hmem i)
      have hg : ∀ i, I (g i) = f i := fun i => Classical.choose_spec (hmem i)
      have hg_inj : Function.Injective g := fun i j h => hinj (by rw [← hg i, ← hg j, h])
      refine ⟨(I, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)), Finset.mem_univ _, ?_⟩
      funext i; exact hg i
  rw [hbij_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  calc ∑ τ : Perm (Fin k),
          (∏ i : Fin k, A i (I (τ i))) * (B.submatrix (fun i => I (τ i)) id).det
      = (∑ τ : Perm (Fin k), Perm.sign τ • ∏ i : Fin k, A i (I (τ i))) * (B.submatrix I id).det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hdet : (B.submatrix (fun i => I (τ i)) id).det =
            Perm.sign τ • (B.submatrix I id).det := by
          have : B.submatrix (fun i => I (τ i)) id = (B.submatrix I id).submatrix τ id := rfl
          rw [this, det_permute, Units.smul_def, zsmul_eq_mul]
        rw [hdet]; simp [Units.smul_def, zsmul_eq_mul, mul_comm, mul_left_comm]
    _ = (A.submatrix id I).det * (B.submatrix I id).det := by
        congr 1
        rw [← det_transpose (A.submatrix id I), det_apply]
        refine Finset.sum_congr rfl fun τ _ => rfl

private lemma gram_det_cauchy_binet {k N : ℕ} (z : Fin k → ℂ) :
    (OMA.S_mo_155384_c2.gram z N).det =
      ∑ I : Fin k ↪o Fin N, ((‖((vand z N).submatrix I id).det‖ ^ 2 : ℝ) : ℂ) := by
  rw [OMA.S_mo_155384_c2.gram, cauchy_binet]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hsub : (vand z N).conjTranspose.submatrix id I = ((vand z N).submatrix I id).conjTranspose := by
    ext i j; rfl
  rw [hsub, det_conjTranspose, mul_comm]
  change ((vand z N).submatrix I id).det * starRingEnd ℂ ((vand z N).submatrix I id).det = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Part 3: Generalized Vandermonde = Vandermonde * SSYT Schur polynomial -/

private lemma vandermonde_prod_eq {k : ℕ} (z : Fin k → ℂ) :
    (vandermonde z).det = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i) := by
  rw [det_vandermonde]

private lemma prod_Ioi_succ {m : ℕ} (z : Fin (m + 1) → ℂ) :
    (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (z j - z i)) =
      (∏ j : Fin m, (z (Fin.last m) - z j.castSucc)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (z j.castSucc - z i.castSucc)) := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (Finset.Ioi (Fin.last m) : Finset (Fin (m + 1))) = ∅ := by
    ext x; simp [Fin.le_last]
  rw [hlast, Finset.prod_empty, mul_one]
  have hsplit : ∀ i : Fin m,
      (∏ j ∈ Finset.Ioi i.castSucc, (z j - z i.castSucc)) =
        (z (Fin.last m) - z i.castSucc) *
        ∏ j ∈ Finset.Ioi i, (z j.castSucc - z i.castSucc) := fun i => by
    have hset : Finset.Ioi i.castSucc =
        insert (Fin.last m) ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
      ext x; simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine Fin.lastCases ?_ (fun y => ?_) x
      · simp [Fin.castSucc_lt_last]
      · simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
    have hnot : Fin.last m ∉ (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
      simp [Fin.castSucc_ne_last]
    rw [hset, Finset.prod_insert hnot, Finset.prod_map]; rfl
  simp_rw [hsplit]
  exact Finset.prod_mul_distrib

private lemma range_union_Ico_eq (a b : ℕ) (h : a ≤ b) :
    Finset.range a ∪ Finset.Ico a b = Finset.range b := by
  ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega

private lemma prod_sum_piFinset :
    ∀ {m : ℕ} (s : Fin m → Finset ℕ) (f : Fin m → ℕ → ℂ),
      ∏ r : Fin m, ∑ t ∈ s r, f r t =
        ∑ γ ∈ Fintype.piFinset s, ∏ r : Fin m, f r (γ r) := by
  intro m
  induction m with
  | zero =>
    intro s f
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hcard : (Fintype.piFinset s).card = 1 := by
      rw [Fintype.card_piFinset]; simp
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
    rw [hg]; simp
  | succ m ih =>
    intro s f
    rw [Fin.prod_univ_succ, ih (fun r => s r.succ) (fun r => f r.succ),
        Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij'
      (fun (p : ℕ × (Fin m → ℕ)) _ => (Fin.cons p.1 p.2 : Fin (m + 1) → ℕ))
      (fun (γ : Fin (m + 1) → ℕ) _ => (γ 0, fun r : Fin m => γ r.succ))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Fintype.mem_piFinset]; intro r
      refine Fin.cases ?_ (fun r' => ?_) r
      · simpa using hp.1
      · simpa using (Fintype.mem_piFinset.mp hp.2) r'
    · intro γ hγ
      rw [Finset.mem_product]
      exact ⟨(Fintype.mem_piFinset.mp hγ) 0,
        Fintype.mem_piFinset.mpr fun r => (Fintype.mem_piFinset.mp hγ) r.succ⟩
    · intro p _; exact Prod.ext (by simp) (by funext r; simp)
    · intro γ _; funext r; refine Fin.cases (by simp) (fun r' => by simp) r
    · intro p _; rw [Fin.prod_univ_succ]; simp

private lemma geomSum_mul_sub (a b : ℂ) (e : ℕ) :
    (∑ t ∈ Finset.range e, a ^ t * b ^ (e - 1 - t)) * (a - b) = a ^ e - b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hfact : ∑ t ∈ Finset.range e, a ^ t * b ^ (e - t) =
        b * ∑ t ∈ Finset.range e, a ^ t * b ^ (e - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < e := Finset.mem_range.mp ht
      rw [show e - t = (e - 1 - t) + 1 by omega, pow_succ]; ring
    rw [hfact, show b * (∑ t ∈ Finset.range e, a ^ t * b ^ (e - 1 - t)) * (a - b) =
        b * ((∑ t ∈ Finset.range e, a ^ t * b ^ (e - 1 - t)) * (a - b)) by ring, ih, pow_succ, pow_succ]
    ring

private lemma geomSum_diff (a b : ℂ) {e1 e2 : ℕ} (hle : e1 ≤ e2) :
    (∑ t ∈ Finset.range e2, a ^ t * b ^ (e2 - 1 - t)) -
      b ^ (e2 - e1) * (∑ t ∈ Finset.range e1, a ^ t * b ^ (e1 - 1 - t)) =
    ∑ t ∈ Finset.Ico e1 e2, a ^ t * b ^ (e2 - 1 - t) := by
  have hsplit : ∑ t ∈ Finset.range e2, a ^ t * b ^ (e2 - 1 - t) =
      (∑ t ∈ Finset.range e1, a ^ t * b ^ (e2 - 1 - t)) +
      (∑ t ∈ Finset.Ico e1 e2, a ^ t * b ^ (e2 - 1 - t)) := by
    have hdisj : Disjoint (Finset.range e1) (Finset.Ico e1 e2) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [← Finset.sum_union hdisj, range_union_Ico_eq e1 e2 hle]
  have hlow : b ^ (e2 - e1) * (∑ t ∈ Finset.range e1, a ^ t * b ^ (e1 - 1 - t)) =
      ∑ t ∈ Finset.range e1, a ^ t * b ^ (e2 - 1 - t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < e1 := Finset.mem_range.mp ht
    rw [← mul_assoc, mul_comm (b ^ (e2 - e1)) (a ^ t), mul_assoc, ← pow_add,
        show (e2 - e1) + (e1 - 1 - t) = e2 - 1 - t by omega]
  rw [hsplit, hlow]; ring

/-- Gelfand-Tsetlin interlacing patterns of length `m` below `lam : Fin (m+1) → ℕ`. -/
private def InterlacesPart {m : ℕ} (lam : Fin (m + 1) → ℕ) (mu : Fin m → ℕ) : Prop :=
  ∀ r : Fin m, lam r.succ ≤ mu r ∧ mu r ≤ lam r.castSucc

private lemma interlaces_antitone' {m : ℕ} {lam : Fin (m + 1) → ℕ} (hlam : Antitone lam)
    {mu : Fin m → ℕ} (h : InterlacesPart lam mu) : Antitone mu := by
  intro r s hrs
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · exact le_trans (h s).2 (le_trans (hlam (show r.succ ≤ s.castSucc by show r.val + 1 ≤ s.val; omega)) (h r).1)

private lemma schurPoly_branching {m : ℕ} (lam : Fin (m + 1) → ℕ) (hlam : Antitone lam)
    (z : Fin (m + 1) → ℂ) :
    schurPoly lam z =
      ∑ mu ∈ Finset.univ.filter (fun mu : Fin m → Fin (lam 0 + 1) =>
          InterlacesPart lam (fun r => (mu r).val)),
        schurPoly (fun r => (mu r).val) (fun j => z j.castSucc) *
          z (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val) := by
  -- Define branching type of (μ, T')
  let S := Finset.univ.filter (IsSSYT lam)
  let M := Finset.univ.filter (fun mu : Fin m → Fin (lam 0 + 1) =>
    InterlacesPart lam (fun r => (mu r).val))
  let F : ((mu : Fin m → Fin (lam 0 + 1)) × ((r : Fin m) × Fin (mu r).val → Fin m)) →
      ((r : Fin (m + 1)) × Fin (lam r) → Fin (m + 1)) := fun p b =>
    Fin.lastCases (Fin.last m) (fun r' =>
      if hc : b.2.val < (p.1 r').val then (p.2 ⟨r', ⟨b.2.val, hc⟩⟩).castSucc
      else Fin.last m) b.1
  let RHS_set := M.sigma fun mu => Finset.univ.filter (IsSSYT (fun r => (mu r).val))
  have hrhs_eq : ∑ mu ∈ M,
      schurPoly (fun r => (mu r).val) (fun j => z j.castSucc) *
        z (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val) =
      ∑ p ∈ RHS_set,
        (∏ b : (r : Fin m) × Fin (p.1 r).val, z (p.2 b).castSucc) *
          z (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (p.1 r).val) := by
    dsimp only [RHS_set]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun mu _ => ?_
    simp only [schurPoly, Finset.sum_mul]
  rw [hrhs_eq]
  simp only [schurPoly]
  -- Helper for initial segment cardinality of a monotone predicate on Fin L
  have hinit : ∀ {L : ℕ} (P : Fin L → Prop) (_ : ∀ c₁ c₂ : Fin L, c₁ ≤ c₂ → P c₂ → P c₁) (c : Fin L),
      P c ↔ c.val < (Finset.univ.filter P).card := by
    intro L P hmono c
    constructor
    · intro hc
      have hsub : Finset.Iic c ⊆ Finset.univ.filter P := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono x c (Finset.mem_Iic.mp hx) hc⟩
      have hcard : (Finset.Iic c).card = c.val + 1 := Fin.card_Iic c
      have := Finset.card_le_card hsub; omega
    · intro hlt
      by_contra hnc
      have hsub : Finset.univ.filter P ⊆ Finset.Iio c := by
        intro x hx
        refine Finset.mem_Iio.mpr ?_
        by_contra hge
        exact hnc (hmono c x (not_lt.mp hge) (Finset.mem_filter.mp hx).2)
      have hcard : (Finset.Iio c).card = c.val := Fin.card_Iio c
      have := Finset.card_le_card hsub; omega
  -- Helper: weight of F ⟨mu, T'⟩
  have hweight : ∀ (mu : Fin m → Fin (lam 0 + 1)) (hmu : InterlacesPart lam (fun r => (mu r).val))
      (T' : (r : Fin m) × Fin (mu r).val → Fin m),
      ∏ b : (r : Fin (m + 1)) × Fin (lam r), z (F ⟨mu, T'⟩ b) =
        (∏ b : (r : Fin m) × Fin (mu r).val, z (T' b).castSucc) *
          z (Fin.last m) ^ (∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val) := by
    intro mu hmu T'
    rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    have hlast_prod : ∏ c : Fin (lam (Fin.last m)), z (F ⟨mu, T'⟩ ⟨Fin.last m, c⟩) =
        z (Fin.last m) ^ lam (Fin.last m) := by
      simp [F]
    have hrow : ∀ r : Fin m,
        ∏ c : Fin (lam r.castSucc), z (F ⟨mu, T'⟩ ⟨r.castSucc, c⟩) =
          (∏ c : Fin (mu r).val, z (T' ⟨r, c⟩).castSucc) *
            z (Fin.last m) ^ (lam r.castSucc - (mu r).val) := fun r => by
      have hle : (mu r).val ≤ lam r.castSucc := (hmu r).2
      have hdisj : Disjoint (Finset.range (mu r).val) (Finset.Ico (mu r).val (lam r.castSucc)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      calc ∏ c : Fin (lam r.castSucc), z (F ⟨mu, T'⟩ ⟨r.castSucc, c⟩)
          = ∏ c ∈ Finset.range (lam r.castSucc),
              (if hc : c < (mu r).val then z (T' ⟨r, ⟨c, hc⟩⟩).castSucc else z (Fin.last m)) := by
            rw [← Fin.prod_univ_eq_prod_range]
            refine Finset.prod_congr rfl fun c _ => ?_
            simp only [F, Fin.lastCases_castSucc]; split_ifs <;> rfl
        _ = (∏ c ∈ Finset.range (mu r).val,
              (if hc : c < (mu r).val then z (T' ⟨r, ⟨c, hc⟩⟩).castSucc else z (Fin.last m))) *
            (∏ c ∈ Finset.Ico (mu r).val (lam r.castSucc),
              (if hc : c < (mu r).val then z (T' ⟨r, ⟨c, hc⟩⟩).castSucc else z (Fin.last m))) := by
            rw [← range_union_Ico_eq (mu r).val (lam r.castSucc) hle, Finset.prod_union hdisj]
        _ = (∏ c : Fin (mu r).val, z (T' ⟨r, c⟩).castSucc) *
              z (Fin.last m) ^ (lam r.castSucc - (mu r).val) := by
            congr 1
            · rw [← Fin.prod_univ_eq_prod_range]
              refine Finset.prod_congr rfl fun c _ => ?_
              rw [dif_pos c.isLt]
            · calc ∏ c ∈ Finset.Ico (mu r).val (lam r.castSucc),
                    (if hc : c < (mu r).val then z (T' ⟨r, ⟨c, hc⟩⟩).castSucc else z (Fin.last m))
                  = ∏ _c ∈ Finset.Ico (mu r).val (lam r.castSucc), z (Fin.last m) :=
                    Finset.prod_congr rfl fun c hc => dif_neg (not_lt.mpr (Finset.mem_Ico.mp hc).1)
                _ = z (Fin.last m) ^ (lam r.castSucc - (mu r).val) := by
                    rw [Finset.prod_const, Nat.card_Ico]
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, hlast_prod, mul_assoc, Finset.prod_pow_eq_pow_sum, ← pow_add,
        ← Fintype.prod_sigma (f := fun b : (r : Fin m) × Fin (mu r).val => z (T' b).castSucc)]
    congr 2
    rw [Fin.sum_univ_castSucc]
    have hsum_le : ∑ r : Fin m, (mu r).val ≤ ∑ r : Fin m, lam r.castSucc :=
      Finset.sum_le_sum fun r _ => (hmu r).2
    have hsum_sub : ∑ r : Fin m, (lam r.castSucc - (mu r).val) + ∑ r : Fin m, (mu r).val =
        ∑ r : Fin m, lam r.castSucc := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hmu r).2
    omega
  -- Apply Finset.sum_bij forward along F : RHS_set → S
  have hmu_card : ∀ (p : (mu : Fin m → Fin (lam 0 + 1)) × ((r : Fin m) × Fin (mu r).val → Fin m)),
      InterlacesPart lam (fun r => (p.1 r).val) →
      ∀ r : Fin m,
        (Finset.univ.filter fun c : Fin (lam r.castSucc) => F p ⟨r.castSucc, c⟩ < Fin.last m).card =
          (p.1 r).val := fun p hmu r => by
    have hset : (Finset.univ.filter fun c : Fin (lam r.castSucc) => F p ⟨r.castSucc, c⟩ < Fin.last m) =
        Finset.univ.filter fun c : Fin (lam r.castSucc) => c.val < (p.1 r).val := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Fin.lastCases_castSucc]
      split_ifs with hc
      · simp [hc, Fin.castSucc_lt_last]
      · simp [hc]
    rw [hset]
    let g : Fin (p.1 r).val → Fin (lam r.castSucc) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (hmu r).2⟩
    have heq : Finset.univ.filter (fun c : Fin (lam r.castSucc) => c.val < (p.1 r).val) =
        Finset.univ.image g := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
      exact ⟨fun h => ⟨⟨c.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [g] using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
  have hlb_ssyt : ∀ (T : (r : Fin (m + 1)) × Fin (lam r) → Fin (m + 1)),
      IsSSYT lam T → ∀ (s : Fin (m + 1)) (d : Fin (lam s)), s.val ≤ (T ⟨s, d⟩).val := fun T hTss s => by
    induction s using Fin.induction with
    | zero => intro d; exact Nat.zero_le _
    | succ s ih =>
      intro d
      have hd' : d.val < lam s.castSucc :=
        lt_of_lt_of_le d.isLt (hlam (show s.castSucc ≤ s.succ by show s.val ≤ s.val + 1; omega))
      have h1 := ih ⟨d.val, hd'⟩
      have h2 := hTss.2 s.castSucc s.succ (by show s.val < s.val + 1; omega) ⟨d.val, hd'⟩ d rfl
      change s.val ≤ (T ⟨s.castSucc, ⟨d.val, hd'⟩⟩).val at h1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  symm
  refine Finset.sum_bij (fun p _ => F p) ?_ ?_ ?_ ?_
  · -- hi: F p ∈ S
    intro p hp
    simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hmu, hT'⟩ := hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro r c1 c2 hc
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · simp only [F, Fin.lastCases_castSucc]
        by_cases h1 : c1.val < (p.1 r').val
        · rw [dif_pos h1]
          by_cases h2 : c2.val < (p.1 r').val
          · rw [dif_pos h2]; exact Fin.castSucc_le_castSucc_iff.mpr (hT'.1 r' ⟨c1.val, h1⟩ ⟨c2.val, h2⟩ hc)
          · rw [dif_neg h2]; exact Fin.le_last _
        · rw [dif_neg h1]
          have h2 : ¬ c2.val < (p.1 r').val := fun h2 => h1 (lt_of_le_of_lt hc h2)
          rw [dif_neg h2]
      · simp [F]
    · intro r1 r2 hr c1 c2 hc
      rcases Fin.eq_castSucc_or_eq_last r1 with ⟨r1', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last r2 with ⟨r2', rfl⟩ | rfl
        · have hlt' : r1' < r2' := Fin.castSucc_lt_castSucc_iff.mp hr
          have hc1 : c1.val < (p.1 r1').val := by
            have hle1 : lam r2'.castSucc ≤ lam r1'.succ :=
              hlam (show r1'.succ ≤ r2'.castSucc by show r1'.val + 1 ≤ r2'.val; omega)
            have hle2 : lam r1'.succ ≤ (p.1 r1').val := (hmu r1').1
            omega
          simp only [F, Fin.lastCases_castSucc, dif_pos hc1]
          by_cases hc2 : c2.val < (p.1 r2').val
          · rw [dif_pos hc2]; exact Fin.castSucc_lt_castSucc_iff.mpr (hT'.2 r1' r2' hlt' ⟨c1.val, hc1⟩ ⟨c2.val, hc2⟩ hc)
          · rw [dif_neg hc2]; exact Fin.castSucc_lt_last _
        · have hc1 : c1.val < (p.1 r1').val := by
            have hle1 : lam (Fin.last m) ≤ lam r1'.succ := hlam (Fin.le_last _)
            have hle2 : lam r1'.succ ≤ (p.1 r1').val := (hmu r1').1
            omega
          simp only [F, Fin.lastCases_castSucc, Fin.lastCases_last, dif_pos hc1]
          exact Fin.castSucc_lt_last _
      · exact absurd hr (not_lt_of_ge (Fin.le_last _))
  · -- i_inj: F injective on RHS_set
    intro p1 hp1 p2 hp2 hEq
    simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    cases p1 with | mk mu1 T1 =>
    cases p2 with | mk mu2 T2 =>
    have hmu_eq : mu1 = mu2 := by
      funext r; apply Fin.ext
      rw [← hmu_card ⟨mu1, T1⟩ hp1.1 r, ← hmu_card ⟨mu2, T2⟩ hp2.1 r, hEq]
    subst hmu_eq
    congr 1
    funext ⟨r, c⟩
    have hcv : c.val < lam r.castSucc := lt_of_lt_of_le c.isLt (hp1.1 r).2
    have h := congrFun hEq ⟨r.castSucc, ⟨c.val, hcv⟩⟩
    simp only [F, Fin.lastCases_castSucc, dif_pos c.isLt] at h
    exact Fin.castSucc_injective m h
  · -- i_surj: F surjective onto S
    intro T hT
    have hTss : IsSSYT lam T := (Finset.mem_filter.mp hT).2
    let mu : Fin m → Fin (lam 0 + 1) := fun r =>
      ⟨(Finset.univ.filter fun c : Fin (lam r.castSucc) => T ⟨r.castSucc, c⟩ < Fin.last m).card,
        Nat.lt_succ_of_le (le_trans (le_trans (Finset.card_filter_le _ _) (by simp)) (hlam (Fin.zero_le r.castSucc)))⟩
    have hiff : ∀ (r : Fin m) (c : Fin (lam r.castSucc)),
        T ⟨r.castSucc, c⟩ < Fin.last m ↔ c.val < (mu r).val := fun r c => by
      dsimp only [mu]
      convert hinit (fun x => T ⟨r.castSucc, x⟩ < Fin.last m)
        (fun c1 c2 hc h2 => lt_of_le_of_lt (hTss.1 r.castSucc c1 c2 hc) h2) c
    have hle_row : ∀ r : Fin m, (mu r).val ≤ lam r.castSucc := fun r => by
      dsimp only [mu]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    let T' : (r : Fin m) × Fin (mu r).val → Fin m := fun b =>
      have hcb : b.2.val < lam b.1.castSucc := lt_of_lt_of_le b.2.isLt (hle_row b.1)
      ⟨(T ⟨b.1.castSucc, ⟨b.2.val, hcb⟩⟩).val, (hiff b.1 ⟨b.2.val, hcb⟩).mpr b.2.isLt⟩
    refine ⟨⟨mu, T'⟩, ?_, ?_⟩
    · simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun r => ⟨?_, hle_row r⟩, ?_, ?_⟩
      · have hsub : (Finset.univ.filter fun _c : Fin (lam r.succ) => True).card ≤
            (Finset.univ.filter fun c : Fin (lam r.castSucc) => T ⟨r.castSucc, c⟩ < Fin.last m).card := by
          refine Finset.card_le_card_of_injOn
            (fun c => ⟨c.val, lt_of_lt_of_le c.isLt (hlam (show r.castSucc ≤ r.succ by show r.val ≤ r.val + 1; omega))⟩)
            (fun c _ => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              exact lt_of_lt_of_le
                (hTss.2 r.castSucc r.succ (by show r.val < r.val + 1; omega)
                  ⟨c.val, lt_of_lt_of_le c.isLt (hlam (show r.castSucc ≤ r.succ by show r.val ≤ r.val + 1; omega))⟩ c rfl)
                (Fin.le_last _))
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        simpa [mu] using hsub
      · intro r c1 c2 hc
        exact hTss.1 r.castSucc ⟨c1.val, lt_of_lt_of_le c1.isLt (hle_row r)⟩
          ⟨c2.val, lt_of_lt_of_le c2.isLt (hle_row r)⟩ hc
      · intro r1 r2 hr c1 c2 hc
        exact hTss.2 r1.castSucc r2.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hr)
          ⟨c1.val, lt_of_lt_of_le c1.isLt (hle_row r1)⟩
          ⟨c2.val, lt_of_lt_of_le c2.isLt (hle_row r2)⟩ hc
    · funext ⟨r, c⟩
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · simp only [F, Fin.lastCases_castSucc]
        by_cases hc : c.val < (mu r').val
        · rw [dif_pos hc]; exact Fin.ext rfl
        · rw [dif_neg hc]
          exact (le_antisymm (Fin.le_last _) (not_lt.mp fun hlt => hc ((hiff r' c).mp hlt))).symm
      · simp only [F, Fin.lastCases_last]
        exact (Fin.ext (le_antisymm (Nat.le_of_lt_succ (T ⟨Fin.last m, c⟩).isLt)
          (hlb_ssyt T hTss (Fin.last m) c))).symm
  · -- h: weights match
    intro p hp
    simp only [RHS_set, M, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (hweight p.1 hp.1 p.2).symm

private lemma bialternant_eq_vandermonde_mul_schur :
    ∀ (k : ℕ) (lam : Fin k → ℕ), Antitone lam → ∀ (z : Fin k → ℂ),
      (Matrix.of fun r j : Fin k => z j ^ (lam r.rev + r.val)).det =
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i)) * schurPoly lam z := by
  intro k
  induction k with
  | zero =>
    intro lam _ z
    simp only [det_fin_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul, schurPoly]
    rw [Finset.filter_true_of_mem (by simp [IsSSYT])]; simp
  | succ m ih =>
    intro lam hlam z
    let β : Fin (m + 1) → ℕ := fun r => lam r.rev + r.val
    have hβ_mono : StrictMono β := fun r s hrs => by
      have h1 : lam r.rev ≤ lam s.rev := hlam (Fin.rev_le_rev.mpr hrs.le)
      show lam r.rev + r.val < lam s.rev + s.val
      omega
    let L : ℂ := z (Fin.last m)
    -- Step A: subtract column (last m) from all other columns
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun r j => z j ^ β r
    let Cmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i j => if i = j then 1 else if i = Fin.last m then -1 else 0
    have hCmat_det : Cmat.det = 1 := by
      rw [det_of_isLowerTriangular Cmat (fun i j hij => by
        have hlt : i < j := hij
        simp only [Cmat, Matrix.of_apply, if_neg (ne_of_lt hlt)]
        rw [if_neg (fun h => by subst h; exact absurd hlt (not_lt_of_ge (Fin.le_last j)))])]
      simp [Cmat]
    let M1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun r j => if j = Fin.last m then L ^ β r else z j ^ β r - L ^ β r
    have hM1_eq : M * Cmat = M1 := by
      ext r j
      simp only [mul_apply, M, Cmat, M1, Matrix.of_apply]
      by_cases hj : j = Fin.last m
      · subst hj
        calc ∑ i : Fin (m + 1), z i ^ β r * (if i = Fin.last m then 1 else if i = Fin.last m then -1 else 0)
            = ∑ i : Fin (m + 1), (if i = Fin.last m then z i ^ β r else 0) :=
              Finset.sum_congr rfl fun i _ => by by_cases hi : i = Fin.last m <;> simp [hi]
          _ = L ^ β r := by simp [L]
          _ = if Fin.last m = Fin.last m then L ^ β r else z (Fin.last m) ^ β r - L ^ β r := by rw [if_pos rfl]
      · calc ∑ i : Fin (m + 1), z i ^ β r * (if i = j then 1 else if i = Fin.last m then -1 else 0)
            = ∑ i : Fin (m + 1), ((if i = j then z i ^ β r else 0) + (if i = Fin.last m then -(z i ^ β r) else 0)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hij : i = j
              · subst hij; simp [hj]
              · by_cases hil : i = Fin.last m
                · subst hil; simp [hij]
                · simp [hij, hil]
          _ = z j ^ β r - L ^ β r := by rw [Finset.sum_add_distrib]; simp [L]; ring
          _ = if j = Fin.last m then L ^ β r else z j ^ β r - L ^ β r := by rw [if_neg hj]
    -- Step B: factor (z j - L) from each column j < last m
    let M2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun r j =>
        if j = Fin.last m then L ^ β r
        else ∑ t ∈ Finset.range (β r), z j ^ t * L ^ (β r - 1 - t)
    let Dcol : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      diagonal fun j => if j = Fin.last m then 1 else z j - L
    have hM2_eq : M2 * Dcol = M1 := by
      ext r j
      simp only [mul_diagonal, M2, Dcol, M1, Matrix.of_apply]
      by_cases hj : j = Fin.last m
      · simp [hj]
      · simp only [if_neg hj]
        exact geomSum_mul_sub (z j) L (β r)
    -- Step C: lower bidiagonal row op E kills col (last m) in rows ≥ 1
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun r i =>
        if r = i then 1
        else if r.val = i.val + 1 then -(L ^ (β r - β i))
        else 0
    have hE_det : E.det = 1 := by
      rw [det_of_isLowerTriangular E (fun r i hri => by
        have hlt : r < i := hri
        simp only [E, Matrix.of_apply, if_neg (ne_of_lt hlt),
          if_neg (show r.val ≠ i.val + 1 by have : r.val < i.val := hlt; omega)])]
      simp [E]
    let M3 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := E * M2
    have hM3_last : ∀ r : Fin (m + 1), M3 r (Fin.last m) = if r = 0 then L ^ β 0 else 0 := by
      intro r
      simp only [M3, mul_apply, E, M2, Matrix.of_apply]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp
      · have hsum : (∑ i : Fin (m + 1), (if r'.succ = i then (1 : ℂ) else if r'.succ.val = i.val + 1 then -(L ^ (β r'.succ - β i)) else 0) * L ^ β i) =
            L ^ β r'.succ - L ^ (β r'.succ - β r'.castSucc) * L ^ β r'.castSucc := by
          calc _ = ∑ i : Fin (m + 1), ((if i = r'.succ then L ^ β i else 0) +
                  (if i = r'.castSucc then -(L ^ (β r'.succ - β i) * L ^ β i) else 0)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases h1 : i = r'.succ
                · subst h1; simp [show r'.succ ≠ r'.castSucc by intro h; have := congrArg Fin.val h; simp at this]
                · by_cases h2 : i = r'.castSucc
                  · subst h2; simp [h1, Ne.symm h1]
                  · have hne : r'.succ.val ≠ i.val + 1 := fun h => h2 (Fin.ext (by change i.val = r'.val; change r'.val + 1 = i.val + 1 at h; omega))
                    rw [if_neg (Ne.symm h1), if_neg hne, if_neg h1, if_neg h2]; ring
            _ = L ^ β r'.succ - L ^ (β r'.succ - β r'.castSucc) * L ^ β r'.castSucc := by
                rw [Finset.sum_add_distrib]; simp; ring
        rw [if_neg (Fin.succ_ne_zero r')]
        calc _ = ∑ i : Fin (m + 1), (if r'.succ = i then (1 : ℂ) else if r'.succ.val = i.val + 1 then -(L ^ (β r'.succ - β i)) else 0) * L ^ β i :=
              Finset.sum_congr rfl fun i _ => by simp only [if_true]
          _ = L ^ β r'.succ - L ^ (β r'.succ - β r'.castSucc) * L ^ β r'.castSucc := hsum
          _ = 0 := by rw [← pow_add, Nat.sub_add_cancel (hβ_mono r'.castSucc_lt_succ).le, sub_self]
    have hM3_sub : ∀ (r j : Fin m),
        M3 r.succ j.castSucc =
          ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t) := by
      intro r j
      simp only [M3, mul_apply, E, M2, Matrix.of_apply, if_neg (Fin.castSucc_ne_last j)]
      calc ∑ i : Fin (m + 1), _
          = ∑ i : Fin (m + 1), ((if i = r.succ then ∑ t ∈ Finset.range (β i), z j.castSucc ^ t * L ^ (β i - 1 - t) else 0) +
              (if i = r.castSucc then -(L ^ (β r.succ - β i) * ∑ t ∈ Finset.range (β i), z j.castSucc ^ t * L ^ (β i - 1 - t)) else 0)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : i = r.succ
            · subst h1; simp [show r.succ ≠ r.castSucc by intro h; have := congrArg Fin.val h; simp at this]
            · by_cases h2 : i = r.castSucc
              · subst h2; simp [h1, Ne.symm h1]
              · have hne : r.succ.val ≠ i.val + 1 := fun h => h2 (Fin.ext (by change i.val = r.val; change r.val + 1 = i.val + 1 at h; omega))
                rw [if_neg (Ne.symm h1), if_neg hne, if_neg h1, if_neg h2]; ring
        _ = (∑ t ∈ Finset.range (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)) -
              L ^ (β r.succ - β r.castSucc) * ∑ t ∈ Finset.range (β r.castSucc), z j.castSucc ^ t * L ^ (β r.castSucc - 1 - t) := by
            rw [Finset.sum_add_distrib]; simp; ring
        _ = _ := geomSum_diff (z j.castSucc) L (hβ_mono r.castSucc_lt_succ).le
    -- Step D: expand M3.det along column (last m)
    have hM3_det : M3.det =
        (-1 : ℂ) ^ m * L ^ β 0 *
          (Matrix.of fun r j : Fin m =>
            ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det := by
      rw [det_succ_column M3 (Fin.last m), Fin.sum_univ_succ]
      simp only [hM3_last, if_neg (Fin.succ_ne_zero _), zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, Fin.val_zero, Fin.val_last, zero_add,
        Fin.succAbove_zero]
      congr 1
      have hsub : M3.submatrix Fin.succ (Fin.last m).succAbove =
          Matrix.of fun r j : Fin m =>
            ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t) := by
        ext r j
        simp only [submatrix_apply, Fin.succAbove_last, Matrix.of_apply]
        exact hM3_sub r j
      rw [hsub]
    have hDcol_det : Dcol.det = (-1 : ℂ) ^ m * ∏ j : Fin m, (L - z j.castSucc) := by
      simp only [Dcol, det_diagonal, Fin.prod_univ_castSucc, if_neg (Fin.castSucc_ne_last _),
        if_true, mul_one]
      have : ∀ j : Fin m, z j.castSucc - L = (-1 : ℂ) * (L - z j.castSucc) := fun j => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hM_det : M.det =
        L ^ β 0 * (∏ j : Fin m, (L - z j.castSucc)) *
          (Matrix.of fun r j : Fin m =>
            ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det := by
      have h1 : M.det = M2.det * Dcol.det := by
        calc M.det = M.det * Cmat.det := by rw [hCmat_det, mul_one]
          _ = (M * Cmat).det := (det_mul M Cmat).symm
          _ = M1.det := by rw [hM1_eq]
          _ = (M2 * Dcol).det := by rw [hM2_eq]
          _ = M2.det * Dcol.det := det_mul M2 Dcol
      have h2 : M2.det = M3.det := by
        calc M2.det = E.det * M2.det := by rw [hE_det, one_mul]
          _ = M3.det := (det_mul E M2).symm
      rw [h1, h2, hM3_det, hDcol_det]
      have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
      set D := (Matrix.of fun r j : Fin m =>
        ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det
      calc (-1 : ℂ) ^ m * L ^ β 0 * D * ((-1 : ℂ) ^ m * ∏ j : Fin m, (L - z j.castSucc))
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (L ^ β 0 * (∏ j : Fin m, (L - z j.castSucc)) * D) := by ring
        _ = _ := by rw [hsign, one_mul]
    -- Step E: expand m × m determinant by multilinearity in rows
    have hmulti :
        (Matrix.of fun r j : Fin m =>
          ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ), z j.castSucc ^ t * L ^ (β r.succ - 1 - t)).det =
        ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
          (∏ r : Fin m, L ^ (β r.succ - 1 - γ r)) *
            (Matrix.of fun r j : Fin m => z j.castSucc ^ γ r).det := by
      rw [det_apply]
      calc ∑ σ : Perm (Fin m), Perm.sign σ •
              ∏ r : Fin m, ∑ t ∈ Finset.Ico (β (σ r).castSucc) (β (σ r).succ),
                z r.castSucc ^ t * L ^ (β (σ r).succ - 1 - t)
          = ∑ σ : Perm (Fin m), Perm.sign σ •
              ∏ r : Fin m, ∑ t ∈ Finset.Ico (β r.castSucc) (β r.succ),
                z (σ⁻¹ r).castSucc ^ t * L ^ (β r.succ - 1 - t) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            congr 1
            exact (Fintype.prod_equiv σ⁻¹ _ _ fun r => by simp).symm
        _ = ∑ σ : Perm (Fin m), ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
              Perm.sign σ • ∏ r : Fin m, z (σ⁻¹ r).castSucc ^ γ r * L ^ (β r.succ - 1 - γ r) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [prod_sum_piFinset, Finset.smul_sum]
        _ = ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
              (∏ r : Fin m, L ^ (β r.succ - 1 - γ r)) *
                ∑ σ : Perm (Fin m), Perm.sign σ • ∏ r : Fin m, z (σ⁻¹ r).castSucc ^ γ r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
        _ = _ := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            congr 1
            rw [← det_transpose (Matrix.of fun r j : Fin m => z j.castSucc ^ γ r), det_apply]
            refine Fintype.sum_equiv (Equiv.inv (Perm (Fin m))) _ _ fun σ => ?_
            simp only [Equiv.inv_apply, Perm.sign_inv, transpose_apply, Matrix.of_apply]
    -- Step F: biject γ ∈ piFinset Ico(β r.castSucc, β r.succ) with μ ∈ interlacing lam
    let Mset := Finset.univ.filter (fun mu : Fin m → Fin (lam 0 + 1) =>
      InterlacesPart lam (fun r => (mu r).val))
    have hbij :
        ∑ γ ∈ Fintype.piFinset (fun r : Fin m => Finset.Ico (β r.castSucc) (β r.succ)),
          (∏ r : Fin m, L ^ (β r.succ - 1 - γ r)) *
            (Matrix.of fun r j : Fin m => z j.castSucc ^ γ r).det =
        ∑ mu ∈ Mset,
          (∏ r : Fin m, L ^ (β r.succ - 1 - ((mu r.rev).val + r.val))) *
            (Matrix.of fun r j : Fin m => z j.castSucc ^ ((mu r.rev).val + r.val)).det := by
      have hβ_cast : ∀ r : Fin m, β r.castSucc = lam r.rev.succ + r.val := fun r => by
        change lam r.castSucc.rev + r.castSucc.val = lam r.rev.succ + r.val
        rw [Fin.rev_castSucc, Fin.val_castSucc]
      have hβ_succ : ∀ r : Fin m, β r.succ = lam r.rev.castSucc + r.val + 1 := fun r => by
        change lam r.succ.rev + r.succ.val = lam r.rev.castSucc + r.val + 1
        have hrv : r.succ.rev = r.rev.castSucc := by
          apply Fin.ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
        rw [hrv, Fin.val_succ]; omega
      refine Finset.sum_bij'
        (fun γ hγ r =>
          ⟨γ r.rev - r.rev.val, by
            have hhi := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r.rev)).2
            have hβh := hβ_succ r.rev
            simp only [Fin.rev_rev] at hβh
            have h0 := hlam (Fin.zero_le r.castSucc); omega⟩)
        (fun mu _ r => (mu r.rev).val + r.val)
        ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
        dsimp only
        have hlo := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r.rev)).1
        have hhi := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r.rev)).2
        have hβl := hβ_cast r.rev; have hβh := hβ_succ r.rev
        simp only [Fin.rev_rev] at hβl hβh; omega
      · intro mu hmu
        have hmu_int : InterlacesPart lam (fun r => (mu r).val) := (Finset.mem_filter.mp hmu).2
        rw [Fintype.mem_piFinset]; intro r; rw [Finset.mem_Ico]
        have hlo : lam r.rev.succ ≤ (mu r.rev).val := (hmu_int r.rev).1
        have hhi : (mu r.rev).val ≤ lam r.rev.castSucc := (hmu_int r.rev).2
        have hβl := hβ_cast r; have hβh := hβ_succ r; omega
      · intro γ hγ; funext r
        dsimp only
        have hlo := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r)).1
        have hβl := hβ_cast r; simp only [Fin.rev_rev]; omega
      · intro mu _; funext r; exact Fin.ext (by dsimp only; simp only [Fin.rev_rev]; omega)
      · intro γ hγ
        have hrew : ∀ r : Fin m, γ r - r.val + r.val = γ r := fun r => by
          have hlo := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hγ) r)).1
          have hβl := hβ_cast r; omega
        dsimp only; simp only [Fin.rev_rev, hrew]
    -- Combine Steps D, E, F, IH, and branching!
    rw [hM_det, hmulti, hbij, schurPoly_branching lam hlam z, prod_Ioi_succ z]
    calc L ^ β 0 * (∏ j : Fin m, (L - z j.castSucc)) *
            ∑ mu ∈ Mset, (∏ r : Fin m, L ^ (β r.succ - 1 - ((mu r.rev).val + r.val))) *
              (Matrix.of fun r j : Fin m => z j.castSucc ^ ((mu r.rev).val + r.val)).det
        = ∑ mu ∈ Mset,
            (∏ j : Fin m, (L - z j.castSucc)) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (z j.castSucc - z i.castSucc)) *
            (schurPoly (fun r => (mu r).val) (fun j => z j.castSucc) *
              L ^ (β 0 + ∑ r : Fin m, (β r.succ - 1 - ((mu r.rev).val + r.val)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun mu hmu => ?_
          have hmu_int : InterlacesPart lam (fun r => (mu r).val) := (Finset.mem_filter.mp hmu).2
          rw [ih (fun r => (mu r).val) (interlaces_antitone' hlam hmu_int) (fun j => z j.castSucc),
              Finset.prod_pow_eq_pow_sum, pow_add]
          ring
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun mu hmu => ?_
          have hmu_int : InterlacesPart lam (fun r => (mu r).val) := (Finset.mem_filter.mp hmu).2
          congr 2
          -- Verify exponent equality: β 0 + ∑ (β r.succ - 1 - (μ r.rev + r)) = ∑ lam - ∑ μ
          have hterm : ∀ r : Fin m,
              β r.succ - 1 - ((mu r.rev).val + r.val) = lam r.rev.castSucc - (mu r.rev).val := fun r => by
            have ⟨_, hhi⟩ := hmu_int r.rev
            have hβh : β r.succ = lam r.rev.castSucc + r.val + 1 := by
              simp only [β, Fin.rev_succ, Fin.val_succ]; omega
            omega
          simp_rw [hterm]
          have hrev : ∑ r : Fin m, (lam r.rev.castSucc - (mu r.rev).val) =
              ∑ r : Fin m, (lam r.castSucc - (mu r).val) :=
            Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
          rw [hrev, show β 0 = lam (Fin.last m) by simp [β]]
          have hsum_sub : ∑ r : Fin m, (lam r.castSucc - (mu r).val) + ∑ r : Fin m, (mu r).val =
              ∑ r : Fin m, lam r.castSucc := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hmu_int r).2
          change z (Fin.last m) ^ (lam (Fin.last m) + ∑ r : Fin m, (lam r.castSucc - (mu r).val)) = _
          congr 1
          calc lam (Fin.last m) + ∑ r : Fin m, (lam r.castSucc - (mu r).val)
              = (∑ r : Fin m, (lam r.castSucc - (mu r).val) + ∑ r : Fin m, (mu r).val +
                  lam (Fin.last m)) - ∑ r : Fin m, (mu r).val := by
                rw [add_right_comm, Nat.add_sub_cancel, add_comm]
            _ = (∑ r : Fin m, lam r.castSucc + lam (Fin.last m)) - ∑ r : Fin m, (mu r).val := by
                rw [hsum_sub]
            _ = ∑ r : Fin (m + 1), lam r - ∑ r : Fin m, (mu r).val := by
                rw [← Fin.sum_univ_castSucc]

/-! ### Part 4: Square, Schur, and Positivity conjuncts -/

private lemma orderEmb_bounds {k N : ℕ} (I : Fin k ↪o Fin N) (j : Fin k) :
    j.val ≤ (I j).val ∧ (I j).val + (k - 1 - j.val) ≤ N - 1 := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    constructor
    · induction j using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have h : (I j.castSucc).val < (I j.succ).val := I.strictMono j.castSucc_lt_succ
        change j.val ≤ (I j.castSucc).val at ih
        change j.val + 1 ≤ _; omega
    · induction j using Fin.reverseInduction with
      | last =>
        have h := (I (Fin.last k)).isLt
        change (I (Fin.last k)).val + (k - k) ≤ N - 1; omega
      | cast j ih =>
        have h : (I j.castSucc).val < (I j.succ).val := I.strictMono j.castSucc_lt_succ
        have ih' : (I j.succ).val + (k - (j.val + 1)) ≤ N - 1 := ih
        have hj : j.val < k := j.isLt
        change (I j.castSucc).val + (k - j.val) ≤ N - 1; omega

private lemma gram_square {k : ℕ} (z : Fin k → ℂ) :
    (OMA.S_mo_155384_c2.gram z k).det = ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram_det_cauchy_binet]
  let Irefl : Fin k ↪o Fin k := OrderEmbedding.ofStrictMono id strictMono_id
  have huniq : ∀ I : Fin k ↪o Fin k, I = Irefl := fun I => by
    ext i
    have ⟨h1, h2⟩ := orderEmb_bounds I i
    change (I i).val = i.val; have := i.isLt; omega
  rw [Fintype.sum_eq_single Irefl (fun I hI => absurd (huniq I) hI)]
  have hdet : ((vand z k).submatrix Irefl id).det =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i) := by
    have : (vand z k).submatrix Irefl id = (vandermonde z).transpose := by ext i j; rfl
    rw [this, det_transpose, vandermonde_prod_eq]
  rw [hdet]
  simp_rw [norm_prod, Finset.prod_pow, norm_sub_rev]

private lemma gram_schur {k N : ℕ} (hkN : k ≤ N) (z : Fin k → ℂ) :
    (OMA.S_mo_155384_c2.gram z N).det =
      ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2 : ℝ) : ℂ) *
        ∑ lam ∈ Finset.univ.filter (fun lam : Fin k → Fin (N - k + 1) => Antitone lam),
          ((‖schurPoly (fun r => (lam r).val) z‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram_det_cauchy_binet, Finset.mul_sum]
  symm
  refine Finset.sum_bij'
    (fun lam hlam =>
      have hanti : Antitone lam := (Finset.mem_filter.mp hlam).2
      OrderEmbedding.ofStrictMono
        (fun r : Fin k => ⟨(lam r.rev).val + r.val, by
          have := (lam r.rev).isLt; have := r.isLt; omega⟩)
        (fun r s hrs => by
          have h1 : (lam r.rev).val ≤ (lam s.rev).val := hanti (Fin.rev_le_rev.mpr (le_of_lt hrs))
          show (lam r.rev).val + r.val < (lam s.rev).val + s.val; omega))
    (fun I _ r =>
      ⟨(I r.rev).val - r.rev.val, by
        have h2 := (orderEmb_bounds I r.rev).2
        have := r.rev.isLt; omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro I _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r s hrs => ?_⟩
    have hstep : ∀ (d : ℕ) (a b : Fin k), b.val = a.val + d → (I a).val - a.val ≤ (I b).val - b.val := by
      intro d; induction d with
      | zero =>
        intro a b h; have : a = b := Fin.ext (by omega); subst this; exact le_rfl
      | succ d ih =>
        intro a b h
        let b' : Fin k := ⟨a.val + d, by have := b.isLt; omega⟩
        have h1 : (I a).val - a.val ≤ (I b').val - b'.val := ih a b' rfl
        have hb'v : b'.val = a.val + d := rfl
        have h2 : (I b').val < (I b).val := I.strictMono (show b' < b by change a.val + d < b.val; omega)
        have h3 : b'.val ≤ (I b').val := (orderEmb_bounds I b').1
        omega
    have hrev : s.rev.val ≤ r.rev.val := Fin.rev_le_rev.mpr hrs
    exact hstep (r.rev.val - s.rev.val) s.rev r.rev (by omega)
  · intro lam _; funext r; apply Fin.ext
    change ((lam r.rev.rev).val + r.rev.val) - r.rev.val = (lam r).val
    simp only [Fin.rev_rev, Nat.add_sub_cancel]
  · intro I _; ext r
    have h1 := (orderEmb_bounds I r).1
    change (I r.rev.rev).val - r.rev.rev.val + r.val = (I r).val
    simp only [Fin.rev_rev]; omega
  · intro lam hlam
    have hanti : Antitone (fun r => (lam r).val) := fun r s hrs => (Finset.mem_filter.mp hlam).2 hrs
    let Iemb : Fin k ↪o Fin N := OrderEmbedding.ofStrictMono
      (fun r : Fin k => (⟨(lam r.rev).val + r.val, by
        have := (lam r.rev).isLt; have := r.isLt; omega⟩ : Fin N))
      (fun r s hrs => by
        have h1 : (lam r.rev).val ≤ (lam s.rev).val := hanti (Fin.rev_le_rev.mpr (le_of_lt hrs))
        show (lam r.rev).val + r.val < (lam s.rev).val + s.val; omega)
    have hdet : ((vand z N).submatrix Iemb id).det =
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i)) * schurPoly (fun r => (lam r).val) z := by
      have : (vand z N).submatrix Iemb id =
          Matrix.of fun r j : Fin k => z j ^ ((lam r.rev).val + r.val) := by ext r j; rfl
      rw [this]
      exact bialternant_eq_vandermonde_mul_schur k (fun r => (lam r).val) hanti z
    rw [hdet, norm_mul, mul_pow]
    have hvand_norm : ‖∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (z j - z i)‖ ^ 2 =
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2 := by
      simp_rw [norm_prod, Finset.prod_pow, norm_sub_rev]
    rw [hvand_norm]
    push_cast; rfl

private lemma gram_pos {k N : ℕ} (hkN : k ≤ N) (z : Fin k → ℂ)
    (hinj : Function.Injective z) :
    0 < (OMA.S_mo_155384_c2.gram z N).det.re ∧ (OMA.S_mo_155384_c2.gram z N).det.im = 0 := by
  rw [gram_det_cauchy_binet]
  have hreal : ∑ I : Fin k ↪o Fin N, ((‖((vand z N).submatrix I id).det‖ ^ 2 : ℝ) : ℂ) =
      ((∑ I : Fin k ↪o Fin N, ‖((vand z N).submatrix I id).det‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  let I0 : Fin k ↪o Fin N := Fin.castLEOrderEmb hkN
  have h0_pos : 0 < ‖((vand z N).submatrix I0 id).det‖ ^ 2 := by
    have hdet : ((vand z N).submatrix I0 id).det = (vandermonde z).det := by
      have : (vand z N).submatrix I0 id = (vandermonde z).transpose := by ext i j; rfl
      rw [this, det_transpose]
    rw [hdet]
    exact sq_pos_of_pos (norm_pos_iff.mpr (det_vandermonde_ne_zero_iff.mpr hinj))
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum (f := fun I : Fin k ↪o Fin N => ‖((vand z N).submatrix I id).det‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I0))

/-! ### Part 5: Dirichlet kernel and explicit k = 2, equidistant k = 3 formulas -/

private lemma dirichlet_kernel (θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0) (N : ℕ) :
    ∑ r ∈ Finset.range N, Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp (((((N : ℝ) - 1) * θ / 2 : ℝ) : ℂ) * Complex.I) *
        ((Real.sin ((N : ℝ) * θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) := by
  have hdenom : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    have heq : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  apply mul_right_cancel₀ hdenom
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hsin_id : ∀ t : ℝ,
        ((Real.sin t : ℝ) : ℂ) * (2 * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := fun t => by
      rw [show ((-(t : ℝ) : ℝ) : ℂ) * Complex.I = (-(t : ℝ) : ℝ) * Complex.I from rfl,
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hd_eq : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsimp : ∀ n : ℕ,
        Complex.exp (((((n : ℝ) - 1) * θ / 2 : ℝ) : ℂ) * Complex.I) *
          ((Real.sin ((n : ℝ) * θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) *
          (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((((n : ℝ) * θ - θ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) := fun n => by
      rw [hd_eq]
      have hsc : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
      have hdiv : ((Real.sin ((n : ℝ) * θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ) =
          ((Real.sin ((n : ℝ) * θ / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, div_mul_cancel₀ _ hsc]
      calc _ = Complex.exp (((((n : ℝ) - 1) * θ / 2 : ℝ) : ℂ) * Complex.I) *
              ((((Real.sin ((n : ℝ) * θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ)) * (2 * Complex.I)) := by ring
        _ = Complex.exp (((((n : ℝ) - 1) * θ / 2 : ℝ) : ℂ) * Complex.I) *
              (((Real.sin ((n : ℝ) * θ / 2) : ℝ) : ℂ) * (2 * Complex.I)) := by rw [hdiv]
        _ = Complex.exp (((((n : ℝ) - 1) * θ / 2 : ℝ) : ℂ) * Complex.I) *
              (Complex.exp ((((n : ℝ) * θ / 2 : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((-((n : ℝ) * θ / 2) : ℝ) : ℂ) * Complex.I)) := by rw [hsin_id]
        _ = _ := by
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
            congr 2 <;> (push_cast; ring)
    rw [hsimp N, hsimp (N + 1), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (N : ℂ) * (θ : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I =
        ((((N + 1 : ℕ) : ℝ) * θ - θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : (N : ℂ) * (θ : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I =
        (((N : ℝ) * θ - θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]; ring

private lemma gram_entry_exp {k : ℕ} (z : Fin k → ℂ) (θ : Fin k → ℝ)
    (hz : ∀ j, z j = Complex.exp ((θ j : ℂ) * Complex.I))
    (N : ℕ) (i j : Fin k) (hsin : i ≠ j → Real.sin ((θ j - θ i) / 2) ≠ 0) :
    gram z N i j =
      if i = j then (N : ℂ)
      else Complex.exp (((((N : ℝ) - 1) * (θ j - θ i) / 2 : ℝ) : ℂ) * Complex.I) *
        ((Real.sin ((N : ℝ) * (θ j - θ i) / 2) / Real.sin ((θ j - θ i) / 2) : ℝ) : ℂ) := by
  rw [gram_apply_sum, Fin.sum_univ_eq_sum_range]
  have hprod : star (z i) * z j = Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I) := by
    rw [hz i, hz j]
    change starRingEnd ℂ (Complex.exp ((θ i : ℂ) * Complex.I)) * _ = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hprod, ← Complex.exp_nat_mul]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    have heq : ∀ r : ℕ, (r : ℂ) * (((θ j - θ i : ℝ) : ℂ) * Complex.I) =
        (r : ℂ) * ((θ j - θ i : ℝ) : ℂ) * Complex.I := fun r => by ring
    simp_rw [heq]
    exact dirichlet_kernel (θ j - θ i) (hsin hij) N

private lemma gram_k2 (x : ℝ) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hx0 : x ≠ 0) (N : ℕ) :
    (OMA.S_mo_155384_c2.gram ![1, Complex.exp ((x : ℂ) * Complex.I)] N).det =
      (((N : ℝ) ^ 2 - (Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2)) ^ 2 : ℝ) : ℂ) := by
  have hsin : Real.sin (x / 2) ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have : 0 < Real.sin (-(x / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1, Real.pi_pos])
      rw [Real.sin_neg, h0] at this; linarith
    · have : 0 < Real.sin (x / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.2, Real.pi_pos])
      linarith
  let θ : Fin 2 → ℝ := ![0, x]
  have hz : ∀ j : Fin 2, ![1, Complex.exp ((x : ℂ) * Complex.I)] j =
      Complex.exp ((θ j : ℂ) * Complex.I) := fun j => by
    fin_cases j <;> simp [θ]
  have hne : ∀ i j : Fin 2, i ≠ j → Real.sin ((θ j - θ i) / 2) ≠ 0 := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Real.sin ((x - 0) / 2) ≠ 0; simpa using hsin
    · change Real.sin ((0 - x) / 2) ≠ 0
      rw [show (0 - x) / 2 = -(x / 2) by ring, Real.sin_neg, neg_ne_zero]; exact hsin
    · exact absurd rfl hij
  set D1 : ℂ := ((Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2) : ℝ) : ℂ)
  set α : ℂ := Complex.exp (((((N : ℝ) - 1) * x / 2 : ℝ) : ℂ) * Complex.I)
  set β : ℂ := Complex.exp (((((N : ℝ) - 1) * -x / 2 : ℝ) : ℂ) * Complex.I)
  have h00 : OMA.S_mo_155384_c2.gram ![1, Complex.exp ((x : ℂ) * Complex.I)] N 0 0 = (N : ℂ) := by
    rw [gram_entry_exp _ θ hz N 0 0 (hne 0 0), if_pos rfl]
  have h11 : OMA.S_mo_155384_c2.gram ![1, Complex.exp ((x : ℂ) * Complex.I)] N 1 1 = (N : ℂ) := by
    rw [gram_entry_exp _ θ hz N 1 1 (hne 1 1), if_pos rfl]
  have h01 : OMA.S_mo_155384_c2.gram ![1, Complex.exp ((x : ℂ) * Complex.I)] N 0 1 = α * D1 := by
    rw [gram_entry_exp _ θ hz N 0 1 (hne 0 1), if_neg (by decide : (0 : Fin 2) ≠ 1)]
    change Complex.exp (((((N : ℝ) - 1) * (x - 0) / 2 : ℝ) : ℂ) * Complex.I) *
      ((Real.sin ((N : ℝ) * (x - 0) / 2) / Real.sin ((x - 0) / 2) : ℝ) : ℂ) = α * D1
    simp only [sub_zero]; rfl
  have h10 : OMA.S_mo_155384_c2.gram ![1, Complex.exp ((x : ℂ) * Complex.I)] N 1 0 = β * D1 := by
    rw [gram_entry_exp _ θ hz N 1 0 (hne 1 0), if_neg (by decide : (1 : Fin 2) ≠ 0)]
    change Complex.exp (((((N : ℝ) - 1) * (0 - x) / 2 : ℝ) : ℂ) * Complex.I) *
      ((Real.sin ((N : ℝ) * (0 - x) / 2) / Real.sin ((0 - x) / 2) : ℝ) : ℂ) = β * D1
    simp only [zero_sub]
    rw [show (N : ℝ) * -x / 2 = -((N : ℝ) * x / 2) by ring, show -x / 2 = -(x / 2) by ring,
        Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
  have hcancel : α * β = 1 := by
    simp only [α, β, ← Complex.exp_add]
    rw [show ((((N : ℝ) - 1) * x / 2 : ℝ) : ℂ) * Complex.I +
      ((((N : ℝ) - 1) * -x / 2 : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
  rw [det_fin_two, h00, h11, h01, h10]
  calc (N : ℂ) * (N : ℂ) - α * D1 * (β * D1) = (N : ℂ) ^ 2 - (α * β) * D1 ^ 2 := by ring
    _ = (N : ℂ) ^ 2 - D1 ^ 2 := by rw [hcancel, one_mul]
    _ = (((N : ℝ) ^ 2 - (Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2)) ^ 2 : ℝ) : ℂ) := by
      simp only [D1, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]

private lemma gram_k3_equidistant (x : ℝ) (hsinx : Real.sin x ≠ 0) (N : ℕ) :
    (OMA.S_mo_155384_c2.gram ![1, Complex.exp ((x : ℂ) * Complex.I), Complex.exp ((2 * x : ℂ) * Complex.I)] N).det =
      (((N : ℝ) ^ 3 -
        (N : ℝ) * (2 * (Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2)) ^ 2 +
          (Real.sin ((N : ℝ) * x) / Real.sin x) ^ 2) +
        2 * (Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2)) ^ 2 *
          (Real.sin ((N : ℝ) * x) / Real.sin x) : ℝ) : ℂ) := by
  have hsin2 : Real.sin (x / 2) ≠ 0 := fun h0 => hsinx (by
    rw [show x = 2 * (x / 2) by ring, Real.sin_two_mul, h0]; ring)
  let θ : Fin 3 → ℝ := ![0, x, 2 * x]
  have hz : ∀ j : Fin 3,
      ![1, Complex.exp ((x : ℂ) * Complex.I), Complex.exp ((2 * x : ℂ) * Complex.I)] j =
        Complex.exp ((θ j : ℂ) * Complex.I) := fun j => by
    fin_cases j <;> simp [θ]
  have hne : ∀ i j : Fin 3, i ≠ j → Real.sin ((θ j - θ i) / 2) ≠ 0 := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Real.sin ((x - 0) / 2) ≠ 0; simpa using hsin2
    · change Real.sin ((2 * x - 0) / 2) ≠ 0; rwa [show (2 * x - 0) / 2 = x by ring]
    · change Real.sin ((0 - x) / 2) ≠ 0
      rw [show (0 - x) / 2 = -(x / 2) by ring, Real.sin_neg, neg_ne_zero]; exact hsin2
    · exact absurd rfl hij
    · change Real.sin ((2 * x - x) / 2) ≠ 0; rwa [show (2 * x - x) / 2 = x / 2 by ring]
    · change Real.sin ((0 - 2 * x) / 2) ≠ 0
      rw [show (0 - 2 * x) / 2 = -x by ring, Real.sin_neg, neg_ne_zero]; exact hsinx
    · change Real.sin ((x - 2 * x) / 2) ≠ 0
      rw [show (x - 2 * x) / 2 = -(x / 2) by ring, Real.sin_neg, neg_ne_zero]; exact hsin2
    · exact absurd rfl hij
  let α : ℂ := Complex.exp (((((N : ℝ) - 1) * x / 2 : ℝ) : ℂ) * Complex.I)
  let D1 : ℂ := ((Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2) : ℝ) : ℂ)
  let D2 : ℂ := ((Real.sin ((N : ℝ) * x) / Real.sin x : ℝ) : ℂ)
  let T : Matrix (Fin 3) (Fin 3) ℂ := ![![(N : ℂ), D1, D2], ![D1, (N : ℂ), D1], ![D2, D1, (N : ℂ)]]
  let P : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, α, α ^ 2]
  let Pinv : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, α⁻¹, (α ^ 2)⁻¹]
  have hα0 : α ≠ 0 := Complex.exp_ne_zero _
  have hG_eq : OMA.S_mo_155384_c2.gram ![1, Complex.exp ((x : ℂ) * Complex.I), Complex.exp ((2 * x : ℂ) * Complex.I)] N =
      Pinv * T * P := by
    ext i j
    rw [gram_entry_exp _ θ hz N i j (hne i j)]
    rw [Matrix.mul_assoc]
    simp only [Pinv, P, diagonal_mul]
    rw [Matrix.mul_diagonal]
    have hodd1 : Real.sin ((N : ℝ) * -x / 2) / Real.sin (-x / 2) =
        Real.sin ((N : ℝ) * x / 2) / Real.sin (x / 2) := by
      rw [show (N : ℝ) * -x / 2 = -((N : ℝ) * x / 2) by ring, show -x / 2 = -(x / 2) by ring,
          Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
    have hodd2 : Real.sin ((N : ℝ) * -(2 * x) / 2) / Real.sin (-(2 * x) / 2) =
        Real.sin ((N : ℝ) * x) / Real.sin x := by
      rw [show (N : ℝ) * -(2 * x) / 2 = -((N : ℝ) * x) by ring, show -(2 * x) / 2 = -x by ring,
          Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
    have hev2 : Real.sin ((N : ℝ) * (2 * x) / 2) / Real.sin (2 * x / 2) =
        Real.sin ((N : ℝ) * x) / Real.sin x := by
      rw [show (N : ℝ) * (2 * x) / 2 = (N : ℝ) * x by ring, show 2 * x / 2 = x by ring]
    have hinv1 : α⁻¹ = Complex.exp (((((N : ℝ) - 1) * -x / 2 : ℝ) : ℂ) * Complex.I) := by
      simp only [α, ← Complex.exp_neg]; congr 1; push_cast; ring
    have hsq : α ^ 2 = Complex.exp (((((N : ℝ) - 1) * (2 * x) / 2 : ℝ) : ℂ) * Complex.I) := by
      simp only [α, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hinv2 : (α ^ 2)⁻¹ = Complex.exp (((((N : ℝ) - 1) * -(2 * x) / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [hsq, ← Complex.exp_neg]; congr 1; push_cast; ring
    have hcases : ∀ (a b : Fin 3),
        (if a = b then (N : ℂ)
          else Complex.exp (((((N : ℝ) - 1) * (θ b - θ a) / 2 : ℝ) : ℂ) * Complex.I) *
            ((Real.sin ((N : ℝ) * (θ b - θ a) / 2) / Real.sin ((θ b - θ a) / 2) : ℝ) : ℂ)) =
        ![1, α⁻¹, (α ^ 2)⁻¹] a * (T a b * ![1, α, α ^ 2] b) := fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp only [θ, T, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false,
          Fin.reduceEq, sub_zero, zero_sub, one_mul, mul_one]
      · change α * D1 = D1 * α; ring
      · rw [hev2, ← hsq]; exact mul_comm _ _
      · rw [hodd1, hinv1]
      · field_simp [hα0]
      · rw [show 2 * x - x = x by ring]
        change α * D1 = α⁻¹ * (D1 * α ^ 2); field_simp [hα0]
      · rw [hodd2, hinv2]
      · rw [show x - 2 * x = -x by ring, hodd1, ← hinv1]
        change α⁻¹ * D1 = (α ^ 2)⁻¹ * (D1 * α); field_simp [hα0]
      · field_simp [hα0]
    exact hcases i j
  rw [hG_eq, det_mul, det_mul]
  have hPcancel : Pinv.det * P.det = 1 := by
    rw [← det_mul]
    have : Pinv * P = 1 := by
      ext i j; simp only [Pinv, P, diagonal_mul_diagonal, one_apply]
      fin_cases i <;> fin_cases j <;> simp [hα0]
    rw [this, det_one]
  rw [show Pinv.det * T.det * P.det = (Pinv.det * P.det) * T.det by ring, hPcancel, one_mul]
  rw [det_fin_three]
  simp only [T, D1, D2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

end OMA.P_mo_155384_c2

theorem OMA.solution : type_of% @OMA.S_mo_155384_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k N z hinj hunit i j
    exact OMA.P_mo_155384_c2.gram_eq_geomQuot z hinj hunit i j
  · intro k N z
    exact OMA.P_mo_155384_c2.gram_det_cauchy_binet z
  · intro k z _
    exact OMA.P_mo_155384_c2.gram_square z
  · intro k N hkN z _
    convert OMA.P_mo_155384_c2.gram_schur hkN z
  · intro k N hkN z hinj _
    exact OMA.P_mo_155384_c2.gram_pos hkN z hinj
  · intro x hx hx0 N
    exact OMA.P_mo_155384_c2.gram_k2 x hx hx0 N
  · intro x hsinx N
    exact OMA.P_mo_155384_c2.gram_k3_equidistant x hsinx N
