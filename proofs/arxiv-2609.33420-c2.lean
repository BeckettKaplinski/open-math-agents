import OMAStatements.S_arxiv_2609_33420_c2

/-! Proof of the corrected edition of Problem 1 of Karapetyan, Ma, Wodecki and Marecek
(`arxiv-2609.33420-c2`):
- Part 1 constructs `2*d + 2` nodes `t 0 = 0` and `t 1, ..., t (2*d+1) in [1/2, 1]` and
  the explicit Lagrange-interpolation null vector of the Vandermonde matrix through
  degree `2*d`. Placing normalized weights on `j >= 1` vs all `j` yields two admissible
  measures (parallel unit-half-length segments for `n >= 2`, atomless with `s = 1`, or
  finite points for `n = 1` with `s = 0`) with identical moments through degree `2*d`
  and support Hausdorff distance at least `1/2`.
- Part 2 gives an explicit moment-based recovery rule evaluating the polynomial bump
  `(1 - ||y - x||^2 / (4*n))^d` (of total degree at most `2*d`) on the uniform
  `1/d`-grid of `[-1, 1]^n` with threshold `exp(-d^(3/4))`, which converges to
  `mu.support` in Hausdorff distance as `d -> infinity` for every admissible measure
  with polynomial lower ball-mass growth. -/

section Helpers

open Set MeasureTheory
open scoped ENNReal NNReal

open OMA.S_arxiv_2609_33420_c2 (Space Admissible HasLowerBallGrowth Index moments)

/-! ### Section 1: Vandermonde null vector via Lagrange interpolation -/

private lemma vandermonde_null_vector (m : ℕ) (_hm : 1 ≤ m) (t : Fin (m + 1) → ℝ)
    (ht : Function.Injective t) :
    ∃ lam : Fin (m + 1) → ℝ, lam 0 = 1 ∧
      ∀ k : ℕ, k < m → ∑ j : Fin (m + 1), lam j * (t j) ^ k = 0 := by
  let L : Fin (m + 1) → ℝ := fun j =>
    (∏ i ∈ Finset.univ.erase j, (t j - t i))⁻¹
  have hprod_ne : ∀ j : Fin (m + 1), ∏ i ∈ Finset.univ.erase j, (t j - t i) ≠ 0 := by
    intro j
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hi) (ht h).symm)
  have hL_ne : ∀ j : Fin (m + 1), L j ≠ 0 := fun j => inv_ne_zero (hprod_ne j)
  have hsum : ∀ k : ℕ, k < m → ∑ j : Fin (m + 1), L j * (t j) ^ k = 0 := by
    intro k hk
    let B : Fin (m + 1) → Polynomial ℝ := fun j =>
      ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (t i))
    let P : Polynomial ℝ :=
      Polynomial.X ^ k - ∑ j : Fin (m + 1), Polynomial.C ((t j) ^ k * L j) * B j
    have hBeval : ∀ j r : Fin (m + 1),
        (B j).eval (t r) = if r = j then ∏ i ∈ Finset.univ.erase j, (t j - t i) else 0 := by
      intro j r
      change (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (t i))).eval (t r) = _
      rw [Polynomial.eval_prod]
      by_cases h : r = j
      · subst h
        simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      · rw [if_neg h]
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ r⟩)
        simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hPeval : ∀ r : Fin (m + 1), P.eval (t r) = 0 := by
      intro r
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hBeval]
      have hterm : ∀ j : Fin (m + 1),
          (t j) ^ k * L j * (if r = j then ∏ i ∈ Finset.univ.erase j, (t j - t i) else 0) =
            if r = j then (t j) ^ k else 0 := by
        intro j
        split_ifs
        · dsimp only [L]
          rw [mul_assoc, inv_mul_cancel₀ (hprod_ne j), mul_one]
        · ring
      simp [hterm]
    have hBdeg : ∀ j : Fin (m + 1), (B j).natDegree = m := by
      intro j
      have hcard : (Finset.univ.erase j).card = m := by
        simp [Finset.card_erase_of_mem]
      calc (B j).natDegree
          = ∑ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (t i)).natDegree := by
            apply Polynomial.natDegree_prod
            intro i _
            exact Polynomial.X_sub_C_ne_zero _
        _ = ∑ _i ∈ Finset.univ.erase j, 1 := by
            apply Finset.sum_congr rfl
            intro i _
            exact Polynomial.natDegree_X_sub_C _
        _ = m := by simp [hcard]
    have hBmonic : ∀ j : Fin (m + 1), (B j).Monic := by
      intro j
      apply Polynomial.monic_prod_of_monic
      intro i _
      exact Polynomial.monic_X_sub_C _
    have hPdeg : P.natDegree < m + 1 := by
      have h1 : (Polynomial.X ^ k : Polynomial ℝ).natDegree ≤ m := by
        rw [Polynomial.natDegree_X_pow]
        omega
      have h2 : (∑ j : Fin (m + 1), Polynomial.C ((t j) ^ k * L j) * B j).natDegree ≤ m := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j _
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (hBdeg j))
      have hle : P.natDegree ≤ m := le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
      omega
    have hPzero : P = 0 := by
      by_contra hne
      have hroots : Finset.univ.image t ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hPeval r
      have hcard_le : (Finset.univ.image t).card ≤ P.natDegree := by
        calc (Finset.univ.image t).card
            ≤ P.roots.toFinset.card := Finset.card_le_card hroots
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
      rw [Finset.card_image_of_injective _ ht, Finset.card_fin] at hcard_le
      omega
    have hcoeff : P.coeff m = 0 := by rw [hPzero, Polynomial.coeff_zero]
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (ne_of_gt hk),
      zero_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, neg_eq_zero] at hcoeff
    have hBm : ∀ j : Fin (m + 1), (B j).coeff m = 1 := by
      intro j
      have := (hBmonic j).leadingCoeff
      rwa [Polynomial.leadingCoeff, hBdeg j] at this
    calc ∑ j : Fin (m + 1), L j * (t j) ^ k
        = ∑ j : Fin (m + 1), (t j) ^ k * L j * (B j).coeff m := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hBm j, mul_one, mul_comm]
      _ = 0 := hcoeff
  refine ⟨fun j => L j / L 0, div_self (hL_ne 0), ?_⟩
  intro k hk
  calc ∑ j : Fin (m + 1), (L j / L 0) * (t j) ^ k
      = (L 0)⁻¹ * ∑ j : Fin (m + 1), L j * (t j) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = 0 := by rw [hsum k hk, mul_zero]

/-! ### Section 2: Fixed-degree impossibility (Part 1) -/

private noncomputable def makePt {n : ℕ} (f : Fin n → ℝ) : Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm f

@[simp] private lemma makePt_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    makePt f i = f i := by
  simp [makePt]

private lemma dist_coord_le {n : ℕ} (x y : Space n) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  have h := PiLp.norm_apply_le (x - y) i
  simpa [dist_eq_norm, Real.norm_eq_abs] using h

private lemma makeNodes_props (d : ℕ) :
    let m := 2 * d + 1
    let t : Fin (m + 1) → ℝ := fun j =>
      if j.val = 0 then 0 else 1 / 2 + ((j.val - 1 : ℕ) : ℝ) / (2 * m : ℝ)
    Function.Injective t ∧ t 0 = 0 ∧
      (∀ j : Fin (m + 1), 0 ≤ t j ∧ t j ≤ 1) ∧
      (∀ j : Fin (m + 1), j ≠ 0 → 1 / 2 ≤ t j) := by
  intro m t
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have ht_ge : ∀ j : Fin (m + 1), j ≠ 0 → 1 / 2 ≤ t j := by
    intro j hj
    have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [t, if_neg hv]
    linarith [show (0 : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) / (2 * m : ℝ) by positivity]
  have ht_bounds : ∀ j : Fin (m + 1), 0 ≤ t j ∧ t j ≤ 1 := by
    intro j
    by_cases hv : j.val = 0
    · have htj : t j = 0 := if_pos hv
      rw [htj]; norm_num
    · simp only [t, if_neg hv]
      constructor
      · linarith [show (0 : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) / (2 * m : ℝ) by positivity]
      · have hle : ((j.val - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (show j.val - 1 ≤ m by omega)
        have : ((j.val - 1 : ℕ) : ℝ) / (2 * m : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h2m_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
  have ht_inj : Function.Injective t := by
    intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso
      have hge := ht_ge j (fun h => hj (by simp [h]))
      have : t i = 0 := if_pos hi
      linarith
    · exfalso
      have hge := ht_ge i (fun h => hi (by simp [h]))
      have : t j = 0 := if_pos hj
      linarith
    · simp only [t, if_neg hi, if_neg hj] at hij
      have hdiv : ((i.val - 1 : ℕ) : ℝ) / (2 * m : ℝ) = ((j.val - 1 : ℕ) : ℝ) / (2 * m : ℝ) := by
        linarith
      have heq_r : ((i.val - 1 : ℕ) : ℝ) = ((j.val - 1 : ℕ) : ℝ) := by
        exact (div_left_inj' (ne_of_gt h2m_pos)).mp hdiv
      have heq_n : i.val - 1 = j.val - 1 := by exact_mod_cast heq_r
      exact Fin.ext (by omega)
  exact ⟨ht_inj, by simp [t], ht_bounds, ht_ge⟩

private lemma makeWeights_props (d : ℕ) (t : Fin (2 * d + 2) → ℝ) (ht : Function.Injective t) :
    ∃ w0 w1 : Fin (2 * d + 2) → ℝ,
      w0 0 = 0 ∧ (∀ j, j ≠ 0 → 0 < w0 j) ∧ (∑ j, w0 j = 1) ∧
      (∀ j, 0 < w1 j) ∧ (∑ j, w1 j = 1) ∧
      (∀ k : ℕ, k ≤ 2 * d → ∑ j, w0 j * (t j) ^ k = ∑ j, w1 j * (t j) ^ k) := by
  let m := 2 * d + 1
  have hm : 1 ≤ m := by omega
  rcases vandermonde_null_vector m hm t ht with ⟨lam, hlam0, hlam⟩
  let M : ℝ := 1 + ∑ j : Fin (m + 1), |lam j|
  have hM_ge : 1 ≤ M := by
    have : 0 ≤ ∑ j : Fin (m + 1), |lam j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hM_pos : 0 < M := by linarith
  have hlam_le : ∀ j : Fin (m + 1), |lam j| ≤ M := by
    intro j
    have hle : |lam j| ≤ ∑ i : Fin (m + 1), |lam i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (lam i)) (Finset.mem_univ j)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let η : ℝ := 1 / (2 * (m : ℝ) * M)
  have hη_pos : 0 < η := by positivity
  let w0 : Fin (m + 1) → ℝ := fun j => if j = 0 then 0 else 1 / (m : ℝ)
  let w1 : Fin (m + 1) → ℝ := fun j => w0 j + η * lam j
  refine ⟨w0, w1, by simp [w0], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [w0, if_neg hj]
    positivity
  · have hcard : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by
      simp [Finset.card_erase_of_mem]
    calc ∑ j : Fin (m + 1), w0 j
        = ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 / (m : ℝ)) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
          simp only [w0, if_pos rfl, add_zero]
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_neg (Finset.ne_of_mem_erase hj)]
      _ = (m : ℝ) * (1 / (m : ℝ)) := by simp [hcard]
      _ = 1 := by field_simp
  · intro j
    by_cases hj : j = 0
    · subst hj
      simp [w1, w0, hlam0, hη_pos]
    · simp only [w1, w0, if_neg hj]
      have hbound : η * |lam j| ≤ 1 / (2 * (m : ℝ)) := by
        calc η * |lam j|
            ≤ η * M := mul_le_mul_of_nonneg_left (hlam_le j) (le_of_lt hη_pos)
          _ = 1 / (2 * (m : ℝ)) := by dsimp only [η]; field_simp
      have hneg : -(1 / (2 * (m : ℝ))) ≤ η * lam j := by
        have := abs_le.mp (show |η * lam j| ≤ 1 / (2 * (m : ℝ)) by
          rw [abs_mul, abs_of_pos hη_pos]; exact hbound)
        exact this.1
      have hdiff : (1 : ℝ) / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by ring
      linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity]
  · have hsum0 : ∑ j : Fin (m + 1), w0 j = 1 := by
      have hcard : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by
        simp [Finset.card_erase_of_mem]
      calc ∑ j : Fin (m + 1), w0 j
          = ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 / (m : ℝ)) := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
            simp only [w0, if_pos rfl, add_zero]
            apply Finset.sum_congr rfl
            intro j hj
            rw [if_neg (Finset.ne_of_mem_erase hj)]
        _ = (m : ℝ) * (1 / (m : ℝ)) := by simp [hcard]
        _ = 1 := by field_simp
    have hlam_sum : ∑ j : Fin (m + 1), lam j = 0 := by
      simpa using hlam 0 (by omega)
    calc ∑ j : Fin (m + 1), w1 j
        = (∑ j : Fin (m + 1), w0 j) + η * (∑ j : Fin (m + 1), lam j) := by
          simp only [w1, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 1 := by rw [hsum0, hlam_sum]; ring
  · intro k hk
    have hzero : ∑ j : Fin (m + 1), lam j * (t j) ^ k = 0 := hlam k (by omega)
    symm
    calc ∑ j : Fin (m + 1), w1 j * (t j) ^ k
        = (∑ j : Fin (m + 1), w0 j * (t j) ^ k) +
            η * (∑ j : Fin (m + 1), lam j * (t j) ^ k) := by
          simp only [w1, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin (m + 1), w0 j * (t j) ^ k := by rw [hzero]; ring

private lemma hausdorffEDist_contradiction {n d : ℕ} {δ : ℝ≥0} (hδ4 : (δ : ℝ) ≤ 1 / 4)
    (μ0 μ1 : Measure (Space n)) (hadm0 : Admissible μ0) (hadm1 : Admissible μ1)
    (hno0 : 2 ≤ n → ∀ x : Space n, μ0 {x} = 0)
    (hno1 : 2 ≤ n → ∀ x : Space n, μ1 {x} = 0)
    (hmom : moments (2 * d) μ0 = moments (2 * d) μ1)
    (hsep : ENNReal.ofReal (1 / 2 : ℝ) ≤ Metric.hausdorffEDist μ0.support μ1.support)
    (recover : (Index n (2 * d) → ℝ) → Finset (Space n))
    (hrec : ∀ μ : Measure (Space n), Admissible μ →
      (2 ≤ n → ∀ x : Space n, μ {x} = 0) →
      Metric.hausdorffEDist μ.support (recover (moments (2 * d) μ) : Set (Space n)) < δ) :
    False := by
  have h0 : Metric.hausdorffEDist μ0.support (recover (moments (2 * d) μ0) : Set (Space n)) < δ :=
    hrec μ0 hadm0 hno0
  have h1 : Metric.hausdorffEDist μ1.support (recover (moments (2 * d) μ0) : Set (Space n)) < δ := by
    rw [hmom]
    exact hrec μ1 hadm1 hno1
  have htri : Metric.hausdorffEDist μ0.support μ1.support ≤
      Metric.hausdorffEDist μ0.support (recover (moments (2 * d) μ0) : Set (Space n)) +
      Metric.hausdorffEDist (recover (moments (2 * d) μ0) : Set (Space n)) μ1.support :=
    Metric.hausdorffEDist_triangle
  rw [show Metric.hausdorffEDist (recover (moments (2 * d) μ0) : Set (Space n)) μ1.support =
    Metric.hausdorffEDist μ1.support (recover (moments (2 * d) μ0) : Set (Space n)) from
    Metric.hausdorffEDist_comm] at htri
  have hlt : Metric.hausdorffEDist μ0.support μ1.support < (δ : ℝ≥0∞) + (δ : ℝ≥0∞) :=
    lt_of_le_of_lt htri (ENNReal.add_lt_add h0 h1)
  have hle : (δ : ℝ≥0∞) + (δ : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    have hsum : ((δ : ℝ≥0∞) + (δ : ℝ≥0∞)) = ENNReal.ofReal ((δ : ℝ) + (δ : ℝ)) := by
      rw [ENNReal.ofReal_add (NNReal.coe_nonneg δ) (NNReal.coe_nonneg δ),
        ENNReal.ofReal_coe_nnreal]
    rw [hsum]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact not_lt_of_ge (le_trans hle hsep) hlt

private lemma sep_from_coord {n : ℕ} (hn : 1 ≤ n) (S0 S1 : Set (Space n)) (p : Space n) (hp : p ∈ S1)
    (hp0 : p ⟨0, hn⟩ = 0) (hS0 : ∀ q ∈ S0, 1 / 2 ≤ q ⟨0, hn⟩) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ Metric.hausdorffEDist S0 S1 := by
  rw [Metric.hausdorffEDist_comm]
  apply le_trans _ (Metric.infEDist_le_hausdorffEDist_of_mem hp)
  apply Metric.le_infEDist.mpr
  intro q hq
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hd := dist_coord_le p q ⟨0, hn⟩
  rw [hp0, zero_sub, abs_neg, abs_of_nonneg (by linarith [hS0 q hq])] at hd
  linarith [hS0 q hq]

/-! #### Part 1a: Case `n = 1` (finite set of `2*d + 2` points, `s = 0`) -/

private lemma admissible_dirac_sum {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Function.Injective t)
    (htb : ∀ j, 0 ≤ t j ∧ t j ≤ 1) (S : Finset (Fin (m + 1))) (hSne : S.Nonempty)
    (w : Fin (m + 1) → ℝ) (hwpos : ∀ j ∈ S, 0 < w j) (hwsum : ∑ j ∈ S, w j = 1) :
    let pt : ℝ → Space 1 := fun u => makePt (fun _ => u)
    let μ : Measure (Space 1) := ∑ j ∈ S, ENNReal.ofReal (w j) • Measure.dirac (pt (t j))
    Admissible μ ∧ μ.support = (fun j => pt (t j)) '' (S : Set (Fin (m + 1))) := by
  intro pt μ
  have hpt_inj : Function.Injective (fun j : Fin (m + 1) => pt (t j)) := by
    intro i j hij
    have h0 := congrArg (fun x : Space 1 => x 0) hij
    simp only [pt, makePt_apply] at h0
    exact ht h0
  let supp : Set (Space 1) := (fun j => pt (t j)) '' (S : Set (Fin (m + 1)))
  have hsupp_fin : supp.Finite := S.finite_toSet.image _
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => le_of_lt (hwpos j hj)), hwsum,
      ENNReal.ofReal_one]
  have hsupp_eq : μ.support = supp := by
    ext x
    rw [Measure.mem_support_iff_forall]
    constructor
    · intro hx
      by_contra hnot
      have hopen : IsOpen suppᶜ := hsupp_fin.isClosed.isOpen_compl
      have hmem : suppᶜ ∈ nhds x := hopen.mem_nhds hnot
      have hpos : 0 < μ suppᶜ := hx suppᶜ hmem
      have hzero : μ suppᶜ = 0 := by
        simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro j hj
        have hmem_s : pt (t j) ∈ supp := ⟨j, hj, rfl⟩
        rw [Measure.dirac_apply' _ hopen.measurableSet, indicator_of_notMem (by simp [hmem_s]),
          mul_zero]
      exact (ne_of_gt hpos) hzero
    · rintro ⟨j, hj, rfl⟩ U hU
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hVmem⟩
      have hle : ENNReal.ofReal (w j) ≤ μ V := by
        calc ENNReal.ofReal (w j)
            = (ENNReal.ofReal (w j) • Measure.dirac (pt (t j))) V := by
              rw [Measure.smul_apply, smul_eq_mul,
                Measure.dirac_apply' _ hVopen.measurableSet, indicator_of_mem hVmem,
                Pi.one_apply, mul_one]
          _ ≤ μ V := by
              rw [show μ V = ∑ k ∈ S, (ENNReal.ofReal (w k) • Measure.dirac (pt (t k))) V by
                simp [μ]]
              exact Finset.single_le_sum (f := fun k => (ENNReal.ofReal (w k) • Measure.dirac (pt (t k))) V)
                (fun _ _ => zero_le) hj
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hwpos j hj)) (le_trans hle (measure_mono hVU))
  let poly : MvPolynomial (Fin 1) ℝ :=
    ∏ j ∈ S, (MvPolynomial.X 0 - MvPolynomial.C (t j))
  let Z : Set (Space 1) := {x : Space 1 | ∀ p ∈ ({poly} : Finset _), MvPolynomial.eval (fun i => x i) p = 0}
  have hZ_eq : Z = supp := by
    ext x
    simp only [Z, Finset.mem_singleton, forall_eq, poly, map_prod, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero,
      supp, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨j, hj, hx0⟩
      refine ⟨j, hj, ?_⟩
      ext i
      fin_cases i
      simp [pt, hx0]
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, by simp [pt]⟩
  have hbox_eq : {x ∈ Z | (∀ i : Fin 1, |x i| ≤ 1) ∧ ∀ p ∈ (∅ : Finset (MvPolynomial (Fin 1) ℝ)),
      0 ≤ MvPolynomial.eval (fun i => x i) p} = supp := by
    rw [hZ_eq]
    ext x
    simp only [mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      rcases hx with ⟨j, _, rfl⟩
      intro i
      fin_cases i
      simp only [pt, makePt_apply]
      rw [abs_of_nonneg (htb j).1]
      exact (htb j).2
  have hdimH : dimH Z = 0 := by
    rw [hZ_eq]
    exact hsupp_fin.countable.dimH_zero
  let cmin : ℝ := S.inf' hSne w
  have hcmin_pos : 0 < cmin := by
    rcases Finset.exists_mem_eq_inf' hSne w with ⟨j, hj, hjeq⟩
    dsimp only [cmin]; rw [hjeq]; exact hwpos j hj
  let cmax : ℝ := S.sup' hSne w
  let intr : Measure (Space 1) :=
    (Measure.hausdorffMeasure ((0 : ℕ) : ℝ) : Measure (Space 1)).restrict supp
  have hintr_eq : intr = ∑ j ∈ S, Measure.dirac (pt (t j)) := by
    change (Measure.hausdorffMeasure ((0 : ℕ) : ℝ) : Measure (Space 1)).restrict supp = _
    rw [Nat.cast_zero]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.finsetSum_apply]
    have hA_eq : A ∩ supp = ⋃ j ∈ S, (A ∩ ({pt (t j)} : Set (Space 1))) := by
      ext x; simp [supp, eq_comm]
    rw [hA_eq, measure_biUnion_finset]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Measure.dirac_apply' _ hA]
      by_cases hmem : pt (t j) ∈ A
      · rw [indicator_of_mem hmem, Pi.one_apply,
          show A ∩ {pt (t j)} = {pt (t j)} by ext y; simp [hmem]]
        exact Measure.hausdorffMeasure_zero_singleton _
      · rw [indicator_of_notMem hmem,
          show A ∩ {pt (t j)} = ∅ by ext y; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]; rintro ⟨hyA, rfl⟩; exact hmem hyA, measure_empty]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro x ⟨_, rfl⟩ ⟨_, hx⟩
      exact hij (hpt_inj hx)
    · intro j _
      exact hA.inter (measurableSet_singleton _)
  have hle_low : (Real.toNNReal cmin) • intr ≤ μ := by
    refine Measure.le_intro fun A _ _ => ?_
    rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, hintr_eq]
    simp only [Measure.finsetSum_apply, Finset.mul_sum, μ, Measure.smul_apply, smul_eq_mul]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Finset.inf'_le w hj)) le_rfl
  have hle_hi : μ ≤ (Real.toNNReal cmax) • intr := by
    refine Measure.le_intro fun A _ _ => ?_
    rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, hintr_eq]
    simp only [Measure.finsetSum_apply, Finset.mul_sum, μ, Measure.smul_apply, smul_eq_mul]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Finset.le_sup' w hj)) le_rfl
  have hac : μ ≪ intr := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hzero => ?_
    have := hle_hi A
    rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, hzero, mul_zero] at this
    exact le_antisymm this bot_le
  refine ⟨⟨hprob, hsupp_eq ▸ hsupp_fin.isCompact, {poly}, ∅, 0, ?_, by rw [Nat.cast_zero]; exact hdimH, ?_, ?_, ?_⟩, hsupp_eq⟩
  · omega
  · rw [hsupp_eq]; exact hbox_eq.symm
  · simpa [intr, hsupp_eq] using hac
  · refine ⟨Real.toNNReal cmin, Real.toNNReal_pos.mpr hcmin_pos, ?_⟩
    simpa [intr, hsupp_eq] using hle_low

private lemma imposs_dim_one (d : ℕ) (δ : ℝ≥0) (hδ0 : 0 < δ) (hδ4 : (δ : ℝ) ≤ 1 / 4) :
    ¬ ∃ recover : (Index 1 (2 * d) → ℝ) → Finset (Space 1),
      ∀ μ : Measure (Space 1), Admissible μ →
        (2 ≤ 1 → ∀ x : Space 1, μ {x} = 0) →
        Metric.hausdorffEDist μ.support (recover (moments (2 * d) μ) : Set (Space 1)) < δ := by
  rintro ⟨recover, hrec⟩
  let m := 2 * d + 1
  let t : Fin (m + 1) → ℝ := fun j =>
    if j.val = 0 then 0 else 1 / 2 + ((j.val - 1 : ℕ) : ℝ) / (2 * m : ℝ)
  rcases makeNodes_props d with ⟨ht_inj, ht0, htb, ht_ge⟩
  rcases makeWeights_props d t ht_inj with ⟨w0, w1, hw0_zero, hw0_pos, hw0_sum, hw1_pos, hw1_sum, hweq⟩
  let pt : ℝ → Space 1 := fun u => makePt (fun _ => u)
  let S0 : Finset (Fin (m + 1)) := Finset.univ.erase 0
  let S1 : Finset (Fin (m + 1)) := Finset.univ
  have hS0ne : S0.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
  have hS1ne : S1.Nonempty := ⟨0, Finset.mem_univ _⟩
  have hw0_S0_sum : ∑ j ∈ S0, w0 j = 1 := by
    have := Finset.sum_erase_add Finset.univ w0 (Finset.mem_univ (0 : Fin (m + 1)))
    rw [hw0_zero, add_zero] at this
    exact this.trans hw0_sum
  rcases admissible_dirac_sum t ht_inj htb S0 hS0ne w0 (fun j hj => hw0_pos j (Finset.ne_of_mem_erase hj)) hw0_S0_sum with ⟨hadm0, hsupp0⟩
  rcases admissible_dirac_sum t ht_inj htb S1 hS1ne w1 (fun j _ => hw1_pos j) hw1_sum with ⟨hadm1, hsupp1⟩
  have hmom_eval : ∀ (S : Finset (Fin (m + 1))) (w : Fin (m + 1) → ℝ)
      (hwnn : ∀ j ∈ S, 0 ≤ w j) (α : Index 1 (2 * d)),
      moments (2 * d) (∑ j ∈ S, ENNReal.ofReal (w j) • Measure.dirac (pt (t j))) α =
        ∑ j ∈ S, w j * (t j) ^ (α.val 0) := by
    intro S w hwnn α
    let f : Space 1 → ℝ := fun x => ∏ i : Fin 1, (x i) ^ (α.val i)
    have hf_cont : Continuous f := by
      apply continuous_finsetProd
      intro i _
      exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) i).pow _
    have hint : ∀ j ∈ S, Integrable f (ENNReal.ofReal (w j) • Measure.dirac (pt (t j))) := by
      intro j _
      exact (integrable_dirac (a := pt (t j)) (f := f) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    change ∫ x, f x ∂(∑ j ∈ S, ENNReal.ofReal (w j) • Measure.dirac (pt (t j))) = _
    rw [integral_finsetSum_measure hint]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hwnn j hj), smul_eq_mul,
      integral_dirac' _ _ hf_cont.stronglyMeasurable]
    simp [f, pt]
  have hmom : moments (2 * d) (∑ j ∈ S0, ENNReal.ofReal (w0 j) • Measure.dirac (pt (t j))) =
      moments (2 * d) (∑ j ∈ S1, ENNReal.ofReal (w1 j) • Measure.dirac (pt (t j))) := by
    ext α
    rw [hmom_eval S0 w0 (fun j hj => le_of_lt (hw0_pos j (Finset.ne_of_mem_erase hj))) α,
      hmom_eval S1 w1 (fun j _ => le_of_lt (hw1_pos j)) α]
    have h0 : ∑ j ∈ S0, w0 j * (t j) ^ (α.val 0) = ∑ j : Fin (m + 1), w0 j * (t j) ^ (α.val 0) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (m + 1))), hw0_zero, zero_mul, add_zero]
    rw [h0]
    exact hweq (α.val 0) (by simpa using α.property)
  have hsep : ENNReal.ofReal (1 / 2 : ℝ) ≤
      Metric.hausdorffEDist
        (∑ j ∈ S0, ENNReal.ofReal (w0 j) • Measure.dirac (pt (t j))).support
        (∑ j ∈ S1, ENNReal.ofReal (w1 j) • Measure.dirac (pt (t j))).support := by
    rw [hsupp0, hsupp1]
    apply sep_from_coord (le_refl 1) _ _ (pt 0)
      (show pt 0 ∈ (fun j => pt (t j)) '' (S1 : Set (Fin (m + 1))) from
        ⟨0, Finset.mem_univ _, congrArg pt ht0⟩)
      (by simp [pt])
    rintro q ⟨j, hj, rfl⟩
    simp only [pt, makePt_apply]
    exact ht_ge j (Finset.ne_of_mem_erase hj)
  exact hausdorffEDist_contradiction hδ4 _ _ hadm0 hadm1 (by omega) (by omega) hmom hsep recover hrec

/-! #### Part 1b: Case `n ≥ 2` (atomless parallel segments, `s = 1 < n`) -/

private noncomputable def segEmb {n : ℕ} (hn : 2 ≤ n) (u s : ℝ) : Space n :=
  makePt (fun i => if i.val = 0 then u else if i.val = 1 then s else 0)

private lemma segEmb_isometry {n : ℕ} (hn : 2 ≤ n) (u : ℝ) : Isometry (segEmb hn u) := by
  refine Isometry.of_dist_eq fun s₁ s₂ => ?_
  rw [dist_eq_norm, Real.dist_eq]
  have hsq : ‖segEmb hn u s₁ - segEmb hn u s₂‖ ^ 2 = (s₁ - s₂) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let i1 : Fin n := ⟨1, by omega⟩
    rw [Finset.sum_eq_single i1]
    · simp [segEmb, i1, Real.norm_eq_abs, sq_abs]
    · intro i _ hi
      have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
      by_cases h0 : i.val = 0
      · simp [segEmb, h0]
      · simp [segEmb, h0, hne]
    · intro h; exact absurd (Finset.mem_univ i1) h
  nlinarith [norm_nonneg (segEmb hn u s₁ - segEmb hn u s₂), abs_nonneg (s₁ - s₂),
    sq_abs (s₁ - s₂)]

private lemma segEmb_apply_zero {n : ℕ} (hn : 2 ≤ n) (u s : ℝ) :
    segEmb hn u s ⟨0, by omega⟩ = u := by
  simp [segEmb]

private lemma segEmb_apply_one {n : ℕ} (hn : 2 ≤ n) (u s : ℝ) :
    segEmb hn u s ⟨1, by omega⟩ = s := by
  simp [segEmb]

private lemma segEmb_apply_ge_two {n : ℕ} (hn : 2 ≤ n) (u s : ℝ) (i : Fin n) (hi : 2 ≤ i.val) :
    segEmb hn u s i = 0 := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simp [segEmb, h0, h1]

private lemma segMeas_eq_hausdorff {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    let E : Set ℝ := Icc (-1 : ℝ) 1
    let seg : Set (Space n) := segEmb hn u '' E
    (volume.restrict E).map (segEmb hn u) =
      (Measure.hausdorffMeasure (1 : ℝ) : Measure (Space n)).restrict seg := by
  intro E seg
  have hiso := segEmb_isometry hn u
  have hmeas_emb : Measurable (segEmb hn u) := hiso.continuous.measurable
  have hseg_meas : MeasurableSet seg := (isCompact_Icc.image hiso.continuous).isClosed.measurableSet
  ext A hA
  rw [Measure.map_apply hmeas_emb hA, Measure.restrict_apply (hmeas_emb hA),
    Measure.restrict_apply hA]
  rw [← MeasureTheory.hausdorffMeasure_real]
  rw [← hiso.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)) (segEmb hn u ⁻¹' A ∩ E)]
  congr 1
  ext x
  simp only [mem_image, mem_inter_iff, mem_preimage, seg]
  constructor
  · rintro ⟨s, ⟨hsA, hsE⟩, rfl⟩
    exact ⟨hsA, s, hsE, rfl⟩
  · rintro ⟨hxA, s, hsE, rfl⟩
    exact ⟨s, ⟨hxA, hsE⟩, rfl⟩

private lemma admissible_seg_sum {n m : ℕ} (hn : 2 ≤ n)
    (t : Fin (m + 1) → ℝ) (ht : Function.Injective t)
    (htb : ∀ j, 0 ≤ t j ∧ t j ≤ 1) (S : Finset (Fin (m + 1))) (hSne : S.Nonempty)
    (w : Fin (m + 1) → ℝ) (hwpos : ∀ j ∈ S, 0 < w j) (hwsum : ∑ j ∈ S, w j = 1) :
    let E : Set ℝ := Icc (-1 : ℝ) 1
    let seg : Fin (m + 1) → Set (Space n) := fun j => segEmb hn (t j) '' E
    let μ : Measure (Space n) :=
      ∑ j ∈ S, ENNReal.ofReal (w j / 2) • ((volume.restrict E).map (segEmb hn (t j)))
    Admissible μ ∧ (∀ x : Space n, μ {x} = 0) ∧ μ.support = ⋃ j ∈ S, seg j := by
  intro E seg μ
  let supp : Set (Space n) := ⋃ j ∈ S, seg j
  have hseg_compact : ∀ j, IsCompact (seg j) := fun j =>
    isCompact_Icc.image (segEmb_isometry hn (t j)).continuous
  have hseg_meas : ∀ j, MeasurableSet (seg j) := fun j =>
    (hseg_compact j).isClosed.measurableSet
  have hseg_disj : Set.Pairwise (S : Set (Fin (m + 1))) (fun i j => Disjoint (seg i) (seg j)) := by
    intro i _ j _ hij
    rw [Set.disjoint_left]
    rintro x ⟨si, _, rfl⟩ ⟨sj, _, hEq⟩
    have h0 := congrArg (fun z : Space n => z ⟨0, by omega⟩) hEq
    rw [segEmb_apply_zero, segEmb_apply_zero] at h0
    exact hij (ht h0.symm)
  have hsupp_compact : IsCompact supp := S.isCompact_biUnion fun j _ => hseg_compact j
  have hvolE : volume E = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]; norm_num
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    calc ∑ j ∈ S, ENNReal.ofReal (w j / 2) *
            ((volume.restrict E).map (segEmb hn (t j))) univ
        = ∑ j ∈ S, ENNReal.ofReal (w j / 2) * ENNReal.ofReal 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Measure.map_apply (segEmb_isometry hn (t j)).continuous.measurable MeasurableSet.univ,
            preimage_univ, Measure.restrict_apply_univ, hvolE]
      _ = ∑ j ∈ S, ENNReal.ofReal (w j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← ENNReal.ofReal_mul (by linarith [hwpos j hj])]
          congr 1; ring
      _ = 1 := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => le_of_lt (hwpos j hj)), hwsum,
            ENNReal.ofReal_one]
  have hsupp_eq : μ.support = supp := by
    ext x
    rw [Measure.mem_support_iff_forall]
    constructor
    · intro hx
      by_contra hnot
      have hopen : IsOpen suppᶜ := hsupp_compact.isClosed.isOpen_compl
      have hpos : 0 < μ suppᶜ := hx suppᶜ (hopen.mem_nhds hnot)
      have hzero : μ suppᶜ = 0 := by
        simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro j hj
        rw [Measure.map_apply (segEmb_isometry hn (t j)).continuous.measurable hopen.measurableSet,
          Measure.restrict_apply ((segEmb_isometry hn (t j)).continuous.measurable hopen.measurableSet)]
        have hemp : segEmb hn (t j) ⁻¹' suppᶜ ∩ E = ∅ := by
          ext s
          simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hnotS, hsE⟩
          exact hnotS (mem_biUnion hj ⟨s, hsE, rfl⟩)
        rw [hemp, measure_empty, mul_zero]
      exact (ne_of_gt hpos) hzero
    · intro hx U hU
      rcases mem_iUnion₂.mp hx with ⟨j, hj, s, hsE, rfl⟩
      rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
      have hsub : segEmb hn (t j) '' (Metric.ball s r ∩ E) ⊆ U := by
        rintro _ ⟨s', ⟨hs'b, _⟩, rfl⟩
        apply hball
        rw [Metric.mem_ball, (segEmb_isometry hn (t j)).dist_eq]
        exact Metric.mem_ball.mp hs'b
      have hopen_inter : MeasurableSet (Metric.ball s r ∩ E) :=
        Metric.isOpen_ball.measurableSet.inter measurableSet_Icc
      have hpos_vol : 0 < volume (Metric.ball s r ∩ E) := by
        let a := max (-1 : ℝ) (s - r / 2)
        let b := min (1 : ℝ) (s + r / 2)
        have hab : a < b := by
          rcases hsE with ⟨hs1, hs2⟩
          simp only [a, b, lt_min_iff, max_lt_iff]
          constructor <;> constructor <;> linarith
        have hIoo_sub : Ioo a b ⊆ Metric.ball s r ∩ E := by
          intro y hy
          rcases hy with ⟨hy1, hy2⟩
          have hy_m1 : -1 < y := lt_of_le_of_lt (le_max_left _ _) hy1
          have hy_p1 : y < 1 := lt_of_lt_of_le hy2 (min_le_left _ _)
          have hy_lo : s - r / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy1
          have hy_hi : y < s + r / 2 := lt_of_lt_of_le hy2 (min_le_right _ _)
          refine ⟨?_, ⟨le_of_lt hy_m1, le_of_lt hy_p1⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        calc (0 : ℝ≥0∞)
            < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
          _ = volume (Ioo a b) := (Real.volume_Ioo).symm
          _ ≤ volume (Metric.ball s r ∩ E) := measure_mono hIoo_sub
      have hle_ball : ENNReal.ofReal (w j / 2) * volume (Metric.ball s r ∩ E) ≤
          μ (Metric.ball (segEmb hn (t j) s) r) := by
        have hterm : ENNReal.ofReal (w j / 2) * volume (Metric.ball s r ∩ E) ≤
            (ENNReal.ofReal (w j / 2) • ((volume.restrict E).map (segEmb hn (t j))))
              (Metric.ball (segEmb hn (t j) s) r) := by
          rw [Measure.smul_apply, smul_eq_mul,
            Measure.map_apply (segEmb_isometry hn (t j)).continuous.measurable Metric.isOpen_ball.measurableSet,
            Measure.restrict_apply ((segEmb_isometry hn (t j)).continuous.measurable Metric.isOpen_ball.measurableSet)]
          apply mul_le_mul' le_rfl
          apply measure_mono
          rintro s' ⟨hs'b, hs'E⟩
          refine ⟨?_, hs'E⟩
          change dist (segEmb hn (t j) s') (segEmb hn (t j) s) < r
          rw [(segEmb_isometry hn (t j)).dist_eq]
          exact Metric.mem_ball.mp hs'b
        calc ENNReal.ofReal (w j / 2) * volume (Metric.ball s r ∩ E)
            ≤ (ENNReal.ofReal (w j / 2) • ((volume.restrict E).map (segEmb hn (t j))))
                (Metric.ball (segEmb hn (t j) s) r) := hterm
          _ ≤ μ (Metric.ball (segEmb hn (t j) s) r) := by
              rw [show μ (Metric.ball (segEmb hn (t j) s) r) =
                ∑ k ∈ S, (ENNReal.ofReal (w k / 2) • ((volume.restrict E).map (segEmb hn (t k))))
                  (Metric.ball (segEmb hn (t j) s) r) by simp [μ]]
              exact Finset.single_le_sum
                (f := fun k => (ENNReal.ofReal (w k / 2) • ((volume.restrict E).map (segEmb hn (t k))))
                  (Metric.ball (segEmb hn (t j) s) r))
                (fun _ _ => zero_le) hj
      exact lt_of_lt_of_le
        (ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [hwpos j hj])))
          (ne_of_gt hpos_vol))
        (le_trans hle_ball (measure_mono hball))
  have hno_atom : ∀ x : Space n, μ {x} = 0 := by
    intro x
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [segMeas_eq_hausdorff hn (t j), Measure.restrict_apply (measurableSet_singleton x)]
    have hle : (Measure.hausdorffMeasure (1 : ℝ) : Measure (Space n)) ({x} ∩ seg j) ≤
        (Measure.hausdorffMeasure (1 : ℝ) : Measure (Space n)) {x} :=
      measure_mono inter_subset_left
    have hzero : (Measure.hausdorffMeasure (1 : ℝ) : Measure (Space n)) {x} = 0 := by
      rcases Measure.hausdorffMeasure_zero_or_top (by norm_num : (0 : ℝ) < 1) ({x} : Set (Space n)) with h | h
      · exact h
      · rw [Measure.hausdorffMeasure_zero_singleton] at h; exact absurd h ENNReal.one_ne_top
    rw [le_antisymm (hle.trans_eq hzero) bot_le, mul_zero]
  let poly0 : MvPolynomial (Fin n) ℝ :=
    ∏ j ∈ S, (MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.C (t j))
  let eqs : Finset (MvPolynomial (Fin n) ℝ) :=
    insert poly0 ((Finset.univ.filter (fun i : Fin n => 2 ≤ i.val)).image MvPolynomial.X)
  let Z : Set (Space n) := {x : Space n | ∀ p ∈ eqs, MvPolynomial.eval (fun i => x i) p = 0}
  have hZ_eq : Z = ⋃ j ∈ S, range (segEmb hn (t j)) := by
    ext x
    simp only [Z, eqs, mem_ofPred_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_iUnion, mem_range]
    constructor
    · intro h
      have h0 : MvPolynomial.eval (fun i => x i) poly0 = 0 := h poly0 (Or.inl rfl)
      simp only [poly0, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Finset.prod_eq_zero_iff, sub_eq_zero] at h0
      rcases h0 with ⟨j, hj, hx0⟩
      refine ⟨j, hj, x ⟨1, by omega⟩, ?_⟩
      ext i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, segEmb_apply_zero, hx0]
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi, segEmb_apply_one]
        · have hi2 : 2 ≤ i.val := by omega
          rw [segEmb_apply_ge_two hn (t j) _ i hi2]
          simpa using (h (MvPolynomial.X i) (Or.inr ⟨i, hi2, rfl⟩)).symm
    · rintro ⟨j, hj, s, rfl⟩ p (rfl | ⟨i, hi2, rfl⟩)
      · simp only [poly0, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        apply Finset.prod_eq_zero hj
        rw [segEmb_apply_zero, sub_self]
      · simp [segEmb_apply_ge_two hn (t j) s i hi2]
  have hbox_eq : {x ∈ Z | (∀ i : Fin n, |x i| ≤ 1) ∧
      ∀ p ∈ (∅ : Finset (MvPolynomial (Fin n) ℝ)), 0 ≤ MvPolynomial.eval (fun i => x i) p} = supp := by
    rw [hZ_eq]
    ext x
    simp only [mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      mem_iUnion, mem_range, supp, mem_image, E, mem_Icc]
    constructor
    · rintro ⟨⟨j, hj, s, rfl⟩, hb⟩
      refine ⟨j, hj, s, ?_, rfl⟩
      have h1 := hb ⟨1, by omega⟩
      rw [segEmb_apply_one] at h1
      exact abs_le.mp h1
    · rintro ⟨j, hj, s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨⟨j, hj, s, rfl⟩, ?_⟩
      intro i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, segEmb_apply_zero, abs_of_nonneg (htb j).1]
        exact (htb j).2
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi, segEmb_apply_one]
          exact abs_le.mpr ⟨hs1, hs2⟩
        · rw [segEmb_apply_ge_two hn (t j) s i (by omega), abs_zero]
          norm_num
  have hdimH : dimH Z = 1 := by
    rw [hZ_eq]
    have hrange_dim : ∀ j : Fin (m + 1), dimH (range (segEmb hn (t j))) = 1 := by
      intro j
      rw [← image_univ, (segEmb_isometry hn (t j)).dimH_image univ]
      have hR : dimH (univ : Set ℝ) = (Module.finrank ℝ ℝ : ℝ≥0∞) := by
        simpa using Real.dimH_univ
      simpa using hR
    have hle : dimH (⋃ j ∈ S, range (segEmb hn (t j))) ≤ 1 := by
      change dimH (⋃ j ∈ (S : Set _), range (segEmb hn (t j))) ≤ 1
      rw [dimH_bUnion S.countable_toSet]
      exact iSup₂_le fun j _ => le_of_eq (hrange_dim j)
    have hge : (1 : ℝ≥0∞) ≤ dimH (⋃ j ∈ S, range (segEmb hn (t j))) := by
      rcases hSne with ⟨j, hj⟩
      rw [← hrange_dim j]
      exact dimH_mono (subset_biUnion_of_mem (u := fun j => range (segEmb hn (t j))) hj)
    exact le_antisymm hle hge
  let intr : Measure (Space n) :=
    (Measure.hausdorffMeasure ((1 : ℕ) : ℝ) : Measure (Space n)).restrict supp
  have hintr_eq : intr = ∑ j ∈ S, (volume.restrict E).map (segEmb hn (t j)) := by
    change (Measure.hausdorffMeasure ((1 : ℕ) : ℝ) : Measure (Space n)).restrict supp = _
    rw [Nat.cast_one]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.finsetSum_apply]
    have hA_inter : A ∩ supp = ⋃ j ∈ S, (A ∩ seg j) := by
      ext x; simp [supp]
    rw [hA_inter, measure_biUnion_finset]
    · apply Finset.sum_congr rfl
      intro j _
      rw [segMeas_eq_hausdorff hn (t j), Measure.restrict_apply hA]
    · intro i hi j hj hij
      exact (hseg_disj hi hj hij).mono inter_subset_right inter_subset_right
    · intro j _
      exact hA.inter (hseg_meas j)
  let cmin : ℝ := S.inf' hSne (fun j => w j / 2)
  have hcmin_pos : 0 < cmin := by
    rcases Finset.exists_mem_eq_inf' hSne (fun j => w j / 2) with ⟨j, hj, hjeq⟩
    dsimp only [cmin]; rw [hjeq]; linarith [hwpos j hj]
  let cmax : ℝ := S.sup' hSne (fun j => w j / 2)
  have hle_low : (Real.toNNReal cmin) • intr ≤ μ := by
    refine Measure.le_intro fun A _ _ => ?_
    rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, hintr_eq]
    simp only [Measure.finsetSum_apply, Finset.mul_sum, μ, Measure.smul_apply, smul_eq_mul]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Finset.inf'_le (fun k => w k / 2) hj)) le_rfl
  have hle_hi : μ ≤ (Real.toNNReal cmax) • intr := by
    refine Measure.le_intro fun A _ _ => ?_
    rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, hintr_eq]
    simp only [Measure.finsetSum_apply, Finset.mul_sum, μ, Measure.smul_apply, smul_eq_mul]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun k => w k / 2) hj)) le_rfl
  have hac : μ ≪ intr := by
    refine Measure.AbsolutelyContinuous.mk fun A _ hzero => ?_
    have := hle_hi A
    rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, hzero, mul_zero] at this
    exact le_antisymm this bot_le
  refine ⟨⟨hprob, hsupp_eq ▸ hsupp_compact, eqs, ∅, 1, by omega, by simpa using hdimH, ?_, ?_, ?_⟩,
    hno_atom, hsupp_eq⟩
  · rw [hsupp_eq]; exact hbox_eq.symm
  · simpa [intr, hsupp_eq] using hac
  · refine ⟨Real.toNNReal cmin, Real.toNNReal_pos.mpr hcmin_pos, ?_⟩
    simpa [intr, hsupp_eq] using hle_low

private lemma imposs_dim_ge_two {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ : ℝ≥0)
    (hδ0 : 0 < δ) (hδ4 : (δ : ℝ) ≤ 1 / 4) :
    ¬ ∃ recover : (Index n (2 * d) → ℝ) → Finset (Space n),
      ∀ μ : Measure (Space n), Admissible μ →
        (2 ≤ n → ∀ x : Space n, μ {x} = 0) →
        Metric.hausdorffEDist μ.support (recover (moments (2 * d) μ) : Set (Space n)) < δ := by
  rintro ⟨recover, hrec⟩
  let m := 2 * d + 1
  let t : Fin (m + 1) → ℝ := fun j =>
    if j.val = 0 then 0 else 1 / 2 + ((j.val - 1 : ℕ) : ℝ) / (2 * m : ℝ)
  rcases makeNodes_props d with ⟨ht_inj, ht0, htb, ht_ge⟩
  rcases makeWeights_props d t ht_inj with ⟨w0, w1, hw0_zero, hw0_pos, hw0_sum, hw1_pos, hw1_sum, hweq⟩
  let E : Set ℝ := Icc (-1 : ℝ) 1
  let S0 : Finset (Fin (m + 1)) := Finset.univ.erase 0
  let S1 : Finset (Fin (m + 1)) := Finset.univ
  have hS0ne : S0.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
  have hS1ne : S1.Nonempty := ⟨0, Finset.mem_univ _⟩
  have hw0_S0_sum : ∑ j ∈ S0, w0 j = 1 := by
    have := Finset.sum_erase_add Finset.univ w0 (Finset.mem_univ (0 : Fin (m + 1)))
    rw [hw0_zero, add_zero] at this
    exact this.trans hw0_sum
  let μ0 : Measure (Space n) :=
    ∑ j ∈ S0, ENNReal.ofReal (w0 j / 2) • ((volume.restrict E).map (segEmb hn (t j)))
  let μ1 : Measure (Space n) :=
    ∑ j ∈ S1, ENNReal.ofReal (w1 j / 2) • ((volume.restrict E).map (segEmb hn (t j)))
  rcases admissible_seg_sum hn t ht_inj htb S0 hS0ne w0
    (fun j hj => hw0_pos j (Finset.ne_of_mem_erase hj)) hw0_S0_sum with ⟨hadm0, hno0, hsupp0⟩
  rcases admissible_seg_sum hn t ht_inj htb S1 hS1ne w1
    (fun j _ => hw1_pos j) hw1_sum with ⟨hadm1, hno1, hsupp1⟩
  have hmom_eval : ∀ (S : Finset (Fin (m + 1))) (w : Fin (m + 1) → ℝ)
      (hw : ∀ j ∈ S, 0 ≤ w j) (α : Index n (2 * d)),
      moments (2 * d) (∑ j ∈ S, ENNReal.ofReal (w j / 2) • ((volume.restrict E).map (segEmb hn (t j)))) α =
        (∑ j ∈ S, w j * (t j) ^ (α.val ⟨0, by omega⟩)) *
        ((1 / 2 : ℝ) * (∫ s in E, s ^ (α.val ⟨1, by omega⟩)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => 2 ≤ i.val), (0 : ℝ) ^ (α.val i)) := by
    intro S w hw α
    let f : Space n → ℝ := fun x => ∏ i : Fin n, (x i) ^ (α.val i)
    have hf_cont : Continuous f := by
      apply continuous_finsetProd
      intro i _
      exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).pow _
    change ∫ x, f x ∂(∑ j ∈ S, ENNReal.ofReal (w j / 2) • ((volume.restrict E).map (segEmb hn (t j)))) = _
    have hint : ∀ j ∈ S, Integrable f
        (ENNReal.ofReal (w j / 2) • ((volume.restrict E).map (segEmb hn (t j)))) := by
      intro j _
      have hcomp : IsCompact (segEmb hn (t j) '' E) :=
        isCompact_Icc.image (segEmb_isometry hn (t j)).continuous
      have hint0 : Integrable f ((volume.restrict E).map (segEmb hn (t j))) := by
        rw [integrable_map_measure hf_cont.aestronglyMeasurable
          (segEmb_isometry hn (t j)).continuous.measurable.aemeasurable]
        exact (hf_cont.comp (segEmb_isometry hn (t j)).continuous).continuousOn.integrableOn_Icc
      exact hint0.smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure hint, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith [hw j hj]), smul_eq_mul,
      integral_map (segEmb_isometry hn (t j)).continuous.measurable.aemeasurable
        hf_cont.aestronglyMeasurable]
    have hprod_eq : ∀ s : ℝ, f (segEmb hn (t j) s) =
        (t j) ^ (α.val ⟨0, by omega⟩) * (s ^ (α.val ⟨1, by omega⟩) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => 2 ≤ i.val), (0 : ℝ) ^ (α.val i)) := by
      intro s
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi1_ne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      change ∏ i : Fin n, (segEmb hn (t j) s i) ^ (α.val i) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hi1_ne, Finset.mem_univ i1⟩)]
      have hrest : (Finset.univ.erase i0).erase i1 =
          Finset.univ.filter (fun i : Fin n => 2 ≤ i.val) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_univ, true_and, Finset.mem_filter, i0, i1]
        constructor
        · rintro ⟨h1, h0, _⟩
          have hv0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
          have hv1 : i.val ≠ 1 := fun e => h1 (Fin.ext e)
          omega
        · intro h2
          exact ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega,
                 fun e => by have := congrArg Fin.val e; dsimp at this; omega, trivial⟩
      rw [hrest, segEmb_apply_zero, segEmb_apply_one]
      congr 2
      apply Finset.prod_congr rfl
      intro i hi
      rw [segEmb_apply_ge_two hn (t j) s i (Finset.mem_filter.mp hi).2]
    simp_rw [hprod_eq]
    rw [integral_const_mul, integral_mul_const]
    ring
  have hmom : moments (2 * d) μ0 = moments (2 * d) μ1 := by
    ext α
    rw [hmom_eval S0 w0 (fun j hj => le_of_lt (hw0_pos j (Finset.ne_of_mem_erase hj))) α,
      hmom_eval S1 w1 (fun j _ => le_of_lt (hw1_pos j)) α]
    congr 1
    have h0 : ∑ j ∈ S0, w0 j * (t j) ^ (α.val ⟨0, by omega⟩) =
        ∑ j : Fin (m + 1), w0 j * (t j) ^ (α.val ⟨0, by omega⟩) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (m + 1))), hw0_zero, zero_mul, add_zero]
    rw [h0]
    have hle : α.val ⟨0, by omega⟩ ≤ 2 * d :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) α.property
    exact hweq _ hle
  have hsep : ENNReal.ofReal (1 / 2 : ℝ) ≤ Metric.hausdorffEDist μ0.support μ1.support := by
    rw [hsupp0, hsupp1]
    have hp : segEmb hn 0 0 ∈ ⋃ j ∈ S1, segEmb hn (t j) '' E := by
      refine mem_biUnion (Finset.mem_univ 0) ⟨0, by simp [E], ?_⟩
      exact congrArg (fun u => segEmb hn u 0) ht0
    apply sep_from_coord (by omega) _ _ (segEmb hn 0 0) hp (segEmb_apply_zero hn 0 0)
    intro q hq
    rcases mem_iUnion₂.mp hq with ⟨j, hj, s, _, rfl⟩
    rw [segEmb_apply_zero]
    exact ht_ge j (Finset.ne_of_mem_erase hj)
  exact hausdorffEDist_contradiction hδ4 μ0 μ1 hadm0 hadm1 (fun _ => hno0) (fun _ => hno1)
    hmom hsep recover hrec

private lemma part1 :
    ∀ (n d : ℕ) (δ : ℝ≥0), 1 ≤ n → 0 < δ → (δ : ℝ) ≤ 1 / 4 →
      ¬ ∃ recover : (Index n (2 * d) → ℝ) → Finset (Space n),
        ∀ μ : Measure (Space n), Admissible μ →
          (2 ≤ n → ∀ x : Space n, μ {x} = 0) →
          Metric.hausdorffEDist μ.support (recover (moments (2 * d) μ) : Set (Space n)) < δ := by
  intro n d δ hn hδ0 hδ4
  by_cases h1 : n = 1
  · subst h1; exact imposs_dim_one d δ hδ0 hδ4
  · exact imposs_dim_ge_two (by omega) d δ hδ0 hδ4

/-! ### Section 3: Asymptotic recovery as `d → ∞` (Part 2) -/

private noncomputable def bumpFun (n : ℕ) (x y : Space n) : ℝ :=
  1 - (∑ i : Fin n, (y i - x i) ^ 2) / (4 * (n : ℝ))

private noncomputable def bumpPoly (n d : ℕ) (x : Space n) : MvPolynomial (Fin n) ℝ :=
  (1 - MvPolynomial.C (1 / (4 * (n : ℝ))) *
    ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2) ^ d

private lemma bumpPoly_eval (n d : ℕ) (x y : Space n) :
    MvPolynomial.eval (fun i => y i) (bumpPoly n d x) = (bumpFun n x y) ^ d := by
  simp only [bumpPoly, bumpFun, map_pow, map_sub, map_one, map_mul, MvPolynomial.eval_C,
    map_sum, MvPolynomial.eval_X]
  congr 1
  ring

private lemma bumpPoly_totalDegree (n d : ℕ) (x : Space n) :
    (bumpPoly n d x).totalDegree ≤ 2 * d := by
  have hlin : ∀ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
    intro i
    calc (MvPolynomial.X i - MvPolynomial.C (x i)).totalDegree
        ≤ max (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
            (MvPolynomial.C (x i) : MvPolynomial (Fin n) ℝ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := max_le (le_of_eq (MvPolynomial.totalDegree_X _)) (by rw [MvPolynomial.totalDegree_C]; omega)
  have hsq : ∀ i : Fin n, ((MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 : MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := by
    intro i
    calc ((MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2).totalDegree
        ≤ 2 * (MvPolynomial.X i - MvPolynomial.C (x i)).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (hlin i)
      _ = 2 := by norm_num
  have hsum : (∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 : MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := by
    apply le_trans (MvPolynomial.totalDegree_finsetSum _ _)
    exact Finset.sup_le fun i _ => hsq i
  have hbase : (1 - MvPolynomial.C (1 / (4 * (n : ℝ))) *
      ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 : MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := by
    calc _ ≤ max (1 : MvPolynomial (Fin n) ℝ).totalDegree
              (MvPolynomial.C (1 / (4 * (n : ℝ))) *
                ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
      _ ≤ 2 := max_le (by rw [MvPolynomial.totalDegree_one]; omega)
        (le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hsum))
  calc (bumpPoly n d x).totalDegree
      ≤ d * (1 - MvPolynomial.C (1 / (4 * (n : ℝ))) *
          ∑ i : Fin n, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
    _ ≤ d * 2 := Nat.mul_le_mul_left d hbase
    _ = 2 * d := mul_comm d 2

private noncomputable def evalMoments {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (m : Index n k → ℝ) : ℝ :=
  ∑ α ∈ p.support, p.coeff α * if h : ∑ i : Fin n, α i ≤ k then m ⟨α, h⟩ else 0

private lemma evalMoments_eq_integral {n k : ℕ} (μ : Measure (Space n))
    [IsProbabilityMeasure μ] (hcomp : IsCompact μ.support)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) :
    evalMoments p (moments k μ) = ∫ y, MvPolynomial.eval (fun i => y i) p ∂μ := by
  have heval : ∀ y : Space n, MvPolynomial.eval (fun i => y i) p =
      ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, (y i) ^ (α i) := by
    intro y
    rw [MvPolynomial.eval_eq']
  simp_rw [heval]
  have hint : ∀ α ∈ p.support, Integrable (fun y : Space n => p.coeff α * ∏ i : Fin n, (y i) ^ (α i)) μ := by
    intro α _
    have hcont : Continuous (fun y : Space n => p.coeff α * ∏ i : Fin n, (y i) ^ (α i)) := by
      apply continuous_const.mul
      apply continuous_finsetProd
      intro i _
      exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).pow _
    have hint_on : IntegrableOn (fun y : Space n => p.coeff α * ∏ i : Fin n, (y i) ^ (α i)) μ.support μ :=
      hcont.continuousOn.integrableOn_compact hcomp
    have hcompl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
    have hae : ∀ᵐ y ∂μ, y ∈ μ.support := ae_iff.mpr hcompl
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hint_on
  rw [integral_finsetSum _ hint]
  apply Finset.sum_congr rfl
  intro α hα
  have hdeg : ∑ i : Fin n, α i ≤ k := by
    have h1 : α.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact le_trans h1 hp
  rw [dif_pos hdeg, integral_const_mul]
  rfl

private noncomputable def gridPt (n d : ℕ) (k : Fin n → ℕ) : Space n :=
  makePt (fun i => -1 + (k i : ℝ) / (d : ℝ))

private noncomputable def unitGrid (n d : ℕ) : Finset (Space n) :=
  if d = 0 then {0}
  else (Fintype.piFinset (fun _ : Fin n => Finset.range (2 * d + 1))).image (gridPt n d)

private lemma unitGrid_mem_box {n d : ℕ} {x : Space n} (hx : x ∈ unitGrid n d) :
    ∀ i : Fin n, |x i| ≤ 1 := by
  by_cases hd : d = 0
  · subst hd
    simp only [unitGrid, ↓reduceIte, Finset.mem_singleton] at hx
    subst hx; intro i; simp
  · simp only [unitGrid, if_neg hd, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    intro i
    simp only [gridPt, makePt_apply]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hle : (k i : ℝ) ≤ (2 * d : ℝ) := by
      have := hk i; exact_mod_cast (show k i ≤ 2 * d by omega)
    have hdiv_nn : 0 ≤ (k i : ℝ) / (d : ℝ) := by positivity
    have hdiv_le : (k i : ℝ) / (d : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]; linarith
    rw [abs_le]
    constructor <;> linarith

private lemma exists_grid_near {n d : ℕ} (hd : 1 ≤ d) {p : Space n}
    (hp : ∀ i : Fin n, |p i| ≤ 1) :
    ∃ x ∈ unitGrid n d, dist p x ≤ Real.sqrt n / (2 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let k : Fin n → ℕ := fun i => Nat.floor ((p i + 1) * (d : ℝ) + 1 / 2)
  have hk_range : ∀ i : Fin n, k i < 2 * d + 1 := by
    intro i
    have hpi := (abs_le.mp (hp i)).2
    have harg : (p i + 1) * (d : ℝ) + 1 / 2 < ((2 * d + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact (Nat.floor_lt (by have := (abs_le.mp (hp i)).1; nlinarith)).mpr harg
  refine ⟨gridPt n d k, ?_, ?_⟩
  · have hne : d ≠ 0 := by omega
    simp only [unitGrid, if_neg hne, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨k, hk_range, rfl⟩
  · have hcoord : ∀ i : Fin n, |p i - gridPt n d k i| ≤ 1 / (2 * (d : ℝ)) := by
      intro i
      have harg_nn : 0 ≤ (p i + 1) * (d : ℝ) + 1 / 2 := by
        have := (abs_le.mp (hp i)).1; nlinarith
      have hlo : (k i : ℝ) ≤ (p i + 1) * (d : ℝ) + 1 / 2 := Nat.floor_le harg_nn
      have hhi : (p i + 1) * (d : ℝ) + 1 / 2 < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [gridPt, makePt_apply]
      have hdiff : p i - (-1 + (k i : ℝ) / (d : ℝ)) =
          ((p i + 1) * (d : ℝ) - (k i : ℝ)) / (d : ℝ) := by field_simp; ring
      rw [hdiff, abs_div, abs_of_pos hd_pos, div_le_div_iff₀ hd_pos (by positivity : (0 : ℝ) < 2 * d)]
      have habs : |(p i + 1) * (d : ℝ) - (k i : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hsq : dist p (gridPt n d k) ^ 2 ≤ (n : ℝ) / (4 * (d : ℝ) ^ 2) := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖p i - gridPt n d k i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / (2 * (d : ℝ))) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (p i - gridPt n d k i),
              show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity]) (hcoord i)
        _ = (n : ℝ) / (4 * (d : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have hrhs_sq : (Real.sqrt n / (2 * (d : ℝ))) ^ 2 = (n : ℝ) / (4 * (d : ℝ) ^ 2) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    nlinarith [dist_nonneg (x := p) (y := gridPt n d k),
      show (0 : ℝ) ≤ Real.sqrt n / (2 * (d : ℝ)) by positivity]

private lemma one_sub_ge_exp_neg_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  let f : ℝ → ℝ := fun s => 1 - s - Real.exp (-2 * s)
  have hf_conc : ConcaveOn ℝ (Icc (0 : ℝ) (1 / 2)) f := by
    apply ConcaveOn.sub
    · exact (concaveOn_const 1 (convex_Icc _ _)).sub (concaveOn_id (convex_Icc _ _))
    · have hcomp : ConvexOn ℝ univ (fun s : ℝ => Real.exp (-2 * s)) := by
        have h := convexOn_exp.comp_affineMap (AffineMap.homothety (0 : ℝ) (-2 : ℝ))
        simpa [Function.comp_def, AffineMap.homothety_apply] using h
      exact hcomp.subset (subset_univ _) (convex_Icc _ _)
  have h0 : 0 ≤ f 0 := by simp [f]
  have h1 : 0 ≤ f (1 / 2) := by
    simp only [f]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
    have heq : -2 * (1 / 2 : ℝ) = -1 := by norm_num
    rw [heq]; linarith
  have hconv := hf_conc.2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 2 * t by linarith) (by ring)
  have harg : (1 - 2 * t) • (0 : ℝ) + (2 * t) • (1 / 2 : ℝ) = t := by simp [smul_eq_mul]; ring
  rw [harg] at hconv
  have hnn : 0 ≤ f t := le_trans (add_nonneg (mul_nonneg (by linarith) h0)
    (mul_nonneg (by linarith) h1)) hconv
  dsimp only [f] at hnn
  linarith

private lemma norm_sq_eq_sum_sq {n : ℕ} (x y : Space n) :
    ∑ i : Fin n, (y i - x i) ^ 2 = dist y x ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.norm_eq_abs, sq_abs]

private lemma bumpFun_bounds {n : ℕ} (hn : 1 ≤ n) {x y : Space n}
    (hx : ∀ i : Fin n, |x i| ≤ 1) (hy : ∀ i : Fin n, |y i| ≤ 1) :
    0 ≤ bumpFun n x y ∧ bumpFun n x y ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum_nn : 0 ≤ ∑ i : Fin n, (y i - x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_le : ∑ i : Fin n, (y i - x i) ^ 2 ≤ 4 * (n : ℝ) := by
    calc ∑ i : Fin n, (y i - x i) ^ 2
        ≤ ∑ _i : Fin n, (4 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have h := abs_le.mp (show |y i - x i| ≤ 2 by
            calc |y i - x i| ≤ |y i| + |x i| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hy i) (hx i)
              _ = 2 := by norm_num)
          nlinarith
      _ = 4 * (n : ℝ) := by simp [mul_comm]
  unfold bumpFun
  constructor
  · have : (∑ i : Fin n, (y i - x i) ^ 2) / (4 * (n : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hsum_le
    linarith
  · have : 0 ≤ (∑ i : Fin n, (y i - x i) ^ 2) / (4 * (n : ℝ)) := by positivity
    linarith

private noncomputable def bumpRecover (n d : ℕ) (m : Index n (2 * d) → ℝ) : Finset (Space n) :=
  (unitGrid n d).filter (fun x =>
    Real.exp (-((d : ℝ) ^ ((3 : ℝ) / 4))) < evalMoments (bumpPoly n d x) m)

private lemma part2 :
    ∀ (n : ℕ), 1 ≤ n →
      ∃ recover : (d : ℕ) → (Index n (2 * d) → ℝ) → Finset (Space n),
        ∀ μ : Measure (Space n), Admissible μ → HasLowerBallGrowth μ →
          ∀ δ : ℝ≥0, 0 < δ →
            ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
              Metric.hausdorffEDist μ.support (recover d (moments (2 * d) μ) : Set (Space n)) < δ := by
  intro n hn
  refine ⟨bumpRecover n, ?_⟩
  intro μ hadm hgrow δ hδ
  rcases hadm with ⟨hprob, hcomp, eqs, ineqs, s, _, _, hsupp_box, _, _⟩
  letI : IsProbabilityMeasure μ := hprob
  rcases hgrow with ⟨c, M, hc_pos, hball⟩
  have hsupp_in_box : ∀ y ∈ μ.support, ∀ i : Fin n, |y i| ≤ 1 := by
    intro y hy
    rw [hsupp_box] at hy
    exact hy.2.1
  have hcompl_zero : μ μ.supportᶜ = 0 := Measure.measure_compl_support
  have hae_supp : ∀ᵐ y ∂μ, y ∈ μ.support := ae_iff.mpr hcompl_zero
  let ε : ℝ := (δ : ℝ) / 2
  have hε_pos : 0 < ε := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Thresholds for asymptotic domination
  have hlower_ev : ∀ᶠ d : ℕ in Filter.atTop,
      Real.sqrt n / (2 * (d : ℝ)) ≤ (d : ℝ) ^ (-(1 : ℝ) / 4) ∧
      (d : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 ∧
      (d : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ) ≤ 1 / 2 ∧
      Real.exp (-((d : ℝ) ^ ((3 : ℝ) / 4))) <
        Real.exp (-2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) *
          (c * ((d : ℝ) ^ (-(1 : ℝ) / 4)) ^ M) := by
    have hnat : Filter.Tendsto (fun d : ℕ => (d : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ d : ℕ in Filter.atTop, Real.sqrt n / (2 * (d : ℝ)) ≤ (d : ℝ) ^ (-(1 : ℝ) / 4) := by
      have ht : Filter.Tendsto (fun x : ℝ => x ^ ((3 : ℝ) / 4)) Filter.atTop Filter.atTop :=
        tendsto_rpow_atTop (by norm_num)
      filter_upwards [(ht.comp hnat).eventually_ge_atTop (Real.sqrt n / 2),
        Filter.eventually_ge_atTop 1] with d hd hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      change Real.sqrt n / 2 ≤ (d : ℝ) ^ ((3 : ℝ) / 4) at hd
      have hmul : (d : ℝ) ^ ((3 : ℝ) / 4) = (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 4) := by
        symm; nth_rw 1 [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd_pos]; congr 1; norm_num
      rw [hmul] at hd
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
      nlinarith
    have h2 : ∀ᶠ d : ℕ in Filter.atTop, (d : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
    have h3 : ∀ᶠ d : ℕ in Filter.atTop, (d : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ) ≤ 1 / 2 := by
      filter_upwards [Filter.eventually_ge_atTop 4] with d hd
      have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hr : (d : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / 2 := by
        have hsqrt : (2 : ℝ) ≤ Real.sqrt d := by
          rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hd4
        have heq : (d : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt d)⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]; congr 1; norm_num
        rw [heq]
        exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (d : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ)
          ≤ (d : ℝ) ^ (-(1 : ℝ) / 2) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hn1
        _ ≤ 1 / 2 := by linarith
    have h4 : ∀ᶠ d : ℕ in Filter.atTop,
        Real.exp (-((d : ℝ) ^ ((3 : ℝ) / 4))) <
          Real.exp (-2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) *
            (c * ((d : ℝ) ^ (-(1 : ℝ) / 4)) ^ M) := by
      have hlog : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((3 : ℝ) / 4))
          Filter.atTop (nhds 0) :=
        isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4) |>.tendsto_div_nhds_zero
      have hpow_div : Filter.Tendsto (fun x : ℝ => (2 / (n : ℝ)) * x ^ (-(1 : ℝ) / 4))
          Filter.atTop (nhds 0) := by
        rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num]
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 / (n : ℝ))
      have hconst_div : Filter.Tendsto (fun x : ℝ => (-Real.log c) / x ^ ((3 : ℝ) / 4))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
      have hsum : Filter.Tendsto
          (fun x : ℝ => (2 / (n : ℝ)) * x ^ (-(1 : ℝ) / 4) +
            ((M : ℝ) / 4) * (Real.log x / x ^ ((3 : ℝ) / 4)) +
            (-Real.log c) / x ^ ((3 : ℝ) / 4))
          Filter.atTop (nhds 0) := by
        have := (hpow_div.add (hlog.const_mul ((M : ℝ) / 4))).add hconst_div
        simpa using this
      filter_upwards [(hsum.comp hnat).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        Filter.eventually_ge_atTop 1] with d hlt hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hd34_pos : 0 < (d : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hd_pos _
      have hpow_eq : (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) ^ (-(1 : ℝ) / 4) * (d : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hd_pos]; congr 1; norm_num
      have hM_eq : ((d : ℝ) ^ (-(1 : ℝ) / 4)) ^ M =
          Real.exp (-((M : ℝ) / 4) * Real.log d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos), Real.rpow_def_of_pos hd_pos]
        congr 1; ring
      have hc_eq : c = Real.exp (Real.log c) := (Real.exp_log hc_pos).symm
      rw [hM_eq, hc_eq, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have hlt' : (2 / (n : ℝ)) * (d : ℝ) ^ (-(1 : ℝ) / 4) +
          ((M : ℝ) / 4) * (Real.log d / (d : ℝ) ^ ((3 : ℝ) / 4)) +
          (-Real.log c) / (d : ℝ) ^ ((3 : ℝ) / 4) < 1 := hlt
      have hmul := mul_lt_mul_of_pos_right hlt' hd34_pos
      have hlhs : ((2 / (n : ℝ)) * (d : ℝ) ^ (-(1 : ℝ) / 4) +
          ((M : ℝ) / 4) * (Real.log d / (d : ℝ) ^ ((3 : ℝ) / 4)) +
          (-Real.log c) / (d : ℝ) ^ ((3 : ℝ) / 4)) * (d : ℝ) ^ ((3 : ℝ) / 4) =
          2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) + ((M : ℝ) / 4) * Real.log d - Real.log c := by
        rw [hpow_eq]; field_simp; ring
      rw [hlhs, one_mul] at hmul
      have h' : 2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) + ((M : ℝ) / 4) * Real.log d - Real.log c <
          (d : ℝ) ^ ((3 : ℝ) / 4) := hmul
      linarith [show -2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) = -(2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) by ring]
    exact h1.and (h2.and (h3.and h4))
  rcases Filter.eventually_atTop.mp hlower_ev with ⟨D1, hD1⟩
  let D2 : ℕ := max 1 (max (Nat.ceil ((4 * (n : ℝ) / ε ^ 2) ^ 4) + 1)
    (Nat.ceil (Real.sqrt n / ε) + 1))
  refine ⟨max D1 D2, ?_⟩
  intro d hd
  have hd_D1 : D1 ≤ d := le_trans (le_max_left _ _) hd
  have hd_D2 : D2 ≤ d := le_trans (le_max_right _ _) hd
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd_D2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_upper : (4 * (n : ℝ) / ε ^ 2) ^ 4 < (d : ℝ) := by
    have : Nat.ceil ((4 * (n : ℝ) / ε ^ 2) ^ 4) + 1 ≤ d :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd_D2
    have h1 : (4 * (n : ℝ) / ε ^ 2) ^ 4 ≤ (Nat.ceil ((4 * (n : ℝ) / ε ^ 2) ^ 4) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((4 * (n : ℝ) / ε ^ 2) ^ 4) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  have hd_grid : Real.sqrt n / ε ≤ 2 * (d : ℝ) := by
    have : Nat.ceil (Real.sqrt n / ε) + 1 ≤ d :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd_D2
    have h1 : Real.sqrt n / ε ≤ (Nat.ceil (Real.sqrt n / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.sqrt n / ε) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  rcases hD1 d hd_D1 with ⟨hgrid_r, hr_le1, hr_half, hthresh⟩
  let S : Set (Space n) := (bumpRecover n d (moments (2 * d) μ) : Set (Space n))
  have hS_eval : ∀ x : Space n, evalMoments (bumpPoly n d x) (moments (2 * d) μ) =
      ∫ y, (bumpFun n x y) ^ d ∂μ := by
    intro x
    rw [evalMoments_eq_integral μ hcomp (bumpPoly n d x) (bumpPoly_totalDegree n d x)]
    congr 1; ext y; exact bumpPoly_eval n d x y
  -- Bound 1: every point of μ.support is within ε of some point of S
  have hb1 : ∀ p ∈ μ.support, Metric.infEDist p S ≤ ENNReal.ofReal ε := by
    intro p hp
    rcases exists_grid_near hd1 (hsupp_in_box p hp) with ⟨x, hx_grid, hdist⟩
    have hx_box : ∀ i, |x i| ≤ 1 := unitGrid_mem_box hx_grid
    have hx_mem : x ∈ bumpRecover n d (moments (2 * d) μ) := by
      simp only [bumpRecover, Finset.mem_filter]
      refine ⟨hx_grid, ?_⟩
      rw [hS_eval x]
      let r : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 4)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hd_pos _
      have hint : Integrable (fun y : Space n => (bumpFun n x y) ^ d) μ := by
        have hcont : Continuous (fun y : Space n => (bumpFun n x y) ^ d) := by
          unfold bumpFun
          apply Continuous.pow
          apply continuous_const.sub
          apply Continuous.div_const
          apply continuous_finsetSum
          intro i _
          exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).sub continuous_const).pow 2
        have hint_on := hcont.continuousOn.integrableOn_compact (μ := μ) hcomp
        rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae_supp] at hint_on
      have hlow_on : ∀ y ∈ Metric.ball p r ∩ μ.support,
          Real.exp (-2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) ≤ (bumpFun n x y) ^ d := by
        rintro y ⟨hyb, hys⟩
        have hdy : dist y x ≤ 2 * r := by
          calc dist y x ≤ dist y p + dist p x := dist_triangle y p x
            _ ≤ r + r := add_le_add (le_of_lt (Metric.mem_ball.mp hyb)) (le_trans hdist hgrid_r)
            _ = 2 * r := by ring
        have hsq : (∑ i : Fin n, (y i - x i) ^ 2) / (4 * (n : ℝ)) ≤ r ^ 2 / (n : ℝ) := by
          rw [norm_sq_eq_sum_sq]
          have : dist y x ^ 2 ≤ 4 * r ^ 2 := by
            nlinarith [dist_nonneg (x := y) (y := x)]
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith
        have hr2_eq : r ^ 2 = (d : ℝ) ^ (-(1 : ℝ) / 2) := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]; congr 1; norm_num
        have hstep : Real.exp (-2 * (r ^ 2 / (n : ℝ))) ≤ bumpFun n x y := by
          have ht1 : r ^ 2 / (n : ℝ) ≤ 1 / 2 := by rw [hr2_eq]; exact hr_half
          calc Real.exp (-2 * (r ^ 2 / (n : ℝ)))
              ≤ 1 - r ^ 2 / (n : ℝ) := one_sub_ge_exp_neg_two (by positivity) ht1
            _ ≤ bumpFun n x y := by unfold bumpFun; linarith
        have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hstep d
        rwa [← Real.exp_nat_mul, show (d : ℝ) * (-2 * (r ^ 2 / (n : ℝ))) =
          -2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) by
            rw [hr2_eq]
            have : (d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 2) = (d : ℝ) ^ ((1 : ℝ) / 2) := by
              nth_rw 1 [← Real.rpow_one (d : ℝ)]
              rw [← Real.rpow_add hd_pos]; congr 1; norm_num
            calc (d : ℝ) * (-2 * ((d : ℝ) ^ (-(1 : ℝ) / 2) / (n : ℝ)))
                = -2 * ((d : ℝ) * (d : ℝ) ^ (-(1 : ℝ) / 2)) / (n : ℝ) := by ring
              _ = -2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) := by rw [this]] at hpow
      have hnonneg : 0 ≤ᵐ[μ] (fun y : Space n => (bumpFun n x y) ^ d) := by
        filter_upwards [hae_supp] with y hy
        exact pow_nonneg (bumpFun_bounds hn hx_box (hsupp_in_box y hy)).1 d
      have hball_meas : MeasurableSet (Metric.ball p r ∩ μ.support) :=
        Metric.isOpen_ball.measurableSet.inter hcomp.isClosed.measurableSet
      have hmu_eq : μ (Metric.ball p r ∩ μ.support) = μ (Metric.ball p r) := by
        have hdiff : μ (Metric.ball p r \ μ.support) = 0 :=
          measure_mono_null (fun _ h => h.2) hcompl_zero
        calc μ (Metric.ball p r ∩ μ.support)
            = μ (Metric.ball p r ∩ μ.support) + μ (Metric.ball p r \ μ.support) := by
              rw [hdiff, add_zero]
          _ = μ (Metric.ball p r) := measure_inter_add_sdiff _ hcomp.isClosed.measurableSet
      have hint_ge : Real.exp (-2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) * (c * r ^ M) ≤
          ∫ y, (bumpFun n x y) ^ d ∂μ := by
        calc Real.exp (-2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) * (c * r ^ M)
            ≤ Real.exp (-2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) * (μ (Metric.ball p r)).toReal := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
              have hle := hball p hp r hr_pos hr_le1
              have hfin : μ (Metric.ball p r) ≠ ⊤ := measure_ne_top μ _
              have := ENNReal.toReal_mono hfin hle
              rwa [ENNReal.toReal_ofReal (by positivity)] at this
          _ = ∫ _y in Metric.ball p r ∩ μ.support,
                Real.exp (-2 * (d : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) ∂μ := by
              rw [setIntegral_const, Measure.real, hmu_eq, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in Metric.ball p r ∩ μ.support, (bumpFun n x y) ^ d ∂μ :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
                hint.integrableOn hball_meas hlow_on
          _ ≤ ∫ y, (bumpFun n x y) ^ d ∂μ :=
              setIntegral_le_integral hint hnonneg
      exact lt_of_lt_of_le hthresh hint_ge
    apply le_trans (Metric.infEDist_le_edist_of_mem hx_mem)
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    calc dist p x ≤ Real.sqrt n / (2 * (d : ℝ)) := hdist
      _ ≤ ε := by rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hε_pos] at hd_grid; linarith
  -- Bound 2: every point of S is within ε of some point of μ.support
  have hb2 : ∀ x ∈ S, Metric.infEDist x μ.support ≤ ENNReal.ofReal ε := by
    intro x hx
    simp only [S, Finset.mem_coe, bumpRecover, Finset.mem_filter] at hx
    rcases hx with ⟨hx_grid, hgt⟩
    have hx_box : ∀ i, |x i| ≤ 1 := unitGrid_mem_box hx_grid
    by_contra hfar
    push Not at hfar
    have hall_ge : ∀ y ∈ μ.support, ε ≤ dist y x := by
      intro y hy
      have hlt : ENNReal.ofReal ε < edist x y :=
        lt_of_lt_of_le hfar (Metric.infEDist_le_edist_of_mem hy)
      rw [edist_comm, edist_dist] at hlt
      exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hε_pos)).mp hlt)
    have hupper_on : ∀ y ∈ μ.support,
        (bumpFun n x y) ^ d ≤ Real.exp (-((d : ℝ) * (ε ^ 2 / (4 * (n : ℝ))))) := by
      intro y hy
      have hsq : ε ^ 2 ≤ ∑ i : Fin n, (y i - x i) ^ 2 := by
        rw [norm_sq_eq_sum_sq]
        nlinarith [hall_ge y hy]
      have hstep : bumpFun n x y ≤ Real.exp (-(ε ^ 2 / (4 * (n : ℝ)))) := by
        calc bumpFun n x y
            ≤ 1 - ε ^ 2 / (4 * (n : ℝ)) := by
              unfold bumpFun
              linarith [div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * n)]
          _ = -(ε ^ 2 / (4 * (n : ℝ))) + 1 := by ring
          _ ≤ Real.exp (-(ε ^ 2 / (4 * (n : ℝ)))) := Real.add_one_le_exp _
      have hpow := pow_le_pow_left₀ (bumpFun_bounds hn hx_box (hsupp_in_box y hy)).1 hstep d
      rwa [← Real.exp_nat_mul, mul_neg] at hpow
    have hint : Integrable (fun y : Space n => (bumpFun n x y) ^ d) μ := by
      have hcont : Continuous (fun y : Space n => (bumpFun n x y) ^ d) := by
        unfold bumpFun
        apply Continuous.pow
        apply continuous_const.sub
        apply Continuous.div_const
        apply continuous_finsetSum
        intro i _
        exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).sub continuous_const).pow 2
      have hint_on := hcont.continuousOn.integrableOn_compact (μ := μ) hcomp
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae_supp] at hint_on
    have hint_le : ∫ y, (bumpFun n x y) ^ d ∂μ ≤
        Real.exp (-((d : ℝ) * (ε ^ 2 / (4 * (n : ℝ))))) := by
      calc ∫ y, (bumpFun n x y) ^ d ∂μ
          ≤ ∫ _y, Real.exp (-((d : ℝ) * (ε ^ 2 / (4 * (n : ℝ))))) ∂μ :=
            integral_mono_ae hint (integrable_const _) (by filter_upwards [hae_supp] with y hy; exact hupper_on y hy)
        _ = Real.exp (-((d : ℝ) * (ε ^ 2 / (4 * (n : ℝ))))) := by simp
    have hcomp_exp : Real.exp (-((d : ℝ) * (ε ^ 2 / (4 * (n : ℝ))))) ≤
        Real.exp (-((d : ℝ) ^ ((3 : ℝ) / 4))) := by
      apply Real.exp_le_exp.mpr
      have hd14 : 4 * (n : ℝ) / ε ^ 2 < (d : ℝ) ^ ((1 : ℝ) / 4) := by
        have hbase_nn : 0 ≤ 4 * (n : ℝ) / ε ^ 2 := by positivity
        have hpow := Real.rpow_lt_rpow (by positivity) hd_upper (by norm_num : (0 : ℝ) < 1 / 4)
        rw [← Real.rpow_natCast (4 * (n : ℝ) / ε ^ 2) 4,
          ← Real.rpow_mul hbase_nn] at hpow
        simpa using hpow
      have hmul := mul_lt_mul_of_pos_right hd14 (Real.rpow_pos_of_pos hd_pos ((3 : ℝ) / 4))
      have hd_eq : (d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((3 : ℝ) / 4) = (d : ℝ) := by
        rw [← Real.rpow_add hd_pos]; norm_num
      rw [hd_eq] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul (by positivity : (0 : ℝ) < ε ^ 2 / (4 * n))
      have hlhs : 4 * (n : ℝ) / ε ^ 2 * (d : ℝ) ^ ((3 : ℝ) / 4) * (ε ^ 2 / (4 * n)) =
          (d : ℝ) ^ ((3 : ℝ) / 4) := by field_simp
      rw [hlhs] at hmul2
      linarith
    rw [hS_eval x] at hgt
    exact not_lt_of_ge (le_trans hint_le hcomp_exp) hgt
  have hle : Metric.hausdorffEDist μ.support S ≤ ENNReal.ofReal ε :=
    Metric.hausdorffEDist_le_of_infEDist hb1 hb2
  refine lt_of_le_of_lt hle ?_
  rw [show (δ : ℝ≥0∞) = ENNReal.ofReal (δ : ℝ) from (ENNReal.ofReal_coe_nnreal).symm]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by dsimp only [ε]; linarith)

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33420_c2.main :=
  ⟨part1, part2⟩
