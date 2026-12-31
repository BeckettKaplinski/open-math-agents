import OMAStatements.S_mo_205833_c2

/-!
# Proof of maximizing a sum of logarithms on the simplex (MO 205833)

Proves all conjuncts of `OMA.S_mo_205833_c2.main`:
1. Existence of a global maximizer by restricting to a nonempty compact
   sublevel subset of the simplex bounded away from zero row sums.
2. Exact KKT necessary and sufficient condition via `log t <= t - 1` and
   directional perturbation `(1 - t) lam + t e_k`.
3. Concavity of `obj` and uniqueness of optimal row sums via strict concavity
   of `Real.log` on `(0, infinity)`.
4. Cover's (1984) multiplicative-updates iteration: invariance, monotone ascent
   via Jensen's inequality, KL-divergence decrease
   `klDiv lam* lam - klDiv lam* (T lam) >= (1/m) (L(lam*) - L(lam))`,
   telescoping to the explicit `O(1 / (T + 1))` rate and global convergence.
5. Max Alekseyev's AM-GM upper bound via `Real.geom_mean_le_arith_mean_weighted`
   (or `log t <= t - 1` applied to `rowSum c lam i / (Cmax / m)`).
6. Parent `m = 1, n = 2` inequality directly from `Real.log_le_log`.

Source: https://mathoverflow.net/questions/205833
Credit: @yhay81
-/

namespace OMA.P_mo_205833_c2

private def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {lam | (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1}

private def rowSum {m n : ℕ} (c : Fin m → Fin n → ℝ) (lam : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ k, lam k * c i k

private noncomputable def obj {m n : ℕ} (c : Fin m → Fin n → ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ i, Real.log (rowSum c lam i)

private noncomputable def coverStep {m n : ℕ} (c : Fin m → Fin n → ℝ)
    (lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  lam k / (m : ℝ) * ∑ i, c i k / rowSum c lam i

private noncomputable def klDiv {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ k, p k * Real.log (p k / q k)

private lemma rowSum_continuous {m n : ℕ} (c : Fin m → Fin n → ℝ) (i : Fin m) :
    Continuous fun lam : Fin n → ℝ => rowSum c lam i :=
  continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const

private lemma isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {lam : Fin n → ℝ | ∀ k, 0 ≤ lam k} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    have h2 : IsClosed {lam : Fin n → ℝ | ∑ k : Fin n, lam k = 1} :=
      isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const
    exact h1.inter h2
  · rintro lam ⟨hnn, hsum⟩ k _
    refine ⟨hnn k, ?_⟩
    calc lam k ≤ ∑ j : Fin n, lam j :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)
      _ = 1 := hsum

private lemma rowSum_le_max {m n : ℕ} (c : Fin m → Fin n → ℝ)
    (lam : Fin n → ℝ) (hlam : lam ∈ simplex n) (i : Fin m)
    (M : ℝ) (hM : ∀ k, c i k ≤ M) :
    rowSum c lam i ≤ M := by
  calc rowSum c lam i = ∑ k, lam k * c i k := rfl
    _ ≤ ∑ k, lam k * M :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (hlam.1 k)
    _ = (∑ k, lam k) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hlam.2, one_mul]

private lemma exists_maximizer {m n : ℕ} (c : Fin m → Fin n → ℝ) (_hm : 1 ≤ m) (hn : 1 ≤ n)
    (hnn : ∀ i k, 0 ≤ c i k) (hrow : ∀ i, ∃ k, 0 < c i k) :
    ∃ lamStar ∈ simplex n, (∀ i, 0 < rowSum c lamStar i) ∧
      ∀ lam ∈ simplex n, (∀ i, 0 < rowSum c lam i) → obj c lam ≤ obj c lamStar := by
  let lam0 : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlam0_s : lam0 ∈ simplex n :=
    ⟨fun _ => by positivity, by
      simp [lam0, hn_pos.ne']⟩
  have hlam0_p : ∀ i, 0 < rowSum c lam0 i := by
    intro i
    obtain ⟨k0, hk0⟩ := hrow i
    have h1 : lam0 k0 * c i k0 ≤ rowSum c lam0 i :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hlam0_s.1 k) (hnn i k)) (Finset.mem_univ k0)
    have h2 : 0 < lam0 k0 * c i k0 := mul_pos (by dsimp only [lam0]; positivity) hk0
    linarith
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : Fin m → ℝ := fun i => Finset.univ.sup' huniv_ne (fun k => c i k)
  have hM_ge : ∀ i k, c i k ≤ M i := fun i k =>
    Finset.le_sup' (fun k => c i k) (Finset.mem_univ k)
  have hM_pos : ∀ i, 0 < M i := fun i => by
    obtain ⟨k0, hk0⟩ := hrow i
    exact hk0.trans_le (hM_ge i k0)
  have hprodM_pos : 0 < ∏ j : Fin m, M j := Finset.prod_pos fun j _ => hM_pos j
  let δ : Fin m → ℝ := fun i => Real.exp (obj c lam0) * M i / ∏ j : Fin m, M j
  have hδ_pos : ∀ i, 0 < δ i := fun i =>
    div_pos (mul_pos (Real.exp_pos _) (hM_pos i)) hprodM_pos
  have hlam0_δ : ∀ i, δ i ≤ rowSum c lam0 i := by
    intro i
    have hexp : Real.exp (obj c lam0) = ∏ j : Fin m, rowSum c lam0 j := by
      dsimp only [obj]
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => Real.exp_log (hlam0_p j)
    have hsplit : ∏ j : Fin m, rowSum c lam0 j =
        rowSum c lam0 i * ∏ j ∈ Finset.univ.erase i, rowSum c lam0 j :=
      (Finset.mul_prod_erase Finset.univ (fun j => rowSum c lam0 j) (Finset.mem_univ i)).symm
    have hsplitM : ∏ j : Fin m, M j = M i * ∏ j ∈ Finset.univ.erase i, M j :=
      (Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)).symm
    have herase_le : ∏ j ∈ Finset.univ.erase i, rowSum c lam0 j ≤
        ∏ j ∈ Finset.univ.erase i, M j :=
      Finset.prod_le_prod (fun j _ => (hlam0_p j).le)
        (fun j _ => rowSum_le_max c lam0 hlam0_s j (M j) (hM_ge j))
    dsimp only [δ]
    rw [div_le_iff₀ hprodM_pos, hexp, hsplit, hsplitM]
    have hMi : 0 < M i := hM_pos i
    have hri : 0 < rowSum c lam0 i := hlam0_p i
    calc rowSum c lam0 i * (∏ j ∈ Finset.univ.erase i, rowSum c lam0 j) * M i
        = rowSum c lam0 i * M i * (∏ j ∈ Finset.univ.erase i, rowSum c lam0 j) := by ring
      _ ≤ rowSum c lam0 i * M i * (∏ j ∈ Finset.univ.erase i, M j) :=
          mul_le_mul_of_nonneg_left herase_le (mul_pos hri hMi).le
      _ = rowSum c lam0 i * (M i * ∏ j ∈ Finset.univ.erase i, M j) := by ring
  let K : Set (Fin n → ℝ) := {lam ∈ simplex n | ∀ i, δ i ≤ rowSum c lam i}
  have hK_closed : IsClosed {lam : Fin n → ℝ | ∀ i, δ i ≤ rowSum c lam i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (rowSum_continuous c i)
  have hK_comp : IsCompact K := (isCompact_simplex n).inter_right hK_closed
  have hK_ne : K.Nonempty := ⟨lam0, hlam0_s, hlam0_δ⟩
  have hcont_obj : ContinuousOn (obj c) K := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (rowSum_continuous c i).continuousOn.log fun lam hlam => ?_
    exact ((hδ_pos i).trans_le (hlam.2 i)).ne'
  obtain ⟨lamStar, hlsK, hls_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_obj
  refine ⟨lamStar, hlsK.1, fun i => (hδ_pos i).trans_le (hlsK.2 i), fun lam hlam hpos => ?_⟩
  by_cases hmem : lam ∈ K
  · exact hls_max hmem
  · have hex : ∃ i : Fin m, rowSum c lam i < δ i := by
      by_contra hall
      push Not at hall
      exact hmem ⟨hlam, hall⟩
    obtain ⟨i, hi⟩ := hex
    have hexp_lt : Real.exp (obj c lam) < Real.exp (obj c lam0) := by
      have h1 : Real.exp (obj c lam) = ∏ j : Fin m, rowSum c lam j := by
        dsimp only [obj]
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => Real.exp_log (hpos j)
      rw [h1, ← Finset.mul_prod_erase Finset.univ (fun j => rowSum c lam j) (Finset.mem_univ i)]
      have herase_le : ∏ j ∈ Finset.univ.erase i, rowSum c lam j ≤
          ∏ j ∈ Finset.univ.erase i, M j :=
        Finset.prod_le_prod (fun j _ => (hpos j).le)
          (fun j _ => rowSum_le_max c lam hlam j (M j) (hM_ge j))
      have herase_pos : 0 < ∏ j ∈ Finset.univ.erase i, M j :=
        Finset.prod_pos fun j _ => hM_pos j
      have hsplitM : ∏ j : Fin m, M j = M i * ∏ j ∈ Finset.univ.erase i, M j :=
        (Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)).symm
      have hδ_mul : δ i * ∏ j ∈ Finset.univ.erase i, M j = Real.exp (obj c lam0) := by
        dsimp only [δ]; rw [hsplitM]
        field_simp [(hM_pos i).ne', herase_pos.ne']
      calc rowSum c lam i * ∏ j ∈ Finset.univ.erase i, rowSum c lam j
          ≤ rowSum c lam i * ∏ j ∈ Finset.univ.erase i, M j :=
            mul_le_mul_of_nonneg_left herase_le (hpos i).le
        _ < δ i * ∏ j ∈ Finset.univ.erase i, M j :=
            mul_lt_mul_of_pos_right hi herase_pos
        _ = Real.exp (obj c lam0) := hδ_mul
    have hlt : obj c lam < obj c lam0 := Real.exp_lt_exp.mp hexp_lt
    exact hlt.le.trans (hls_max ⟨hlam0_s, hlam0_δ⟩)

private lemma kkt_iff {m n : ℕ} (c : Fin m → Fin n → ℝ) (hm : 1 ≤ m)
    (hnn : ∀ i k, 0 ≤ c i k) (lam : Fin n → ℝ) (hlam : lam ∈ simplex n)
    (hpos : ∀ i, 0 < rowSum c lam i) :
    (∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam) ↔
      ∀ k : Fin n, ∑ i, c i k / rowSum c lam i ≤ (m : ℝ) := by
  constructor
  · intro hopt k
    let e : Fin n → ℝ := fun j => if j = k then 1 else 0
    let φ : ℝ → Fin n → ℝ := fun t j => (1 - t) * lam j + t * e j
    have hφ_s : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ t ∈ simplex n := by
      intro t ht0 ht1
      refine ⟨fun j => by
        dsimp only [φ, e]; split_ifs <;> nlinarith [hlam.1 j], ?_⟩
      dsimp only [φ, e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlam.2]
      simp
    have hφ_row : ∀ t : ℝ, ∀ i : Fin m,
        rowSum c (φ t) i = rowSum c lam i + t * (c i k - rowSum c lam i) := by
      intro t i
      dsimp only [rowSum, φ, e]
      calc ∑ j, ((1 - t) * lam j + t * (if j = k then 1 else 0)) * c i j
          = (1 - t) * (∑ j, lam j * c i j) + t * ∑ j, (if j = k then c i j else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        _ = (1 - t) * (∑ j, lam j * c i j) + t * c i k := by simp
        _ = (∑ j, lam j * c i j) + t * (c i k - ∑ j, lam j * c i j) := by ring
    have hφ_pos : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ i, 0 < rowSum c (φ t) i := by
      intro t ht0 ht1 i
      rw [hφ_row]
      have hc_nn : 0 ≤ c i k := hnn i k
      nlinarith [hpos i]
    have hderiv : HasDerivAt (fun t => obj c (φ t))
        (∑ i : Fin m, (c i k - rowSum c lam i) / rowSum c lam i) 0 := by
      unfold obj
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlin : HasDerivAt (fun t => rowSum c (φ t) i) (c i k - rowSum c lam i) 0 := by
        have hfn : (fun t => rowSum c (φ t) i) =
            fun t => rowSum c lam i + t * (c i k - rowSum c lam i) := funext fun t => hφ_row t i
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ => t * (c i k - rowSum c lam i))
            (c i k - rowSum c lam i) 0 := by
          have := (hasDerivAt_id' (0 : ℝ)).mul_const (c i k - rowSum c lam i)
          rw [one_mul] at this
          exact this
        exact h1.const_add (rowSum c lam i)
      have h0 : rowSum c (φ 0) i = rowSum c lam i := by rw [hφ_row]; ring
      have hlog := (Real.hasDerivAt_log (by rw [h0]; exact (hpos i).ne')).comp 0 hlin
      rw [h0] at hlog
      have hlog' : HasDerivAt (fun t => Real.log (rowSum c (φ t) i))
          ((rowSum c lam i)⁻¹ * (c i k - rowSum c lam i)) 0 := hlog
      exact hlog'.congr_deriv (by rw [div_eq_mul_inv, mul_comm])
    have hd_nonpos : ∑ i : Fin m, (c i k - rowSum c lam i) / rowSum c lam i ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have htend : Filter.Tendsto (fun t : ℝ => (obj c (φ t) - obj c (φ 0)) / t)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑ i : Fin m, (c i k - rowSum c lam i) / rowSum c lam i)) :=
        hderiv.tendsto_slope_zero_right.congr fun t => by rw [smul_eq_mul, div_eq_inv_mul, zero_add]
      have hev1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (obj c (φ t) - obj c (φ 0)) / t :=
        htend.eventually (lt_mem_nhds hgt)
      have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT (by norm_num)
      obtain ⟨t, ht_pos_q, ht0, ht1⟩ := (hev1.and hev2).exists
      have h0eq : φ 0 = lam := by funext j; dsimp only [φ]; ring
      rw [h0eq] at ht_pos_q
      have hle : obj c (φ t) ≤ obj c lam := hopt (φ t) (hφ_s t ht0.le ht1.le) (hφ_pos t ht0.le ht1)
      have : (obj c (φ t) - obj c lam) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le
      linarith
    have hsplit : ∑ i : Fin m, (c i k - rowSum c lam i) / rowSum c lam i =
        (∑ i : Fin m, c i k / rowSum c lam i) - (m : ℝ) := by
      calc ∑ i : Fin m, (c i k - rowSum c lam i) / rowSum c lam i
          = ∑ i : Fin m, (c i k / rowSum c lam i - 1) :=
            Finset.sum_congr rfl fun i _ => by rw [sub_div, div_self (hpos i).ne']
        _ = (∑ i : Fin m, c i k / rowSum c lam i) - ∑ _i : Fin m, (1 : ℝ) := Finset.sum_sub_distrib _ _
        _ = (∑ i : Fin m, c i k / rowSum c lam i) - (m : ℝ) := by simp
    linarith
  · intro hkkt μ hμ hμpos
    have hdiff : obj c μ - obj c lam ≤
        ∑ i : Fin m, (rowSum c μ i / rowSum c lam i - 1) := by
      unfold obj
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Real.log_div (hμpos i).ne' (hpos i).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hμpos i) (hpos i))
    have hswap : ∑ i : Fin m, (rowSum c μ i / rowSum c lam i - 1) =
        (∑ k : Fin n, μ k * ∑ i : Fin m, c i k / rowSum c lam i) - (m : ℝ) := by
      rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1
      calc ∑ i : Fin m, rowSum c μ i / rowSum c lam i
          = ∑ i : Fin m, ∑ k : Fin n, μ k * (c i k / rowSum c lam i) :=
            Finset.sum_congr rfl fun i _ => by
              rw [rowSum, Finset.sum_div]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin n, ∑ i : Fin m, μ k * (c i k / rowSum c lam i) := Finset.sum_comm
        _ = ∑ k : Fin n, μ k * ∑ i : Fin m, c i k / rowSum c lam i :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    have hle_m : ∑ k : Fin n, μ k * ∑ i : Fin m, c i k / rowSum c lam i ≤ (m : ℝ) := by
      calc ∑ k : Fin n, μ k * ∑ i : Fin m, c i k / rowSum c lam i
          ≤ ∑ k : Fin n, μ k * (m : ℝ) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hkkt k) (hμ.1 k)
        _ = (∑ k : Fin n, μ k) * (m : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (m : ℝ) := by rw [hμ.2, one_mul]
    linarith

private lemma kkt_eq_of_pos {m n : ℕ} (c : Fin m → Fin n → ℝ) (hm : 1 ≤ m)
    (hnn : ∀ i k, 0 ≤ c i k) (lam : Fin n → ℝ) (hlam : lam ∈ simplex n)
    (hpos : ∀ i, 0 < rowSum c lam i)
    (hopt : ∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam) :
    ∀ k : Fin n, 0 < lam k → ∑ i, c i k / rowSum c lam i = (m : ℝ) := by
  have hkkt := (kkt_iff c hm hnn lam hlam hpos).mp hopt
  have hsum : ∑ k : Fin n, lam k * ((m : ℝ) - ∑ i : Fin m, c i k / rowSum c lam i) = 0 := by
    calc ∑ k : Fin n, lam k * ((m : ℝ) - ∑ i : Fin m, c i k / rowSum c lam i)
        = (∑ k : Fin n, lam k) * (m : ℝ) -
            ∑ k : Fin n, ∑ i : Fin m, lam k * (c i k / rowSum c lam i) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_sub, ← Finset.mul_sum]
      _ = (m : ℝ) - ∑ i : Fin m, ∑ k : Fin n, lam k * c i k / rowSum c lam i := by
          rw [hlam.2, one_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      _ = (m : ℝ) - ∑ i : Fin m, rowSum c lam i / rowSum c lam i := by
          congr 1; exact Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm
      _ = (m : ℝ) - ∑ _i : Fin m, (1 : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun i _ => div_self (hpos i).ne'
      _ = 0 := by simp
  intro k hk
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ lam j * ((m : ℝ) - ∑ i : Fin m, c i j / rowSum c lam i) := fun j _ =>
    mul_nonneg (hlam.1 j) (sub_nonneg.mpr (hkkt j))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum k (Finset.mem_univ k)
  have hsub0 : (m : ℝ) - ∑ i : Fin m, c i k / rowSum c lam i = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hk.ne'
  linarith

private lemma obj_concave {m n : ℕ} (c : Fin m → Fin n → ℝ)
    (lam₁ lam₂ : Fin n → ℝ) (t : ℝ)
    (hpos₁ : ∀ i, 0 < rowSum c lam₁ i) (hpos₂ : ∀ i, 0 < rowSum c lam₂ i)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * obj c lam₁ + (1 - t) * obj c lam₂ ≤ obj c (t • lam₁ + (1 - t) • lam₂) := by
  unfold obj
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlin : rowSum c (t • lam₁ + (1 - t) • lam₂) i =
      t * rowSum c lam₁ i + (1 - t) * rowSum c lam₂ i := by
    dsimp only [rowSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hlin]
  exact strictConcaveOn_log_Ioi.concaveOn.2 (hpos₁ i) (hpos₂ i) ht0 (by linarith) (by ring)

private lemma opt_rowSum_unique {m n : ℕ} (c : Fin m → Fin n → ℝ)
    (lam₁ lam₂ : Fin n → ℝ) (h1 : lam₁ ∈ simplex n) (h2 : lam₂ ∈ simplex n)
    (hpos₁ : ∀ i, 0 < rowSum c lam₁ i) (hpos₂ : ∀ i, 0 < rowSum c lam₂ i)
    (hopt₁ : ∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam₁)
    (hopt₂ : ∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lam₂) :
    rowSum c lam₁ = rowSum c lam₂ := by
  let mid : Fin n → ℝ := (1 / 2 : ℝ) • lam₁ + (1 - (1 / 2 : ℝ)) • lam₂
  have hmid_s : mid ∈ simplex n :=
    ⟨fun k => by dsimp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [h1.1 k, h2.1 k],
     by
       dsimp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
       rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.2, h2.2]; ring⟩
  have hmid_row : ∀ i, rowSum c mid i = (1 / 2 : ℝ) * rowSum c lam₁ i + (1 / 2 : ℝ) * rowSum c lam₂ i := by
    intro i; dsimp only [mid, rowSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hmid_p : ∀ i, 0 < rowSum c mid i := fun i => by rw [hmid_row]; linarith [hpos₁ i, hpos₂ i]
  have heq_obj : obj c lam₁ = obj c lam₂ := le_antisymm (hopt₂ lam₁ h1 hpos₁) (hopt₁ lam₂ h2 hpos₂)
  have hmid_le : obj c mid ≤ obj c lam₁ := hopt₁ mid hmid_s hmid_p
  have hsum_eq : ∑ i : Fin m,
      (Real.log (rowSum c mid i) - ((1 / 2 : ℝ) * Real.log (rowSum c lam₁ i) +
        (1 / 2 : ℝ) * Real.log (rowSum c lam₂ i))) = 0 := by
    have hge : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ Real.log (rowSum c mid i) - ((1 / 2 : ℝ) * Real.log (rowSum c lam₁ i) +
          (1 / 2 : ℝ) * Real.log (rowSum c lam₂ i)) := fun i _ => by
      rw [hmid_row]
      have := strictConcaveOn_log_Ioi.concaveOn.2 (hpos₁ i) (hpos₂ i)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      dsimp only [smul_eq_mul] at this
      linarith
    have hle0 : ∑ i : Fin m,
        (Real.log (rowSum c mid i) - ((1 / 2 : ℝ) * Real.log (rowSum c lam₁ i) +
          (1 / 2 : ℝ) * Real.log (rowSum c lam₂ i))) ≤ 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change obj c mid - ((1 / 2 : ℝ) * obj c lam₁ + (1 / 2 : ℝ) * obj c lam₂) ≤ 0
      linarith
    exact le_antisymm hle0 (Finset.sum_nonneg hge)
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ Real.log (rowSum c mid i) - ((1 / 2 : ℝ) * Real.log (rowSum c lam₁ i) +
        (1 / 2 : ℝ) * Real.log (rowSum c lam₂ i)) := fun i _ => by
    rw [hmid_row]
    have := strictConcaveOn_log_Ioi.concaveOn.2 (hpos₁ i) (hpos₂ i)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at this
    linarith
  funext i
  by_contra hne
  have hstr := strictConcaveOn_log_Ioi.2 (hpos₁ i) (hpos₂ i) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq i (Finset.mem_univ i)
  rw [hmid_row] at h0
  dsimp only [smul_eq_mul] at hstr
  linarith

private lemma klDiv_nonneg_of_pos {n : ℕ} (p q : Fin n → ℝ)
    (hp : p ∈ simplex n) (hq : q ∈ simplex n) (hq_pos : ∀ k, 0 < p k → 0 < q k) :
    0 ≤ klDiv p q := by
  have hterm : ∀ k : Fin n, p k - q k ≤ p k * Real.log (p k / q k) := by
    intro k
    rcases eq_or_lt_of_le (hp.1 k) with hp0 | hpp
    · rw [← hp0]; simp [hq.1 k]
    · have hqp : 0 < q k := hq_pos k hpp
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqp hpp)
      have hneg : Real.log (p k / q k) = -Real.log (q k / p k) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg]
      have hmul : p k * (1 - q k / p k) = p k - q k := by field_simp [hpp.ne']
      nlinarith
  calc (0 : ℝ) = ∑ k : Fin n, p k - ∑ k : Fin n, q k := by rw [hp.2, hq.2, sub_self]
    _ = ∑ k : Fin n, (p k - q k) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ k : Fin n, p k * Real.log (p k / q k) := Finset.sum_le_sum fun k _ => hterm k

private lemma coverStep_props {m n : ℕ} (c : Fin m → Fin n → ℝ) (hm : 1 ≤ m)
    (hnn : ∀ i k, 0 ≤ c i k) (lam : Fin n → ℝ) (hlam : lam ∈ simplex n)
    (hpos : ∀ i, 0 < rowSum c lam i) :
    coverStep c lam ∈ simplex n ∧
    (∀ i, 0 < rowSum c (coverStep c lam) i) ∧
    obj c lam ≤ obj c (coverStep c lam) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnn_step : ∀ k, 0 ≤ coverStep c lam k := fun k => by
    dsimp only [coverStep]
    exact mul_nonneg (div_nonneg (hlam.1 k) hm_pos.le)
      (Finset.sum_nonneg fun i _ => div_nonneg (hnn i k) (hpos i).le)
  have hsum_step : ∑ k, coverStep c lam k = 1 := by
    calc ∑ k : Fin n, coverStep c lam k
        = (1 / (m : ℝ)) * ∑ k : Fin n, ∑ i : Fin m, lam k * c i k / rowSum c lam i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [coverStep]; rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (1 / (m : ℝ)) * ∑ i : Fin m, ∑ k : Fin n, lam k * c i k / rowSum c lam i := by
          rw [Finset.sum_comm]
      _ = (1 / (m : ℝ)) * ∑ i : Fin m, rowSum c lam i / rowSum c lam i := by
          congr 1; exact Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm
      _ = (1 / (m : ℝ)) * ∑ _i : Fin m, (1 : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun i _ => div_self (hpos i).ne'
      _ = 1 := by simp [hm_pos.ne']
  have hstep_s : coverStep c lam ∈ simplex n := ⟨hnn_step, hsum_step⟩
  have hstep_p : ∀ i, 0 < rowSum c (coverStep c lam) i := by
    intro i
    have hex : ∃ k : Fin n, 0 < lam k * c i k := by
      by_contra hall; push Not at hall
      have : rowSum c lam i ≤ 0 := Finset.sum_nonpos fun k _ => hall k
      linarith [hpos i]
    obtain ⟨k0, hk0⟩ := hex
    have hlam0 : 0 < lam k0 := by nlinarith [hlam.1 k0, hnn i k0]
    have hc0 : 0 < c i k0 := by nlinarith [hlam.1 k0, hnn i k0]
    have hsum_i_pos : 0 < ∑ j : Fin m, c j k0 / rowSum c lam j :=
      lt_of_lt_of_le (div_pos hc0 (hpos i))
        (Finset.single_le_sum (fun j _ => div_nonneg (hnn j k0) (hpos j).le) (Finset.mem_univ i))
    have hstep0 : 0 < coverStep c lam k0 :=
      mul_pos (div_pos hlam0 hm_pos) hsum_i_pos
    exact lt_of_lt_of_le (mul_pos hstep0 hc0)
      (Finset.single_le_sum (fun k _ => mul_nonneg (hnn_step k) (hnn i k)) (Finset.mem_univ k0))
  -- Monotone ascent via Jensen's inequality on each row i
  have hrow_ge : ∀ i : Fin m,
      ∑ k : Fin n, (lam k * c i k / rowSum c lam i) * Real.log (coverStep c lam k / lam k) ≤
        Real.log (rowSum c (coverStep c lam) i / rowSum c lam i) := by
    intro i
    let S : Finset (Fin n) := Finset.univ.filter fun k => 0 < lam k ∧ 0 < c i k
    let q : Fin n → ℝ := fun k => lam k * c i k / rowSum c lam i
    have hq_nn : ∀ k ∈ S, 0 ≤ q k := fun k _ =>
      div_nonneg (mul_nonneg (hlam.1 k) (hnn i k)) (hpos i).le
    have hq_sum : ∑ k ∈ S, q k = 1 := by
      have heq : ∑ k ∈ S, q k = ∑ k : Fin n, q k := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hk
        rcases hk with h1 | h2
        · have : lam k = 0 := le_antisymm h1 (hlam.1 k); simp [q, this]
        · have : c i k = 0 := le_antisymm h2 (hnn i k); simp [q, this]
      rw [heq]; dsimp only [q]; rw [← Finset.sum_div]; exact div_self (hpos i).ne'
    have hratio_pos : ∀ k ∈ S, 0 < coverStep c lam k / lam k := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨hlk, hck⟩
      have hsi : 0 < ∑ j : Fin m, c j k / rowSum c lam j :=
        lt_of_lt_of_le (div_pos hck (hpos i))
          (Finset.single_le_sum (fun j _ => div_nonneg (hnn j k) (hpos j).le) (Finset.mem_univ i))
      exact div_pos (mul_pos (div_pos hlk hm_pos) hsi) hlk
    have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      hq_nn hq_sum (fun k hk => hratio_pos k hk)
    have hLHS : ∑ k : Fin n, q k * Real.log (coverStep c lam k / lam k) =
        ∑ k ∈ S, q k * Real.log (coverStep c lam k / lam k) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hk
      rcases hk with h1 | h2
      · have : lam k = 0 := le_antisymm h1 (hlam.1 k); simp [q, this]
      · have : c i k = 0 := le_antisymm h2 (hnn i k); simp [q, this]
    have hRHS : ∑ k ∈ S, q k • (coverStep c lam k / lam k) =
        rowSum c (coverStep c lam) i / rowSum c lam i := by
      have heq : ∑ k ∈ S, q k * (coverStep c lam k / lam k) =
          ∑ k : Fin n, q k * (coverStep c lam k / lam k) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hk
        rcases hk with h1 | h2
        · have : lam k = 0 := le_antisymm h1 (hlam.1 k); simp [q, this]
        · have : c i k = 0 := le_antisymm h2 (hnn i k); simp [q, this]
      rw [show (∑ k ∈ S, q k • (coverStep c lam k / lam k)) =
          ∑ k ∈ S, q k * (coverStep c lam k / lam k) from rfl, heq]
      have hterm : ∀ k : Fin n, q k * (coverStep c lam k / lam k) =
          coverStep c lam k * c i k / rowSum c lam i := by
        intro k
        rcases eq_or_lt_of_le (hlam.1 k) with h0 | hlk
        · simp [q, coverStep, ← h0]
        · dsimp only [q]; field_simp [hlk.ne', (hpos i).ne']
      rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div]; rfl
    rw [hLHS, ← hRHS]
    simpa [smul_eq_mul] using hjensen
  have hdiff : (m : ℝ) * klDiv (coverStep c lam) lam ≤ obj c (coverStep c lam) - obj c lam := by
    calc (m : ℝ) * klDiv (coverStep c lam) lam
        = ∑ k : Fin n, ((m : ℝ) * coverStep c lam k) * Real.log (coverStep c lam k / lam k) := by
          rw [klDiv, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin n, (∑ i : Fin m, lam k * c i k / rowSum c lam i) *
            Real.log (coverStep c lam k / lam k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; dsimp only [coverStep]; rw [Finset.mul_sum, Finset.mul_sum]
          field_simp [hm_pos.ne']
      _ = ∑ k : Fin n, ∑ i : Fin m,
            (lam k * c i k / rowSum c lam i) * Real.log (coverStep c lam k / lam k) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ i : Fin m, ∑ k : Fin n,
            (lam k * c i k / rowSum c lam i) * Real.log (coverStep c lam k / lam k) :=
          Finset.sum_comm
      _ ≤ ∑ i : Fin m, Real.log (rowSum c (coverStep c lam) i / rowSum c lam i) :=
          Finset.sum_le_sum fun i _ => hrow_ge i
      _ = obj c (coverStep c lam) - obj c lam := by
          unfold obj; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => Real.log_div (hstep_p i).ne' (hpos i).ne'
  have hkl_nn : 0 ≤ klDiv (coverStep c lam) lam :=
    klDiv_nonneg_of_pos _ _ hstep_s hlam fun k hk => by
      by_contra hnp; push Not at hnp
      have : lam k = 0 := le_antisymm hnp (hlam.1 k)
      simp [coverStep, this] at hk
  exact ⟨hstep_s, hstep_p, by nlinarith⟩

private lemma cover_kl_decrease {m n : ℕ} (c : Fin m → Fin n → ℝ) (hm : 1 ≤ m)
    (hnn : ∀ i k, 0 ≤ c i k) (lamStar lam : Fin n → ℝ)
    (hls : lamStar ∈ simplex n) (_hl : lam ∈ simplex n)
    (hls_p : ∀ i, 0 < rowSum c lamStar i) (hl_p : ∀ i, 0 < rowSum c lam i)
    (hls_opt : ∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lamStar)
    (hl_supp : ∀ k, 0 < lamStar k → 0 < lam k) :
    (∀ k, 0 < lamStar k → 0 < coverStep c lam k) ∧
    obj c lamStar - obj c lam ≤
      (m : ℝ) * (klDiv lamStar lam - klDiv lamStar (coverStep c lam)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkkt_eq := kkt_eq_of_pos c hm hnn lamStar hls hls_p hls_opt
  have hstep_pos : ∀ k, 0 < lamStar k → 0 < coverStep c lam k := by
    intro k hk
    have hsum_eq := hkkt_eq k hk
    have hex : ∃ i : Fin m, 0 < c i k := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin m, c i k / rowSum c lamStar i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [le_antisymm (hall i) (hnn i k), zero_div]
      linarith
    obtain ⟨i0, hi0⟩ := hex
    have hsum_p : 0 < ∑ i : Fin m, c i k / rowSum c lam i :=
      lt_of_lt_of_le (div_pos hi0 (hl_p i0))
        (Finset.single_le_sum (fun i _ => div_nonneg (hnn i k) (hl_p i).le) (Finset.mem_univ i0))
    exact mul_pos (div_pos (hl_supp k hk) hm_pos) hsum_p
  refine ⟨hstep_pos, ?_⟩
  have hkl_diff : klDiv lamStar lam - klDiv lamStar (coverStep c lam) =
      ∑ k : Fin n, lamStar k * Real.log (coverStep c lam k / lam k) := by
    unfold klDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_lt_of_le (hls.1 k) with h0 | hkp
    · simp [← h0]
    · have hlp := hl_supp k hkp
      have hsp := hstep_pos k hkp
      rw [← mul_sub, ← Real.log_div (div_pos hkp hlp).ne' (div_pos hkp hsp).ne']
      congr 2; field_simp [hkp.ne', hlp.ne', hsp.ne']
  have hjensen_k : ∀ k : Fin n, 0 < lamStar k →
      (1 / (m : ℝ)) * ∑ i : Fin m, (c i k / rowSum c lamStar i) *
        Real.log (rowSum c lamStar i / rowSum c lam i) ≤
      Real.log (coverStep c lam k / lam k) := by
    intro k hk
    let w : Fin m → ℝ := fun i => c i k / ((m : ℝ) * rowSum c lamStar i)
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i := fun i _ =>
      div_nonneg (hnn i k) (mul_pos hm_pos (hls_p i)).le
    have hw_sum : ∑ i : Fin m, w i = 1 := by
      have h := hkkt_eq k hk
      calc ∑ i : Fin m, w i = (1 / (m : ℝ)) * ∑ i : Fin m, c i k / rowSum c lamStar i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [w]; ring
        _ = (1 / (m : ℝ)) * (m : ℝ) := by rw [h]
        _ = 1 := by field_simp [hm_pos.ne']
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      hw_nn hw_sum (fun i _ => div_pos (hls_p i) (hl_p i))
    have hRHS : ∑ i : Fin m, w i • (rowSum c lamStar i / rowSum c lam i) =
        coverStep c lam k / lam k := by
      have hlk := hl_supp k hk
      dsimp only [coverStep, w, smul_eq_mul]
      rw [show lam k / (m : ℝ) * (∑ i : Fin m, c i k / rowSum c lam i) / lam k =
          (1 / (m : ℝ)) * ∑ i : Fin m, c i k / rowSum c lam i by field_simp [hlk.ne', hm_pos.ne']]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp [hm_pos.ne', (hls_p i).ne', (hl_p i).ne']
    rw [hRHS] at hj
    calc (1 / (m : ℝ)) * ∑ i : Fin m, (c i k / rowSum c lamStar i) *
            Real.log (rowSum c lamStar i / rowSum c lam i)
        = ∑ i : Fin m, w i • Real.log (rowSum c lamStar i / rowSum c lam i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [w, smul_eq_mul]; ring
      _ ≤ Real.log (coverStep c lam k / lam k) := hj
  rw [hkl_diff, Finset.mul_sum]
  calc obj c lamStar - obj c lam
      = ∑ i : Fin m, Real.log (rowSum c lamStar i / rowSum c lam i) := by
        unfold obj; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (Real.log_div (hls_p i).ne' (hl_p i).ne').symm
    _ = ∑ i : Fin m, (∑ k : Fin n, lamStar k * c i k / rowSum c lamStar i) *
          Real.log (rowSum c lamStar i / rowSum c lam i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_div]; change _ = (rowSum c lamStar i / rowSum c lamStar i) * _
        rw [div_self (hls_p i).ne', one_mul]
    _ = ∑ k : Fin n, ∑ i : Fin m,
          lamStar k * (c i k / rowSum c lamStar i) *
            Real.log (rowSum c lamStar i / rowSum c lam i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ k : Fin n, (m : ℝ) * (lamStar k * Real.log (coverStep c lam k / lam k)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rcases eq_or_lt_of_le (hls.1 k) with h0 | hkp
        · simp [← h0]
        · have h := hjensen_k k hkp
          have hmul : ∑ i : Fin m, (c i k / rowSum c lamStar i) *
              Real.log (rowSum c lamStar i / rowSum c lam i) ≤
              (m : ℝ) * Real.log (coverStep c lam k / lam k) := by
            have := mul_le_mul_of_nonneg_left h hm_pos.le
            have hcancel : (m : ℝ) * ((1 / (m : ℝ)) *
                ∑ i : Fin m, (c i k / rowSum c lamStar i) *
                  Real.log (rowSum c lamStar i / rowSum c lam i)) =
                ∑ i : Fin m, (c i k / rowSum c lamStar i) *
                  Real.log (rowSum c lamStar i / rowSum c lam i) := by field_simp [hm_pos.ne']
            linarith
          calc ∑ i : Fin m, lamStar k * (c i k / rowSum c lamStar i) *
                  Real.log (rowSum c lamStar i / rowSum c lam i)
              = lamStar k * ∑ i : Fin m, (c i k / rowSum c lamStar i) *
                  Real.log (rowSum c lamStar i / rowSum c lam i) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            _ ≤ lamStar k * ((m : ℝ) * Real.log (coverStep c lam k / lam k)) :=
                mul_le_mul_of_nonneg_left hmul hkp.le
            _ = (m : ℝ) * (lamStar k * Real.log (coverStep c lam k / lam k)) := by ring

private lemma cover_rate_and_tendsto {m n : ℕ} (c : Fin m → Fin n → ℝ) (hm : 1 ≤ m)
    (hnn : ∀ i k, 0 ≤ c i k) (lamStar lam₀ : Fin n → ℝ)
    (hls : lamStar ∈ simplex n) (hl0 : lam₀ ∈ simplex n)
    (hls_p : ∀ i, 0 < rowSum c lamStar i)
    (hls_opt : ∀ μ ∈ simplex n, (∀ i, 0 < rowSum c μ i) → obj c μ ≤ obj c lamStar)
    (hl0_pos : ∀ k, 0 < lam₀ k) (hrow : ∀ i, ∃ k, 0 < c i k) :
    (∀ T : ℕ,
      obj c lamStar - obj c ((coverStep c)^[T] lam₀) ≤
        (m : ℝ) * klDiv lamStar lam₀ / ((T : ℝ) + 1)) ∧
    Filter.Tendsto (fun T : ℕ => obj c ((coverStep c)^[T] lam₀))
      Filter.atTop (nhds (obj c lamStar)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let it : ℕ → Fin n → ℝ := fun t => (coverStep c)^[t] lam₀
  have hinv : ∀ t : ℕ,
      it t ∈ simplex n ∧ (∀ i, 0 < rowSum c (it t) i) ∧ (∀ k, 0 < lamStar k → 0 < it t k) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hl0, fun i => ?_, fun k _ => hl0_pos k⟩
      obtain ⟨k0, hk0⟩ := hrow i
      exact lt_of_lt_of_le (mul_pos (hl0_pos k0) hk0)
        (Finset.single_le_sum (fun k _ => mul_nonneg (hl0.1 k) (hnn i k)) (Finset.mem_univ k0))
    | succ t ih =>
      have hpr := coverStep_props c hm hnn (it t) ih.1 ih.2.1
      have hdec := cover_kl_decrease c hm hnn lamStar (it t) hls ih.1 hls_p ih.2.1 hls_opt ih.2.2
      have hsucc : it (t + 1) = coverStep c (it t) :=
        Function.iterate_succ_apply' (coverStep c) t lam₀
      rw [hsucc]
      exact ⟨hpr.1, hpr.2.1, hdec.1⟩
  have hmono : ∀ t : ℕ, obj c (it t) ≤ obj c (it (t + 1)) := fun t => by
    have hsucc : it (t + 1) = coverStep c (it t) :=
      Function.iterate_succ_apply' (coverStep c) t lam₀
    rw [hsucc]
    exact (coverStep_props c hm hnn (it t) (hinv t).1 (hinv t).2.1).2.2
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → obj c (it a) ≤ obj c (it b) := by
    intro a b hab
    induction hdiff : b - a generalizing b with
    | zero =>
      have : b = a := by omega
      subst this; exact le_rfl
    | succ k ih =>
      have hb_eq : b = (b - 1) + 1 := by omega
      rw [hb_eq]
      exact (ih (by omega) (by omega)).trans (hmono (b - 1))
  have hrate : ∀ T : ℕ,
      obj c lamStar - obj c (it T) ≤ (m : ℝ) * klDiv lamStar lam₀ / ((T : ℝ) + 1) := by
    intro T
    have htele : ∑ t ∈ Finset.range (T + 1), (obj c lamStar - obj c (it t)) ≤
        (m : ℝ) * (klDiv lamStar (it 0) - klDiv lamStar (it (T + 1))) := by
      calc ∑ t ∈ Finset.range (T + 1), (obj c lamStar - obj c (it t))
          ≤ ∑ t ∈ Finset.range (T + 1),
              (m : ℝ) * (klDiv lamStar (it t) - klDiv lamStar (it (t + 1))) :=
            Finset.sum_le_sum fun t _ => by
              have hsucc : it (t + 1) = coverStep c (it t) :=
                Function.iterate_succ_apply' (coverStep c) t lam₀
              rw [hsucc]
              exact (cover_kl_decrease c hm hnn lamStar (it t) hls (hinv t).1 hls_p (hinv t).2.1
                hls_opt (hinv t).2.2).2
        _ = (m : ℝ) * ∑ t ∈ Finset.range (T + 1),
              (klDiv lamStar (it t) - klDiv lamStar (it (t + 1))) := (Finset.mul_sum _ _ _).symm
        _ = (m : ℝ) * (klDiv lamStar (it 0) - klDiv lamStar (it (T + 1))) := by
            congr 1
            have := Finset.sum_range_sub' (fun t => klDiv lamStar (it t)) (T + 1)
            simpa using this
    have hkl_nn : 0 ≤ klDiv lamStar (it (T + 1)) :=
      klDiv_nonneg_of_pos lamStar (it (T + 1)) hls (hinv (T + 1)).1 (hinv (T + 1)).2.2
    have hsum_lo : ((T : ℝ) + 1) * (obj c lamStar - obj c (it T)) ≤
        ∑ t ∈ Finset.range (T + 1), (obj c lamStar - obj c (it t)) := by
      calc ((T : ℝ) + 1) * (obj c lamStar - obj c (it T))
          = ∑ _t ∈ Finset.range (T + 1), (obj c lamStar - obj c (it T)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ t ∈ Finset.range (T + 1), (obj c lamStar - obj c (it t)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hle : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            linarith [hmono_le hle]
    have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hT_pos]
    have h0eq : it 0 = lam₀ := rfl
    rw [h0eq] at htele
    have hkl_m : 0 ≤ (m : ℝ) * klDiv lamStar (it (T + 1)) := mul_nonneg hm_pos.le hkl_nn
    linarith [mul_comm (obj c lamStar - obj c (it T)) ((T : ℝ) + 1)]
  refine ⟨hrate, ?_⟩
  have hlo : ∀ T : ℕ, obj c lamStar - (m : ℝ) * klDiv lamStar lam₀ / ((T : ℝ) + 1) ≤ obj c (it T) :=
    fun T => by linarith [hrate T]
  have hhi : ∀ T : ℕ, obj c (it T) ≤ obj c lamStar :=
    fun T => hls_opt (it T) (hinv T).1 (hinv T).2.1
  have hlim_lo : Filter.Tendsto
      (fun T : ℕ => obj c lamStar - (m : ℝ) * klDiv lamStar lam₀ / ((T : ℝ) + 1))
      Filter.atTop (nhds (obj c lamStar)) := by
    have h1 : Filter.Tendsto (fun T : ℕ => 1 / ((T : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Filter.Tendsto
        (fun T : ℕ => (m : ℝ) * klDiv lamStar lam₀ * (1 / ((T : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      simpa using h1.const_mul ((m : ℝ) * klDiv lamStar lam₀)
    have h3 := tendsto_const_nhds (x := obj c lamStar) |>.sub h2
    refine (by simpa using h3 : Filter.Tendsto _ _ _).congr fun T => ?_
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds hlo hhi

private lemma amgm_upper {m n : ℕ} (c : Fin m → Fin n → ℝ) (hm : 1 ≤ m)
    (_hnn : ∀ i k, 0 ≤ c i k) (lam : Fin n → ℝ) (hlam : lam ∈ simplex n)
    (hpos : ∀ i, 0 < rowSum c lam i)
    (hM : (Finset.univ : Finset (Fin n)).Nonempty) :
    let Cmax := Finset.univ.sup' hM fun k => ∑ i, c i k
    obj c lam ≤ (m : ℝ) * Real.log (Cmax / (m : ℝ)) ∧
    Real.exp (obj c lam) ≤ (Cmax / (m : ℝ)) ^ m := by
  intro Cmax
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum_le : ∑ i : Fin m, rowSum c lam i ≤ Cmax := by
    calc ∑ i : Fin m, rowSum c lam i
        = ∑ k : Fin n, lam k * ∑ i : Fin m, c i k := by
          unfold rowSum; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k : Fin n, lam k * Cmax :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ∑ i, c i k) (Finset.mem_univ k))
              (hlam.1 k)
      _ = (∑ k : Fin n, lam k) * Cmax := (Finset.sum_mul _ _ _).symm
      _ = Cmax := by rw [hlam.2, one_mul]
  have hC_pos : 0 < Cmax :=
    lt_of_lt_of_le (Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩) hsum_le
  have hCm_pos : 0 < Cmax / (m : ℝ) := div_pos hC_pos hm_pos
  have hobj_le : obj c lam ≤ (m : ℝ) * Real.log (Cmax / (m : ℝ)) := by
    have hdiff : obj c lam - (m : ℝ) * Real.log (Cmax / (m : ℝ)) ≤
        ∑ i : Fin m, (rowSum c lam i / (Cmax / (m : ℝ)) - 1) := by
      calc obj c lam - (m : ℝ) * Real.log (Cmax / (m : ℝ))
          = ∑ i : Fin m, (Real.log (rowSum c lam i) - Real.log (Cmax / (m : ℝ))) := by
            unfold obj; rw [Finset.sum_sub_distrib]; simp
        _ = ∑ i : Fin m, Real.log (rowSum c lam i / (Cmax / (m : ℝ))) :=
            Finset.sum_congr rfl fun i _ => (Real.log_div (hpos i).ne' hCm_pos.ne').symm
        _ ≤ ∑ i : Fin m, (rowSum c lam i / (Cmax / (m : ℝ)) - 1) :=
            Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (div_pos (hpos i) hCm_pos)
    have hsimp : ∑ i : Fin m, (rowSum c lam i / (Cmax / (m : ℝ)) - 1) =
        (∑ i : Fin m, rowSum c lam i) / (Cmax / (m : ℝ)) - (m : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]; simp
    have hrat : (∑ i : Fin m, rowSum c lam i) / (Cmax / (m : ℝ)) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hCm_pos]
      have : (m : ℝ) * (Cmax / (m : ℝ)) = Cmax := by field_simp [hm_pos.ne']
      linarith
    linarith
  refine ⟨hobj_le, ?_⟩
  calc Real.exp (obj c lam)
      ≤ Real.exp ((m : ℝ) * Real.log (Cmax / (m : ℝ))) := Real.exp_le_exp.mpr hobj_le
    _ = (Real.exp (Real.log (Cmax / (m : ℝ)))) ^ m := Real.exp_nat_mul _ m
    _ = (Cmax / (m : ℝ)) ^ m := by rw [Real.exp_log hCm_pos]

private lemma parent_one_row :
    ∀ a b t : ℝ, 0 < a → a ≤ b → 0 ≤ t → t ≤ 1 →
      Real.log (t * a + (1 - t) * b) ≤ Real.log b := fun _ _ _ ha hab ht0 ht1 =>
  Real.log_le_log (by nlinarith) (by nlinarith)

end OMA.P_mo_205833_c2

theorem OMA.solution : type_of% @OMA.S_mo_205833_c2.main :=
  ⟨fun _ _ c hm hn hnn hrow =>
    ⟨OMA.P_mo_205833_c2.exists_maximizer c hm hn hnn hrow,
     fun lam hlam hpos => OMA.P_mo_205833_c2.kkt_iff c hm hnn lam hlam hpos,
     fun lam hlam hpos hopt => OMA.P_mo_205833_c2.kkt_eq_of_pos c hm hnn lam hlam hpos hopt,
     fun lam₁ _ lam₂ _ t hpos₁ hpos₂ ht0 ht1 =>
       OMA.P_mo_205833_c2.obj_concave c lam₁ lam₂ t hpos₁ hpos₂ ht0 ht1,
     fun lam₁ h1 lam₂ h2 hpos₁ hpos₂ hopt₁ hopt₂ =>
       OMA.P_mo_205833_c2.opt_rowSum_unique c lam₁ lam₂ h1 h2 hpos₁ hpos₂ hopt₁ hopt₂,
     fun lam hlam hpos => OMA.P_mo_205833_c2.coverStep_props c hm hnn lam hlam hpos,
     fun lamStar hls lam₀ hl0 hls_p hls_opt hl0_pos =>
       OMA.P_mo_205833_c2.cover_rate_and_tendsto c hm hnn lamStar lam₀ hls hl0 hls_p hls_opt hl0_pos hrow,
     fun lam hlam hpos hM => OMA.P_mo_205833_c2.amgm_upper c hm hnn lam hlam hpos hM⟩,
   OMA.P_mo_205833_c2.parent_one_row⟩
