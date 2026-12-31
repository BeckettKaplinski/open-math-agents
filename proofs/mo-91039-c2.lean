import OMAStatements.S_mo_91039_c2

open OMA.S_mo_91039_c2

namespace OMA.P_mo_91039_c2

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma rpow_two_binH (n : ℕ) (p : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) * binH p) = Real.exp ((n : ℝ) * Real.binEntropy p) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binH]
  congr 1
  have h2 : Real.log 2 ≠ 0 := log2_pos.ne'
  field_simp [h2]

lemma binEntropy_eq_neg (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

lemma binH_symm (p : ℝ) : binH (1 - p) = binH p := by
  rw [binH, binH, Real.binEntropy_one_sub]

lemma binH_zero : binH 0 = 0 := by simp [binH]

lemma rpow_neg_binH_eq_pow (n t : ℕ) (ht_pos : 0 < t) (ht_lt : t < n) :
    Real.exp (-((n : ℝ) * Real.binEntropy ((t : ℝ) / n))) =
      ((t : ℝ) / n) ^ t * (1 - (t : ℝ) / n) ^ (n - t) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_trans ht_pos ht_lt)
  have ht_rpos : (0 : ℝ) < t := by exact_mod_cast ht_pos
  have hnt_rpos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
    have : 0 < n - t := by omega
    exact_mod_cast this
  set p : ℝ := (t : ℝ) / n
  have hp_pos : 0 < p := div_pos ht_rpos hn_pos
  have h1p_eq : 1 - p = ((n - t : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub ht_lt.le]
    dsimp [p]
    field_simp [hn_pos.ne']
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; exact div_pos hnt_rpos hn_pos
  have hexp_arg : -((n : ℝ) * Real.binEntropy p) =
      (t : ℝ) * Real.log p + ((n - t : ℕ) : ℝ) * Real.log (1 - p) := by
    rw [binEntropy_eq_neg, Nat.cast_sub ht_lt.le]
    have hnp : (n : ℝ) * p = (t : ℝ) := by dsimp [p]; field_simp [hn_pos.ne']
    have hn1p : (n : ℝ) * (1 - p) = (n : ℝ) - (t : ℝ) := by
      rw [mul_sub, mul_one, hnp]
    calc -((n : ℝ) * -(p * Real.log p + (1 - p) * Real.log (1 - p)))
        = ((n : ℝ) * p) * Real.log p + ((n : ℝ) * (1 - p)) * Real.log (1 - p) := by ring
      _ = (t : ℝ) * Real.log p + ((n : ℝ) - (t : ℝ)) * Real.log (1 - p) := by rw [hnp, hn1p]
  rw [hexp_arg, Real.exp_add, mul_comm (t : ℝ), mul_comm ((n - t : ℕ) : ℝ),
    ← Real.rpow_def_of_pos hp_pos, ← Real.rpow_def_of_pos h1p_pos,
    Real.rpow_natCast, Real.rpow_natCast]

lemma single_choose_le_entropy (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binH ((k : ℝ) / n)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [binH_zero]
  by_cases hkn : k = n
  · subst hkn
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hdiv : (k : ℝ) / k = 1 := div_self hk_ne
    simp [hdiv, binH]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_lt : k < n := lt_of_le_of_ne hk hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_trans hk_pos hk_lt)
  set p : ℝ := (k : ℝ) / n
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hk_pos) hn_pos
  have h1p_pos : 0 < 1 - p := by
    have : p < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hk_lt)
    linarith
  have hterm_le : p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) ≤ 1 := by
    have hbinom : ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) = 1 := by
      rw [← add_pow, add_sub_cancel, one_pow]
    calc p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)
        ≤ ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) :=
          Finset.single_le_sum (f := fun i => p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ)) (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = 1 := hbinom
  rw [rpow_two_binH]
  have hpow := rpow_neg_binH_eq_pow n k hk_pos hk_lt
  rw [← hpow] at hterm_le
  have hexp_pos : 0 < Real.exp ((n : ℝ) * Real.binEntropy p) := Real.exp_pos _
  calc (n.choose k : ℝ)
      = Real.exp ((n : ℝ) * Real.binEntropy p) *
          (Real.exp (-((n : ℝ) * Real.binEntropy p)) * (n.choose k : ℝ)) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp ((n : ℝ) * Real.binEntropy p) * 1 :=
          mul_le_mul_of_nonneg_left hterm_le hexp_pos.le
    _ = Real.exp ((n : ℝ) * Real.binEntropy p) := mul_one _

lemma hamming_ball_entropy_bound (n t : ℕ) (ht : 2 * t ≤ n) :
    (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * binH ((t : ℝ) / n)) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [binH_zero]
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
  have ht_lt : t < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_trans ht_pos ht_lt)
  set p : ℝ := (t : ℝ) / n
  have hp_pos : 0 < p := div_pos (by exact_mod_cast ht_pos) hn_pos
  have hp_le_half : p ≤ 1 / 2 := by
    have h1 : (2 : ℝ) * t ≤ n := by exact_mod_cast ht
    dsimp [p]
    rw [div_le_iff₀ hn_pos]
    linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hp_le_1p : p ≤ 1 - p := by linarith
  have hsum_le :
      p ^ t * (1 - p) ^ (n - t) * (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) ≤ 1 := by
    rw [Finset.mul_sum]
    have hbinom : ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) = 1 := by
      rw [← add_pow, add_sub_cancel, one_pow]
    calc ∑ i ∈ Finset.range (t + 1), p ^ t * (1 - p) ^ (n - t) * (n.choose i : ℝ)
        ≤ ∑ i ∈ Finset.range (t + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ t := by have := Finset.mem_range.mp hi; omega
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : n - i = (n - t) + (t - i) := by omega
          have ht_eq : t = i + (t - i) := by omega
          calc p ^ t * (1 - p) ^ (n - t)
              = (p ^ i * p ^ (t - i)) * (1 - p) ^ (n - t) := by rw [← pow_add, ← ht_eq]
            _ ≤ (p ^ i * (1 - p) ^ (t - i)) * (1 - p) ^ (n - t) := by gcongr
            _ = p ^ i * (1 - p) ^ (n - i) := by
                rw [mul_assoc, mul_comm ((1 - p) ^ (t - i)), ← pow_add, ← hsub]
      _ ≤ ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro i hi
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
      _ = 1 := hbinom
  rw [rpow_two_binH]
  have hpow := rpow_neg_binH_eq_pow n t ht_pos ht_lt
  rw [← hpow] at hsum_le
  have hexp_pos : 0 < Real.exp ((n : ℝ) * Real.binEntropy p) := Real.exp_pos _
  calc ∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)
      = Real.exp ((n : ℝ) * Real.binEntropy p) *
          (Real.exp (-((n : ℝ) * Real.binEntropy p)) *
            ∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp ((n : ℝ) * Real.binEntropy p) * 1 :=
          mul_le_mul_of_nonneg_left hsum_le hexp_pos.le
    _ = Real.exp ((n : ℝ) * Real.binEntropy p) := mul_one _

lemma card_hamming_sphere {n : ℕ} (u : Fin n → Bool) (i : ℕ) :
    (Finset.univ.filter (fun v : Fin n → Bool => S_mo_91039_c2.hammingDist u v = i)).card =
      n.choose i := by
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun S j => xor (u j) (decide (j ∈ S))
      invFun := fun v => Finset.univ.filter (fun j => u j ≠ v j)
      left_inv := fun S => by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hu : u j <;> by_cases hj : j ∈ S <;> simp [hj]
      right_inv := fun v => by
        funext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hu : u j <;> cases hv : v j <;> simp }
  have hcard :
      (Finset.univ.filter (fun v : Fin n → Bool => S_mo_91039_c2.hammingDist u v = i)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard i).card := by
    refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
    · intro v hv
      have hv' : (Finset.univ.filter (fun j => u j ≠ v j)).card = i := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hv'⟩
    · intro v₁ _ v₂ _ h
      exact e.symm.injective h
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨e S, ?_, e.symm_apply_apply S⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (e.symm (e S)).card = i
      rw [e.symm_apply_apply, hS.2]
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

lemma card_hamming_ball {n : ℕ} (u : Fin n → Bool) (r : ℕ) :
    (Finset.univ.filter (fun v : Fin n → Bool => S_mo_91039_c2.hammingDist u v ≤ r)).card =
      ∑ i ∈ Finset.range (r + 1), n.choose i := by
  have hpart : Finset.univ.filter (fun v : Fin n → Bool => S_mo_91039_c2.hammingDist u v ≤ r) =
      (Finset.range (r + 1)).biUnion
        (fun i => Finset.univ.filter (fun v : Fin n → Bool => S_mo_91039_c2.hammingDist u v = i)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h; exact ⟨S_mo_91039_c2.hammingDist u v, by omega, rfl⟩
    · rintro ⟨i, hi, heq⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => card_hamming_sphere u i
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)

lemma gilbert_varshamov (n d : ℕ) (hd : 1 ≤ d) (h2d : 2 * (d - 1) ≤ n) :
    ∃ C : Finset (Fin n → Bool),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ S_mo_91039_c2.hammingDist u v) ∧
      (2 : ℝ) ^ ((n : ℝ) * (1 - binH (((d - 1 : ℕ) : ℝ) / n))) ≤ (C.card : ℝ) := by
  let P : Finset (Fin n → Bool) → Prop :=
    fun C => ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ S_mo_91039_c2.hammingDist u v
  let valid : Finset (Finset (Fin n → Bool)) := Finset.univ.filter P
  have hne : valid.Nonempty := ⟨∅, by simp [valid, P]⟩
  rcases Finset.exists_max_image valid Finset.card hne with ⟨C, hC_valid, hC_max⟩
  have hCP : P C := (Finset.mem_filter.mp hC_valid).2
  have hcover : (Finset.univ : Finset (Fin n → Bool)) ⊆
      C.biUnion (fun u => Finset.univ.filter (fun v => S_mo_91039_c2.hammingDist u v ≤ d - 1)) := by
    intro v _
    by_cases hv : v ∈ C
    · refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
      simp [S_mo_91039_c2.hammingDist]
    · by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and, not_le] at hnot
      have hins : insert v C ∈ valid := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haC <;>
        rcases Finset.mem_insert.mp hb with rfl | hbC
        · exact absurd rfl hab
        · have h := hnot b hbC
          have hsym : S_mo_91039_c2.hammingDist b a = S_mo_91039_c2.hammingDist a b := by
            simp only [S_mo_91039_c2.hammingDist]
            congr 1; ext i; simp [ne_comm]
          omega
        · have h := hnot a haC; omega
        · exact hCP a haC b hbC hab
      have hle := hC_max (insert v C) hins
      rw [Finset.card_insert_of_notMem hv] at hle
      omega
  have hcard_nat : 2 ^ n ≤ C.card * ∑ i ∈ Finset.range (d - 1 + 1), n.choose i := by
    have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := huniv.symm
      _ ≤ (C.biUnion (fun u => Finset.univ.filter
            (fun v => S_mo_91039_c2.hammingDist u v ≤ d - 1))).card :=
            Finset.card_le_card hcover
      _ ≤ ∑ u ∈ C, (Finset.univ.filter (fun v => S_mo_91039_c2.hammingDist u v ≤ d - 1)).card :=
            Finset.card_biUnion_le
      _ = ∑ _u ∈ C, ∑ i ∈ Finset.range (d - 1 + 1), n.choose i :=
            Finset.sum_congr rfl fun u _ => card_hamming_ball u (d - 1)
      _ = C.card * ∑ i ∈ Finset.range (d - 1 + 1), n.choose i := by simp
  have hball_le :
      (∑ i ∈ Finset.range (d - 1 + 1), (n.choose i : ℝ)) ≤
        (2 : ℝ) ^ ((n : ℝ) * binH (((d - 1 : ℕ) : ℝ) / n)) :=
    hamming_ball_entropy_bound n (d - 1) h2d
  have hcard_real : (2 : ℝ) ^ n ≤ (C.card : ℝ) *
      (2 : ℝ) ^ ((n : ℝ) * binH (((d - 1 : ℕ) : ℝ) / n)) := by
    have h1 : (2 : ℝ) ^ n ≤
        (C.card : ℝ) * ∑ i ∈ Finset.range (d - 1 + 1), (n.choose i : ℝ) := by
      exact_mod_cast hcard_nat
    exact le_trans h1 (mul_le_mul_of_nonneg_left hball_le (Nat.cast_nonneg _))
  refine ⟨C, hCP, ?_⟩
  have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * binH (((d - 1 : ℕ) : ℝ) / n)) := by positivity
  have hsplit : (2 : ℝ) ^ ((n : ℝ) * (1 - binH (((d - 1 : ℕ) : ℝ) / n))) *
      (2 : ℝ) ^ ((n : ℝ) * binH (((d - 1 : ℕ) : ℝ) / n)) = (2 : ℝ) ^ n := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
    congr 1; ring
  exact le_of_mul_le_mul_right (hsplit.symm ▸ hcard_real) hpos

lemma continuous_binEntropy' : Continuous Real.binEntropy := by
  have heq : Real.binEntropy =
      fun p : ℝ => -(p * Real.log p) + -((1 - p) * Real.log (1 - p)) := by
    funext p
    rw [binEntropy_eq_neg]; ring
  rw [heq]
  exact Real.continuous_mul_log.neg.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id) |>.neg)

lemma binH_quadratic_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    binH (1 / 2 - x) ≤ 1 - 2 * x ^ 2 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := log2_pos
  suffices h : Real.binEntropy (1 / 2 - x) ≤ Real.log 2 - 2 * x ^ 2 by
    rw [binH, div_le_iff₀ hlog2]
    calc Real.binEntropy (1 / 2 - x) ≤ Real.log 2 - 2 * x ^ 2 := h
      _ = (1 - 2 * x ^ 2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
  let g : ℝ → ℝ := fun t =>
    Real.log (1 / 2 + t) - Real.log (1 / 2 - t) - 4 * t
  have hg_deriv : ∀ t ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt g (16 * t ^ 2 / (1 - 4 * t ^ 2)) t := by
    intro t ht
    have hp : 0 < 1 / 2 + t := by linarith [ht.1]
    have hm : 0 < 1 / 2 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 / 2 + s)) (1 / (1 / 2 + t)) t :=
      ((Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id t).const_add (1 / 2))).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 / 2 - s)) (-(1 / (1 / 2 - t))) t :=
      ((Real.hasDerivAt_log hm.ne').comp t
        ((hasDerivAt_const t (1 / 2)).sub (hasDerivAt_id t))).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => 4 * s) 4 t :=
      ((hasDerivAt_id t).const_mul 4).congr_deriv (by ring)
    have hp_ne : 1 / 2 + t ≠ 0 := hp.ne'
    have hm_ne : 1 / 2 - t ≠ 0 := hm.ne'
    have hden_ne : 1 - 4 * t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact ((h1.sub h2).sub h3).congr_deriv (by
      have h2p : 1 + t * 2 ≠ 0 := by linarith
      have h2m : 1 - t * 2 ≠ 0 := by linarith
      rw [show (1 / 2 + t : ℝ) = (1 + t * 2) / 2 by ring,
          show (1 / 2 - t : ℝ) = (1 - t * 2) / 2 by ring,
          show (1 - 4 * t ^ 2 : ℝ) = (1 + t * 2) * (1 - t * 2) by ring]
      field_simp [h2p, h2m]
      ring)
  have hg_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), 0 ≤ g t := by
    intro t ht
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ico (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 / 2))
      · intro s hs
        exact (hg_deriv s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ico] at hs
        exact (hg_deriv s ⟨by linarith [hs.1], hs.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ico] at hs
        rw [(hg_deriv s ⟨by linarith [hs.1], hs.2⟩).deriv]
        have hden : 0 < 1 - 4 * s ^ 2 := by nlinarith [hs.1, hs.2]
        exact div_nonneg (by positivity) hden.le
    rw [← hg0]
    exact hmono ⟨le_rfl, by norm_num⟩ ht ht.1
  let f : ℝ → ℝ := fun t => Real.log 2 - 2 * t ^ 2 - Real.binEntropy (1 / 2 - t)
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (g t) t := by
    intro t ht
    have hm : 0 < 1 / 2 - t := by linarith [ht.2]
    have hp : 0 < 1 / 2 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => Real.log 2 - 2 * s ^ 2) (-4 * t) t :=
      ((hasDerivAt_const t (Real.log 2)).sub ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.binEntropy (1 / 2 - s))
        (Real.log (1 / 2 - t) - Real.log (1 / 2 + t)) t := by
      have hm_ne : 1 / 2 - t ≠ 0 := hm.ne'
      have hp_ne : 1 / 2 + t ≠ 0 := hp.ne'
      have ha : HasDerivAt (fun s : ℝ => (1 / 2 - s) * Real.log (1 / 2 - s))
          (-Real.log (1 / 2 - t) - 1) t := by
        have hs : HasDerivAt (fun s : ℝ => 1 / 2 - s) (-1) t :=
          ((hasDerivAt_const t (1 / 2)).sub (hasDerivAt_id t)).congr_deriv (by ring)
        have hl : HasDerivAt (fun s : ℝ => Real.log (1 / 2 - s)) (-(1 / (1 / 2 - t))) t :=
          ((Real.hasDerivAt_log hm_ne).comp t hs).congr_deriv (by ring)
        exact (hs.mul hl).congr_deriv (by rw [mul_neg, mul_one_div, div_self hm_ne]; ring)
      have hb : HasDerivAt (fun s : ℝ => (1 / 2 + s) * Real.log (1 / 2 + s))
          (Real.log (1 / 2 + t) + 1) t := by
        have hs : HasDerivAt (fun s : ℝ => 1 / 2 + s) 1 t := (hasDerivAt_id t).const_add (1 / 2)
        have hl : HasDerivAt (fun s : ℝ => Real.log (1 / 2 + s)) (1 / (1 / 2 + t)) t :=
          ((Real.hasDerivAt_log hp_ne).comp t hs).congr_deriv (by ring)
        exact (hs.mul hl).congr_deriv (by rw [one_mul, mul_one_div, div_self hp_ne])
      have heq : (fun s : ℝ => Real.binEntropy (1 / 2 - s)) =
          (fun s : ℝ => -((1 / 2 - s) * Real.log (1 / 2 - s) +
            (1 / 2 + s) * Real.log (1 / 2 + s))) := by
        funext s
        rw [binEntropy_eq_neg, show (1 : ℝ) - (1 / 2 - s) = 1 / 2 + s by ring]
      rw [heq]
      exact (ha.add hb).neg.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp [g]; ring)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.log 2 - 2 * t ^ 2) (Set.Icc 0 (1 / 2)) :=
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
    have h2 : ContinuousOn (fun t : ℝ => Real.binEntropy (1 / 2 - t)) (Set.Icc 0 (1 / 2)) :=
      (continuous_binEntropy'.comp (continuous_const.sub continuous_id)).continuousOn
    exact h1.sub h2
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hf_cont
    · intro s hs
      rw [interior_Icc] at hs
      exact (hf_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hf_deriv s hs).deriv]
      exact hg_nonneg s ⟨hs.1.le, hs.2⟩
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [sub_zero, binEntropy_eq_neg]
    norm_num
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  have hx_nonneg : 0 ≤ f x := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  dsimp [f] at hx_nonneg
  linarith

lemma binom_tail_bound (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ => δ ≤ |(i : ℝ) - (n : ℝ) / 2|),
      (n.choose i : ℝ)) ≤ 2 * (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hbig : (n : ℝ) / 2 < δ
  · have hempty :
        (Finset.range (n + 1)).filter (fun i : ℕ => δ ≤ |(i : ℝ) - (n : ℝ) / 2|) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
        not_le]
      intro hi
      have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hle : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
      rw [abs_lt]
      constructor <;> linarith
    rw [hempty, Finset.sum_empty]
    positivity
  push Not at hbig
  let t : ℕ := Nat.floor ((n : ℝ) / 2 - δ)
  have ht_le_real : (t : ℝ) ≤ (n : ℝ) / 2 - δ := Nat.floor_le (by linarith)
  have h2t : 2 * t ≤ n := by
    have : (2 * t : ℝ) ≤ n := by linarith
    exact_mod_cast this
  let L : Finset ℕ := (Finset.range (n + 1)).filter (fun i : ℕ => (i : ℝ) ≤ (n : ℝ) / 2 - δ)
  let R : Finset ℕ := (Finset.range (n + 1)).filter (fun i : ℕ => (n : ℝ) / 2 + δ ≤ (i : ℝ))
  have hsub : (Finset.range (n + 1)).filter (fun i : ℕ => δ ≤ |(i : ℝ) - (n : ℝ) / 2|) ⊆ L ∪ R := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_union]
    rcases le_abs.mp hi.2 with h1 | h2
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, by linarith⟩
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, by linarith⟩
  have hL_eq : L ⊆ Finset.range (t + 1) := by
    intro i hi
    have hle : (i : ℝ) ≤ (n : ℝ) / 2 - δ := (Finset.mem_filter.mp hi).2
    have hif : i ≤ t := Nat.le_floor hle
    exact Finset.mem_range.mpr (by omega)
  have hR_le_L : (∑ i ∈ R, (n.choose i : ℝ)) = ∑ i ∈ L, (n.choose i : ℝ) := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi'.1
      have hi_ge : (n : ℝ) / 2 + δ ≤ i := hi'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_sub (by omega : i ≤ n)]
      linarith
    · intro a ha b hb hab
      have ha_lt : a < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb_lt : b < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hj_lt : j < n + 1 := Finset.mem_range.mp hj'.1
      have hj_le : (j : ℝ) ≤ (n : ℝ) / 2 - δ := hj'.2
      refine ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [Nat.cast_sub (by omega : j ≤ n)]
      linarith
    · intro i hi
      have hi_lt : i < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [Nat.choose_symm (by omega : i ≤ n)]
  have hsum_L : (∑ i ∈ L, (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
    have h1 : (∑ i ∈ L, (n.choose i : ℝ)) ≤ ∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hL_eq (fun _ _ _ => by positivity)
    have h2 := hamming_ball_entropy_bound n t h2t
    let x : ℝ := 1 / 2 - (t : ℝ) / n
    have hx_ge : δ / n ≤ x := by
      dsimp [x]
      rw [div_le_iff₀ hn_pos]
      have : (n : ℝ) * (1 / 2 - (t : ℝ) / n) = (n : ℝ) / 2 - t := by field_simp [hn_pos.ne']
      linarith
    have hx0 : 0 ≤ x := le_trans (div_nonneg hδ hn_pos.le) hx_ge
    have hx1 : x ≤ 1 / 2 := by
      dsimp [x]
      have : 0 ≤ (t : ℝ) / n := by positivity
      linarith
    have hH := binH_quadratic_bound x hx0 hx1
    have h3 : (2 : ℝ) ^ ((n : ℝ) * binH ((t : ℝ) / n)) ≤
        (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
      rw [show (t : ℝ) / n = 1 / 2 - x by dsimp [x]; ring]
      rw [rpow_two_binH]
      have hlog : (n : ℝ) * Real.binEntropy (1 / 2 - x) ≤
          (n : ℝ) * Real.log 2 - 2 * δ ^ 2 / (n : ℝ) := by
        have hbin : Real.binEntropy (1 / 2 - x) ≤ Real.log 2 - 2 * x ^ 2 := by
          rw [binH, div_le_iff₀ log2_pos] at hH
          have heq : (1 - 2 * x ^ 2 / Real.log 2) * Real.log 2 = Real.log 2 - 2 * x ^ 2 := by
            field_simp [log2_pos.ne']
          linarith
        have hx2 : (δ / n) ^ 2 ≤ x ^ 2 := by nlinarith [div_nonneg hδ hn_pos.le]
        have hnx : 2 * δ ^ 2 / (n : ℝ) ≤ 2 * (n : ℝ) * x ^ 2 := by
          calc 2 * δ ^ 2 / (n : ℝ) = 2 * (n : ℝ) * (δ / n) ^ 2 := by field_simp [hn_pos.ne']
            _ ≤ 2 * (n : ℝ) * x ^ 2 := by gcongr
        nlinarith
      calc Real.exp ((n : ℝ) * Real.binEntropy (1 / 2 - x))
          ≤ Real.exp ((n : ℝ) * Real.log 2 - 2 * δ ^ 2 / (n : ℝ)) := Real.exp_le_exp.mpr hlog
        _ = Real.exp ((n : ℝ) * Real.log 2) * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
    exact le_trans h1 (le_trans h2 h3)
  calc ∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ => δ ≤ |(i : ℝ) - (n : ℝ) / 2|),
        (n.choose i : ℝ)
      ≤ ∑ i ∈ L ∪ R, (n.choose i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ i ∈ L, (n.choose i : ℝ)) + (∑ i ∈ R, (n.choose i : ℝ)) := by
          have hui := Finset.sum_union_inter (s₁ := L) (s₂ := R) (f := fun i : ℕ => (n.choose i : ℝ))
          have hi_nn : 0 ≤ ∑ i ∈ L ∩ R, (n.choose i : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
          linarith
    _ = 2 * ∑ i ∈ L, (n.choose i : ℝ) := by rw [hR_le_L]; ring
    _ ≤ 2 * ((2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ))) := by linarith
    _ = 2 * (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by ring

lemma binom_concentration (ω : ℕ → ℝ) (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ =>
        (∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ => |(i : ℝ) - (n : ℝ) / 2| < ω n * Real.sqrt n),
          (n.choose i : ℝ)) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun n : ℕ => 1 - 2 * Real.exp (-2 * (ω n) ^ 2))
      Filter.atTop (nhds 1) := by
    have hsq : Filter.Tendsto (fun n => -2 * (ω n) ^ 2) Filter.atTop Filter.atBot := by
      have hpos : Filter.Tendsto (fun n => (ω n) ^ 2) Filter.atTop Filter.atTop := by
        simpa [pow_two] using hω.atTop_mul_atTop₀ hω
      exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) hpos
    have hexp : Filter.Tendsto (fun n => Real.exp (-2 * (ω n) ^ 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa using tendsto_const_nhds.sub (hexp.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hω.eventually_ge_atTop 0] with n hn hωn
    have hδ : 0 ≤ ω n * Real.sqrt n := mul_nonneg hωn (Real.sqrt_nonneg _)
    have htot : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
      have := Nat.sum_range_choose n
      exact_mod_cast this
    have hfilt_eq :
        (Finset.range (n + 1)).filter
          (fun i : ℕ => ¬ |(i : ℝ) - (n : ℝ) / 2| < ω n * Real.sqrt n) =
        (Finset.range (n + 1)).filter
          (fun i : ℕ => ω n * Real.sqrt n ≤ |(i : ℝ) - (n : ℝ) / 2|) := by
      refine Finset.filter_congr fun i _ => not_lt
    have hsplit :
        (∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ => |(i : ℝ) - (n : ℝ) / 2| < ω n * Real.sqrt n), (n.choose i : ℝ)) +
        (∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ => ω n * Real.sqrt n ≤ |(i : ℝ) - (n : ℝ) / 2|), (n.choose i : ℝ)) =
        (2 : ℝ) ^ n := by
      rw [← hfilt_eq, Finset.sum_filter_add_sum_filter_not, htot]
    have htail := binom_tail_bound n hn (ω n * Real.sqrt n) hδ
    have harg : -2 * (ω n * Real.sqrt n) ^ 2 / (n : ℝ) = -2 * (ω n) ^ 2 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rw [harg] at htail
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ h2pos]
    linarith
  · filter_upwards with n
    have htot : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
      have := Nat.sum_range_choose n
      exact_mod_cast this
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_one h2pos, ← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)

lemma card_edgePair (n : ℕ) : Fintype.card (EdgePair n) = n.choose 2 := by
  have h1 : (Finset.univ : Finset (EdgePair n)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩
    · intro p _ q _ hs
      have h1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := by rw [← hs]; simp
      have h2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := by rw [← hs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Subtype.ext; apply Prod.ext
      · rcases h1 with h1 | h1
        · exact h1
        · rcases h2 with h2 | h2
          · exact absurd (lt_trans p.2 (h2 ▸ h1 ▸ q.2)) (lt_irrefl _)
          · exact absurd (h1.trans h2.symm) p.2.ne
      · rcases h2 with h2 | h2
        · rcases h1 with h1 | h1
          · exact absurd (h1.trans h2.symm) p.2.ne
          · exact absurd (lt_trans p.2 (h2 ▸ h1 ▸ q.2)) (lt_irrefl _)
        · exact h2
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      rcases Finset.card_eq_two.mp hS.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  rw [← Finset.card_univ, h1, Finset.card_powersetCard, Finset.card_fin]

lemma gnp_discrepancy (ω : ℕ → ℝ) (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((Finset.univ.filter (fun G : Finset (EdgePair n) =>
          |(G.card : ℝ) - ((n.choose 2 - G.card : ℕ) : ℝ)| ≤ ω n * (n : ℝ))).card : ℝ) /
          (2 : ℝ) ^ (n.choose 2))
      Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun n : ℕ => 1 - 2 * Real.exp (-(ω n) ^ 2))
      Filter.atTop (nhds 1) := by
    have hsq : Filter.Tendsto (fun n => -(ω n) ^ 2) Filter.atTop Filter.atBot := by
      have hpos : Filter.Tendsto (fun n => (ω n) ^ 2) Filter.atTop Filter.atTop := by
        simpa [pow_two] using hω.atTop_mul_atTop₀ hω
      simpa using Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0) hpos
    have hexp : Filter.Tendsto (fun n => Real.exp (-(ω n) ^ 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa using tendsto_const_nhds.sub (hexp.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2, hω.eventually_ge_atTop 0] with n hn hωn
    set m : ℕ := n.choose 2
    have hm_eq : m = n * (n - 1) / 2 := Nat.choose_two_right n
    have hm_pos : 1 ≤ m := by
      have hprod : 2 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 1 ≤ n - 1)
      omega
    have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h1 : 2 * m = n * (n - 1) := by
        have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
        rw [hm_eq, Nat.mul_div_cancel' heven]
      have h2 : (2 : ℝ) * m = (n : ℝ) * ((n : ℝ) - 1) := by
        have : (2 * m : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this
        simpa using this
      nlinarith
    have hcard_all : (Finset.univ : Finset (Finset (EdgePair n))).card = 2 ^ m := by
      simp [Fintype.card_finset, card_edgePair n, m]
    have hcard_k : ∀ k ∈ Finset.range (m + 1),
        (Finset.univ.filter (fun G : Finset (EdgePair n) => G.card = k)).card = m.choose k := by
      intro k _
      have heq : (Finset.univ.filter (fun G : Finset (EdgePair n) => G.card = k)) =
          (Finset.univ : Finset (EdgePair n)).powersetCard k := by
        ext G; simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, card_edgePair n]
    have hbad_le :
        ((Finset.univ.filter (fun G : Finset (EdgePair n) =>
          ω n * (n : ℝ) < |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)|)).card : ℝ) ≤
        ∑ k ∈ (Finset.range (m + 1)).filter
          (fun k : ℕ => ω n * (n : ℝ) / 2 ≤ |(k : ℝ) - (m : ℝ) / 2|), (m.choose k : ℝ) := by
      have hpart : Finset.univ.filter (fun G : Finset (EdgePair n) =>
          ω n * (n : ℝ) < |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)|) ⊆
          ((Finset.range (m + 1)).filter
            (fun k : ℕ => ω n * (n : ℝ) / 2 ≤ |(k : ℝ) - (m : ℝ) / 2|)).biUnion
            (fun k => Finset.univ.filter (fun G : Finset (EdgePair n) => G.card = k)) := by
        intro G hG
        have hlt := (Finset.mem_filter.mp hG).2
        have hGle : G.card ≤ m := by
          calc G.card ≤ (Finset.univ : Finset (EdgePair n)).card := Finset.card_le_univ G
            _ = m := by simp [card_edgePair n, m]
        rw [Finset.mem_biUnion]
        refine ⟨G.card, ?_, by simp⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [Nat.cast_sub hGle] at hlt
        have habs : |(G.card : ℝ) - ((m : ℝ) - G.card)| = 2 * |(G.card : ℝ) - (m : ℝ) / 2| := by
          have : (G.card : ℝ) - ((m : ℝ) - G.card) = 2 * ((G.card : ℝ) - (m : ℝ) / 2) := by ring
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hnat :
          (Finset.univ.filter (fun G : Finset (EdgePair n) =>
            ω n * (n : ℝ) < |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)|)).card ≤
          ∑ k ∈ (Finset.range (m + 1)).filter
            (fun k : ℕ => ω n * (n : ℝ) / 2 ≤ |(k : ℝ) - (m : ℝ) / 2|), m.choose k := by
        calc _ ≤ (((Finset.range (m + 1)).filter
              (fun k : ℕ => ω n * (n : ℝ) / 2 ≤ |(k : ℝ) - (m : ℝ) / 2|)).biUnion
              (fun k => Finset.univ.filter (fun G : Finset (EdgePair n) => G.card = k))).card :=
                Finset.card_le_card hpart
          _ ≤ ∑ k ∈ (Finset.range (m + 1)).filter
              (fun k : ℕ => ω n * (n : ℝ) / 2 ≤ |(k : ℝ) - (m : ℝ) / 2|),
              (Finset.univ.filter (fun G : Finset (EdgePair n) => G.card = k)).card :=
                Finset.card_biUnion_le
          _ = _ := Finset.sum_congr rfl fun k hk => hcard_k k (Finset.mem_filter.mp hk).1
      exact_mod_cast hnat
    have htail := binom_tail_bound m hm_pos (ω n * (n : ℝ) / 2) (by positivity)
    have hexp_le : -2 * (ω n * (n : ℝ) / 2) ^ 2 / (m : ℝ) ≤ -(ω n) ^ 2 := by
      have hm_rpos : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have h1 : (ω n) ^ 2 * (m : ℝ) ≤ (ω n) ^ 2 * ((n : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hm_le (sq_nonneg _)
      rw [div_le_iff₀ hm_rpos]
      nlinarith
    have hbad_final :
        ((Finset.univ.filter (fun G : Finset (EdgePair n) =>
          ω n * (n : ℝ) < |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)|)).card : ℝ) ≤
        2 * (2 : ℝ) ^ m * Real.exp (-(ω n) ^ 2) := by
      calc _ ≤ 2 * (2 : ℝ) ^ m * Real.exp (-2 * (ω n * (n : ℝ) / 2) ^ 2 / (m : ℝ)) :=
              le_trans hbad_le htail
        _ ≤ 2 * (2 : ℝ) ^ m * Real.exp (-(ω n) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    have hfilt_eq :
        (Finset.univ.filter (fun G : Finset (EdgePair n) =>
          ¬ |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)| ≤ ω n * (n : ℝ))) =
        (Finset.univ.filter (fun G : Finset (EdgePair n) =>
          ω n * (n : ℝ) < |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)|)) :=
      Finset.filter_congr fun G _ => not_le
    have hsplit_nat :
        (Finset.univ.filter (fun G : Finset (EdgePair n) =>
          |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)| ≤ ω n * (n : ℝ))).card +
        (Finset.univ.filter (fun G : Finset (EdgePair n) =>
          ω n * (n : ℝ) < |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)|)).card = 2 ^ m := by
      rw [← hfilt_eq, Finset.card_filter_add_card_filter_not, hcard_all]
    have hsplit :
        ((Finset.univ.filter (fun G : Finset (EdgePair n) =>
          |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)| ≤ ω n * (n : ℝ))).card : ℝ) +
        ((Finset.univ.filter (fun G : Finset (EdgePair n) =>
          ω n * (n : ℝ) < |(G.card : ℝ) - ((m - G.card : ℕ) : ℝ)|)).card : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast hsplit_nat
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [le_div_iff₀ h2pos]
    linarith
  · filter_upwards with n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n.choose 2) := by positivity
    rw [div_le_one h2pos]
    have hle : (Finset.univ.filter (fun G : Finset (EdgePair n) =>
        |(G.card : ℝ) - ((n.choose 2 - G.card : ℕ) : ℝ)| ≤ ω n * (n : ℝ))).card ≤
        (Finset.univ : Finset (Finset (EdgePair n))).card := Finset.card_filter_le _ _
    have hall : (Finset.univ : Finset (Finset (EdgePair n))).card = 2 ^ (n.choose 2) := by
      simp [Fintype.card_finset, card_edgePair n]
    rw [hall] at hle
    exact_mod_cast hle

lemma sum_choose_hockey (d L : ℕ) :
    ∑ m ∈ Finset.range (L + 1), (d + m).choose m = (d + 1 + L).choose L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : d + 1 + (L + 1) = (d + L + 1) + 1 := by omega
    have h2 : d + (L + 1) = d + L + 1 := by omega
    have h3 : d + 1 + L = d + L + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (d + L + 1) L]

def boundedTuples : (d L : ℕ) → Finset (Fin d → ℕ)
  | 0, _ => {Fin.elim0}
  | d + 1, L =>
    (Finset.range (L + 1)).biUnion fun k =>
      (boundedTuples d (L - k)).image (Fin.cons k)

lemma mem_boundedTuples {d L : ℕ} {f : Fin d → ℕ} :
    f ∈ boundedTuples d L ↔ ∑ i : Fin d, f i ≤ L := by
  induction d generalizing L with
  | zero =>
    simp [boundedTuples, Subsingleton.elim f Fin.elim0]
  | succ d ih =>
    simp only [boundedTuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, g, hg, rfl⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      have hgle := (ih.mp hg)
      omega
    · intro hle
      rw [Fin.sum_univ_succ] at hle
      refine ⟨f 0, by omega, Fin.tail f, ih.mpr ?_, Fin.cons_self_tail f⟩
      change ∑ i : Fin d, f i.succ ≤ L - f 0
      omega

lemma card_boundedTuples (d L : ℕ) : (boundedTuples d L).card = (d + L).choose L := by
  induction d generalizing L with
  | zero => simp [boundedTuples]
  | succ d ih =>
    simp only [boundedTuples]
    rw [Finset.card_biUnion]
    · have hterm : ∀ k ∈ Finset.range (L + 1),
          ((boundedTuples d (L - k)).image (fun g : Fin d → ℕ =>
            (Fin.cons (α := fun _ => ℕ) k g : Fin (d + 1) → ℕ))).card =
          (d + (L - k)).choose (L - k) := by
        intro k _
        rw [Finset.card_image_of_injective _ (fun a b hab => by
          funext i; have := congr_fun hab i.succ; simpa using this)]
        exact ih (L - k)
      rw [Finset.sum_congr rfl hterm]
      have hrev : ∑ k ∈ Finset.range (L + 1), (d + (L - k)).choose (L - k) =
          ∑ m ∈ Finset.range (L + 1), (d + m).choose m := by
        refine Finset.sum_bij (fun k _ => L - k) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
        · intro a ha b hb hab
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          exact ⟨L - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hrev, sum_choose_hockey]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      rcases Finset.mem_image.mp hf1 with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hf2 with ⟨g₂, _, heq⟩
      have h0 := congr_fun heq 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

lemma cayley_ball_bound {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (L : ℕ) :
    ∃ B : Finset G, (∀ g : G, Reachable S L g → g ∈ B) ∧
      B.card ≤ (S.card + L).choose L ∧
      ((S.card + L).choose L : ℝ) ≤
        (2 : ℝ) ^ (((S.card + L : ℕ) : ℝ) * binH ((L : ℝ) / ((S.card + L : ℕ) : ℝ))) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eval : (Fin S.card → ℕ) → G := fun f => ∑ i : Fin S.card, f i • (e i : G)
  let B : Finset G := (boundedTuples S.card L).image eval
  refine ⟨B, ?_, ?_, ?_⟩
  · intro g ⟨l, hlen, hmem, hsum⟩
    let f : Fin S.card → ℕ := fun i => l.count (e i : G)
    have hcount_sum : ∀ (xs : List G), (∀ x ∈ xs, x ∈ S) →
        (∑ i : Fin S.card, xs.count (e i : G) = xs.length) ∧
        (∑ i : Fin S.card, xs.count (e i : G) • (e i : G) = xs.sum) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro hx
        have hxS : x ∈ S := hx x (by simp)
        have hxs := ih (fun y hy => hx y (by simp [hy]))
        let j : Fin S.card := e.symm ⟨x, hxS⟩
        have hej : (e j : G) = x := by simp [j]
        have hupd : ∀ i : Fin S.card, (x :: xs).count (e i : G) =
            xs.count (e i : G) + (if i = j then 1 else 0) := by
          intro i
          rw [List.count_cons]
          by_cases hij : i = j
          · subst hij; simp [hej]
          · have hne : (e i : G) ≠ x := by
              intro h
              apply hij
              have : e i = e j := Subtype.ext (h.trans hej.symm)
              exact e.injective this
            have hbeq2 : (x == (e i : G)) = false := beq_false_of_ne hne.symm
            simp [hij, hbeq2]
        constructor
        · simp_rw [hupd]
          rw [Finset.sum_add_distrib, hxs.1]
          simp [List.length_cons]
        · simp_rw [hupd, add_smul]
          rw [Finset.sum_add_distrib, hxs.2]
          simp [hej, List.sum_cons, add_comm]
    have hfc := hcount_sum l hmem
    rw [Finset.mem_image]
    exact ⟨f, mem_boundedTuples.mpr (by dsimp [f]; omega),
      by dsimp [eval, f]; exact hfc.2.trans hsum⟩
  · calc B.card ≤ (boundedTuples S.card L).card := Finset.card_image_le
      _ = (S.card + L).choose L := card_boundedTuples S.card L
  · exact single_choose_le_entropy (S.card + L) L (by omega)

lemma mul_binH_mono_left {a a' b : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) :
    (a + b) * binH (b / (a + b)) ≤ (a' + b) * binH (b / (a' + b)) := by
  by_cases hb0 : b = 0
  · subst hb0; simp [binH_zero]
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hlog2 : 0 < Real.log 2 := log2_pos
  suffices h : (a + b) * Real.binEntropy (b / (a + b)) ≤
      (a' + b) * Real.binEntropy (b / (a' + b)) by
    simp only [binH, mul_div_assoc']
    exact div_le_div_of_nonneg_right h hlog2.le
  let φ : ℝ → ℝ := fun t => (t + b) * Real.log (t + b) - t * Real.log t - b * Real.log b
  have hφ_eq : ∀ t : ℝ, 0 ≤ t → (t + b) * Real.binEntropy (b / (t + b)) = φ t := by
    intro t ht
    have htb : 0 < t + b := by linarith
    have htb_ne : t + b ≠ 0 := htb.ne'
    rw [binEntropy_eq_neg]
    have h1 : 1 - b / (t + b) = t / (t + b) := by
      field_simp [htb_ne]; ring
    rw [h1]
    by_cases ht0 : t = 0
    · subst ht0; simp [φ]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      rw [Real.log_div hb_pos.ne' htb_ne, Real.log_div ht_pos.ne' htb_ne]
      dsimp [φ]
      calc (t + b) * -(b / (t + b) * (Real.log b - Real.log (t + b)) +
              t / (t + b) * (Real.log t - Real.log (t + b)))
          = -(b * ((t + b) / (t + b)) * (Real.log b - Real.log (t + b)) +
              t * ((t + b) / (t + b)) * (Real.log t - Real.log (t + b))) := by ring
        _ = -(b * 1 * (Real.log b - Real.log (t + b)) +
              t * 1 * (Real.log t - Real.log (t + b))) := by rw [div_self htb_ne]
        _ = (t + b) * Real.log (t + b) - t * Real.log t - b * Real.log b := by ring
  rw [hφ_eq a ha, hφ_eq a' (le_trans ha haa)]
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (Real.log (t + b) - Real.log t) t := by
    intro t ht
    have htb : 0 < t + b := by linarith
    have htb_ne : t + b ≠ 0 := htb.ne'
    have h1 : HasDerivAt (fun s : ℝ => (s + b) * Real.log (s + b)) (Real.log (t + b) + 1) t := by
      have hs : HasDerivAt (fun s : ℝ => s + b) 1 t := (hasDerivAt_id t).add_const b
      have hl : HasDerivAt (fun s : ℝ => Real.log (s + b)) (1 / (t + b)) t := hs.log htb_ne
      exact (hs.mul hl).congr_deriv (by rw [one_mul, mul_one_div, div_self htb_ne])
    have h2 : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log t + 1) t :=
      ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).congr_deriv (by field_simp [ht.ne']; dsimp [id]; ring)
    exact ((h1.sub h2).sub_const (b * Real.log b)).congr_deriv (by ring)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
    have h1 : Continuous (fun t : ℝ => (t + b) * Real.log (t + b)) :=
      Real.continuous_mul_log.comp (continuous_id.add continuous_const)
    have h2 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
    exact ((h1.sub h2).sub continuous_const).continuousOn
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hφ_deriv t ht).deriv]
      exact sub_nonneg.mpr (Real.log_le_log ht (by linarith))
  exact hφ_mono ha (le_trans ha haa) haa

lemma mul_binH_comm (a b : ℝ) :
    (a + b) * binH (b / (a + b)) = (b + a) * binH (a / (b + a)) := by
  by_cases h0 : a + b = 0
  · rw [h0, show b + a = 0 by linarith]; simp
  rw [show b + a = a + b by ring]
  congr 1
  have : a / (a + b) = 1 - b / (a + b) := by field_simp [h0]; ring
  rw [this, binH_symm]

lemma mul_binH_mono {a a' b b' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) (hbb : b ≤ b') :
    (a + b) * binH (b / (a + b)) ≤ (a' + b') * binH (b' / (a' + b')) := by
  calc (a + b) * binH (b / (a + b))
      ≤ (a' + b) * binH (b / (a' + b)) := mul_binH_mono_left ha haa hb
    _ = (b + a') * binH (a' / (b + a')) := mul_binH_comm a' b
    _ ≤ (b' + a') * binH (a' / (b' + a')) := mul_binH_mono_left hb hbb (le_trans ha haa)
    _ = (a' + b') * binH (b' / (a' + b')) := mul_binH_comm b' a'

lemma cayley_diam_lower_bound (c₀ c₁ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hcond : (c₀ + c₁) * binH (c₁ / (c₀ + c₁)) < 1)
    (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) (L : ℕ)
    (hG : 2 ≤ Fintype.card G) (_hsym : ∀ s ∈ S, -s ∈ S)
    (hd : (S.card : ℝ) ≤ c₀ * Real.logb 2 (Fintype.card G : ℝ))
    (hL : (L : ℝ) ≤ c₁ * Real.logb 2 (Fintype.card G : ℝ)) :
    ∃ g : G, ¬ Reachable S L g := by
  rcases cayley_ball_bound S L with ⟨B, hB_sub, hB_card, hB_ent⟩
  set n : ℝ := (Fintype.card G : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hG
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) < n)
  have hscale :
      ((c₀ * Real.logb 2 n) + (c₁ * Real.logb 2 n)) *
        binH ((c₁ * Real.logb 2 n) / ((c₀ * Real.logb 2 n) + (c₁ * Real.logb 2 n))) =
      ((c₀ + c₁) * binH (c₁ / (c₀ + c₁))) * Real.logb 2 n := by
    have h1 : c₀ * Real.logb 2 n + c₁ * Real.logb 2 n = (c₀ + c₁) * Real.logb 2 n := by ring
    have h2 : c₁ * Real.logb 2 n / ((c₀ + c₁) * Real.logb 2 n) = c₁ / (c₀ + c₁) := by
      field_simp [hlog_pos.ne', (add_pos hc₀ hc₁).ne']
    rw [h1, h2]
    ring
  have hmono :
      ((S.card + L : ℕ) : ℝ) * binH ((L : ℝ) / ((S.card + L : ℕ) : ℝ)) ≤
      ((c₀ + c₁) * binH (c₁ / (c₀ + c₁))) * Real.logb 2 n := by
    rw [Nat.cast_add, ← hscale]
    exact mul_binH_mono (Nat.cast_nonneg _) hd (Nat.cast_nonneg _) hL
  have hlt_n : (2 : ℝ) ^ (((S.card + L : ℕ) : ℝ) * binH ((L : ℝ) / ((S.card + L : ℕ) : ℝ))) < n := by
    calc (2 : ℝ) ^ (((S.card + L : ℕ) : ℝ) * binH ((L : ℝ) / ((S.card + L : ℕ) : ℝ)))
        ≤ (2 : ℝ) ^ (((c₀ + c₁) * binH (c₁ / (c₀ + c₁))) * Real.logb 2 n) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hmono
      _ < (2 : ℝ) ^ (1 * Real.logb 2 n) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
              (mul_lt_mul_of_pos_right hcond hlog_pos)
      _ = n := by
            rw [one_mul, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn_pos]
  have hB_lt : (B.card : ℝ) < n :=
    lt_of_le_of_lt (le_trans (by exact_mod_cast hB_card) hB_ent) hlt_n
  have hB_lt_nat : B.card < Fintype.card G := by dsimp [n] at hB_lt; exact_mod_cast hB_lt
  have hnot_univ : B ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hB_lt_nat
    exact lt_irrefl _ hB_lt_nat
  have hdiff : (Finset.univ \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Finset.univ ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact hnot_univ (Finset.Subset.antisymm (Finset.subset_univ B) this)
  rcases hdiff with ⟨g, hg⟩
  refine ⟨g, fun hr => (Finset.mem_sdiff.mp hg).2 (hB_sub g hr)⟩

end OMA.P_mo_91039_c2

theorem OMA.solution : type_of% @OMA.S_mo_91039_c2.main :=
  ⟨OMA.P_mo_91039_c2.hamming_ball_entropy_bound,
   OMA.P_mo_91039_c2.gilbert_varshamov,
   OMA.P_mo_91039_c2.binH_quadratic_bound,
   OMA.P_mo_91039_c2.binom_tail_bound,
   OMA.P_mo_91039_c2.binom_concentration,
   OMA.P_mo_91039_c2.gnp_discrepancy,
   fun _ _ _ _ S L => OMA.P_mo_91039_c2.cayley_ball_bound S L,
   OMA.P_mo_91039_c2.cayley_diam_lower_bound⟩
