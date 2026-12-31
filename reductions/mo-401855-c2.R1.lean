import OMAStatements.S_mo_401855_c2

-- Reduction mo-401855-c2.R1 of Measuring philoprimality/misoprimality (MathOverflow 401855).
-- Credit: @para1lel (building on the Tannery-sieve plan noted by @derek1403, further discharging
-- all odd shifts and all backward shifts unconditionally)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_401855_c2_R1

open Filter Topology
open scoped BigOperators
open OMA.S_mo_401855_c2

section Helpers

/-! ### Part 1: Shift-series decomposition of alpha(p) -/

private noncomputable def fwdSum (d N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ (p + d).Prime), (Real.log (p : ℝ)) ^ 2

private noncomputable def bwdSum (d N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ d < p ∧ (p - d).Prime), (Real.log (p : ℝ)) ^ 2

private lemma summable_one_div_succ_sq :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using hshift

private lemma summable_sqrt_div_succ_sq :
    Summable (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) := by
  have h32 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) 1).mpr h32
  refine hshift.congr fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, Real.sqrt_eq_rpow]
  have hpow : ((n : ℝ) + 1) ^ (2 : ℕ) = ((n : ℝ) + 1) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
  rw [hpow, ← Real.rpow_sub hpos]
  norm_num
  rw [Real.rpow_neg (le_of_lt hpos)]

private lemma summable_alpha_term (x : ℕ) :
    Summable (fun q : ℕ => if q.Prime ∧ q ≠ x then (1 : ℝ) / ((x : ℝ) - (q : ℝ)) ^ 2 else 0) := by
  have hbase : Summable (fun q : ℕ => (1 : ℝ) / ((q : ℝ) - (x : ℝ)) ^ 2) := by
    refine (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) - (x : ℝ)) ^ 2) (x + 1)).mp ?_
    refine summable_one_div_succ_sq.congr fun n => ?_
    push_cast
    ring_nf
  refine Summable.of_nonneg_of_le (fun q => by split_ifs <;> positivity) (fun q => ?_) hbase
  split_ifs with h
  · have : ((x : ℝ) - (q : ℝ)) ^ 2 = ((q : ℝ) - (x : ℝ)) ^ 2 := by ring
    rw [this]
  · positivity

private lemma alpha_eq_tsum_shifts (x : ℕ) :
    alpha x =
      ∑' n : ℕ,
        (((if (x + (n + 1)).Prime then (Real.log (x : ℝ)) ^ 2 else 0) +
          (if n + 1 < x ∧ (x - (n + 1)).Prime then (Real.log (x : ℝ)) ^ 2 else 0)) /
          ((n : ℝ) + 1) ^ 2) := by
  unfold alpha
  set f : ℕ → ℝ := fun q => if q.Prime ∧ q ≠ x then (1 : ℝ) / ((x : ℝ) - (q : ℝ)) ^ 2 else 0
  have hf : Summable f := summable_alpha_term x
  set gFwd : ℕ → ℝ := fun n => if (x + (n + 1)).Prime then (1 : ℝ) / ((n : ℝ) + 1) ^ 2 else 0
  set gBwd : ℕ → ℝ := fun n => if n + 1 < x ∧ (x - (n + 1)).Prime then (1 : ℝ) / ((n : ℝ) + 1) ^ 2 else 0
  have hgFwd : Summable gFwd :=
    Summable.of_nonneg_of_le (fun n => by dsimp only [gFwd]; split_ifs <;> positivity)
      (fun n => by dsimp only [gFwd]; split_ifs <;> [exact le_refl _; positivity]) summable_one_div_succ_sq
  have hgBwd : Summable gBwd :=
    Summable.of_nonneg_of_le (fun n => by dsimp only [gBwd]; split_ifs <;> positivity)
      (fun n => by dsimp only [gBwd]; split_ifs <;> [exact le_refl _; positivity]) summable_one_div_succ_sq
  have htsum_eq : ∑' q : ℕ, f q = (∑' n : ℕ, gFwd n) + (∑' n : ℕ, gBwd n) := by
    have hgt : ∑' q : ℕ, (if x < q then f q else 0) = ∑' n : ℕ, gFwd n := by
      have h1 := tsum_eq_tsum_of_ne_zero_bij (f := fun q => if x < q then f q else 0)
        (g := gFwd) (i := fun n => x + (n.1 + 1))
      refine h1 ?_ ?_ ?_
      · intro a b hab
        dsimp only at hab
        ext
        omega
      · intro q hq
        rw [Function.mem_support] at hq
        have hxq : x < q := by
          by_contra hle
          rw [if_neg hle] at hq
          exact hq rfl
        have hqp : q.Prime := by
          rw [if_pos hxq] at hq
          by_contra hnp
          have : f q = 0 := by simp [f, hnp]
          exact hq this
        refine ⟨⟨q - x - 1, ?_⟩, by dsimp only; omega⟩
        rw [Function.mem_support]
        have hidx : x + (q - x - 1 + 1) = q := by omega
        simp only [gFwd, hidx, if_pos hqp]
        positivity
      · intro n
        have hxq : x < x + (n.1 + 1) := by omega
        have hne : x + (n.1 + 1) ≠ x := by omega
        simp only [if_pos hxq, f, gFwd]
        by_cases hp : (x + (n.1 + 1)).Prime
        · rw [if_pos ⟨hp, hne⟩, if_pos hp]
          congr 1
          push_cast
          ring
        · rw [if_neg (fun h => hp h.1), if_neg hp]
    have hlt : ∑' q : ℕ, (if q < x then f q else 0) = ∑' n : ℕ, gBwd n := by
      have h1 := tsum_eq_tsum_of_ne_zero_bij (f := fun q => if q < x then f q else 0)
        (g := gBwd) (i := fun n => x - (n.1 + 1))
      refine h1 ?_ ?_ ?_
      · intro a b hab
        dsimp only at hab
        have ha := a.2
        have hb := b.2
        rw [Function.mem_support] at ha hb
        have ha_lt : a.1 + 1 < x := by
          by_contra hle
          have : gBwd a.1 = 0 := by simp [gBwd, hle]
          exact ha this
        have hb_lt : b.1 + 1 < x := by
          by_contra hle
          have : gBwd b.1 = 0 := by simp [gBwd, hle]
          exact hb this
        ext
        omega
      · intro q hq
        rw [Function.mem_support] at hq
        have hqx : q < x := by
          by_contra hle
          rw [if_neg hle] at hq
          exact hq rfl
        have hqp : q.Prime := by
          rw [if_pos hqx] at hq
          by_contra hnp
          have : f q = 0 := by simp [f, hnp]
          exact hq this
        have hq0 : 0 < q := hqp.pos
        refine ⟨⟨x - q - 1, ?_⟩, by dsimp only; omega⟩
        rw [Function.mem_support]
        have hidx : x - (x - q - 1 + 1) = q := by omega
        have hlt1 : x - q - 1 + 1 < x := by omega
        simp only [gBwd, hidx, hlt1, hqp, and_self, ↓reduceIte]
        positivity
      · intro n
        have hn := n.2
        rw [Function.mem_support] at hn
        have hn_lt : n.1 + 1 < x := by
          by_contra hle
          have : gBwd n.1 = 0 := by simp [gBwd, hle]
          exact hn this
        have hqx : x - (n.1 + 1) < x := by omega
        have hne : x - (n.1 + 1) ≠ x := by omega
        simp only [if_pos hqx, f, gBwd]
        by_cases hp : (x - (n.1 + 1)).Prime
        · rw [if_pos ⟨hp, hne⟩, if_pos ⟨hn_lt, hp⟩]
          congr 1
          have hsub : ((x - (n.1 + 1) : ℕ) : ℝ) = (x : ℝ) - ((n.1 : ℝ) + 1) := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [hsub]
          ring
        · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.2)]
    have hf_split : ∀ q : ℕ, f q = (if x < q then f q else 0) + (if q < x then f q else 0) := by
      intro q
      rcases lt_trichotomy q x with h1 | rfl | h2
      · simp [h1, not_lt.mpr (le_of_lt h1)]
      · simp [f]
      · simp [h2, not_lt.mpr (le_of_lt h2)]
    have hf_nn : ∀ q : ℕ, 0 ≤ f q := fun q => by unfold f; split_ifs <;> positivity
    have hf_gt : Summable (fun q => if x < q then f q else 0) :=
      Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact hf_nn q; exact le_refl 0])
        (fun q => by split_ifs <;> [exact le_refl _; exact hf_nn q]) hf
    have hf_lt : Summable (fun q => if q < x then f q else 0) :=
      Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact hf_nn q; exact le_refl 0])
        (fun q => by split_ifs <;> [exact le_refl _; exact hf_nn q]) hf
    calc ∑' q : ℕ, f q
        = ∑' q : ℕ, ((if x < q then f q else 0) + (if q < x then f q else 0)) :=
            tsum_congr hf_split
      _ = (∑' q : ℕ, if x < q then f q else 0) + (∑' q : ℕ, if q < x then f q else 0) :=
            hf_gt.tsum_add hf_lt
      _ = (∑' n : ℕ, gFwd n) + (∑' n : ℕ, gBwd n) := by rw [hgt, hlt]
  have hsum_add : (∑' n : ℕ, gFwd n) + (∑' n : ℕ, gBwd n) = ∑' n : ℕ, (gFwd n + gBwd n) :=
    (hgFwd.tsum_add hgBwd).symm
  calc (Real.log (x : ℝ)) ^ 2 * ∑' q : ℕ, f q
      = (Real.log (x : ℝ)) ^ 2 * ∑' n : ℕ, (gFwd n + gBwd n) := by rw [htsum_eq, hsum_add]
    _ = ∑' n : ℕ, (Real.log (x : ℝ)) ^ 2 * (gFwd n + gBwd n) := tsum_mul_left.symm
    _ = ∑' n : ℕ,
          (((if (x + (n + 1)).Prime then (Real.log (x : ℝ)) ^ 2 else 0) +
            (if n + 1 < x ∧ (x - (n + 1)).Prime then (Real.log (x : ℝ)) ^ 2 else 0)) /
            ((n : ℝ) + 1) ^ 2) := by
        refine tsum_congr fun n => ?_
        simp only [gFwd, gBwd]
        split_ifs <;> ring

private lemma sum_alpha_eq_tsum (N : ℕ) :
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, alpha p =
      ∑' n : ℕ, (fwdSum (n + 1) N + bwdSum (n + 1) N) / ((n : ℝ) + 1) ^ 2 := by
  have hrew :
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, alpha p =
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          ∑' n : ℕ,
            (((if (p + (n + 1)).Prime then (Real.log (p : ℝ)) ^ 2 else 0) +
              (if n + 1 < p ∧ (p - (n + 1)).Prime then (Real.log (p : ℝ)) ^ 2 else 0)) /
              ((n : ℝ) + 1) ^ 2) :=
    Finset.sum_congr rfl fun p _ => alpha_eq_tsum_shifts p
  rw [hrew]
  have hsumm : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      Summable (fun n : ℕ =>
        (((if (p + (n + 1)).Prime then (Real.log (p : ℝ)) ^ 2 else 0) +
          (if n + 1 < p ∧ (p - (n + 1)).Prime then (Real.log (p : ℝ)) ^ 2 else 0)) /
          ((n : ℝ) + 1) ^ 2)) := by
    intro p _
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      (summable_one_div_succ_sq.mul_left (2 * (Real.log (p : ℝ)) ^ 2))
    have hnn : 0 ≤ (Real.log (p : ℝ)) ^ 2 := sq_nonneg _
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
    split_ifs <;> linarith
  rw [← Summable.tsum_finsetSum hsumm]
  refine tsum_congr fun n => ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  congr 1
  congr 1
  · unfold fwdSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> tauto
  · unfold bwdSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> tauto

/-! ### Part 2: Unconditional odd-shift vanishing -/

private lemma fwdSum_odd_le {d : ℕ} (hd : Odd d) (N : ℕ) :
    fwdSum d N ≤ (Real.log 2) ^ 2 := by
  unfold fwdSum
  have hsub : (Finset.Icc 2 N).filter (fun p => p.Prime ∧ (p + d).Prime) ⊆ {2} := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_singleton]
    by_contra hne2
    have hp_odd : Odd p := hp.2.1.odd_of_ne_two hne2
    have hpd_even : Even (p + d) := hp_odd.add_odd hd
    rcases hpd_even with ⟨m, hm⟩
    have h2dvd : 2 ∣ p + d := ⟨m, by omega⟩
    rcases hp.2.2.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · rcases hd with ⟨k, hk⟩
      omega
  calc ∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ (p + d).Prime), (Real.log (p : ℝ)) ^ 2
      ≤ ∑ p ∈ ({2} : Finset ℕ), (Real.log (p : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = (Real.log 2) ^ 2 := by simp

private lemma bwdSum_odd_le {d : ℕ} (hd : Odd d) (N : ℕ) :
    bwdSum d N ≤ (Real.log ((d + 2 : ℕ) : ℝ)) ^ 2 := by
  unfold bwdSum
  have hsub : (Finset.Icc 2 N).filter (fun p => p.Prime ∧ d < p ∧ (p - d).Prime) ⊆ {d + 2} := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_singleton]
    have hne2 : p ≠ 2 := by
      rcases hd with ⟨k, hk⟩
      have := hp.2.2.2.two_le
      omega
    have hp_odd : Odd p := hp.2.1.odd_of_ne_two hne2
    have hpd_even : Even (p - d) := by
      rcases hp_odd with ⟨u, hu⟩
      rcases hd with ⟨v, hv⟩
      exact ⟨u - v, by omega⟩
    rcases hpd_even with ⟨m, hm⟩
    have h2dvd : 2 ∣ p - d := ⟨m, by omega⟩
    rcases hp.2.2.2.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2 <;> omega
  calc ∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ d < p ∧ (p - d).Prime), (Real.log (p : ℝ)) ^ 2
      ≤ ∑ p ∈ ({d + 2} : Finset ℕ), (Real.log (p : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = (Real.log ((d + 2 : ℕ) : ℝ)) ^ 2 := by simp

private lemma tendsto_fwdSum_odd_div {d : ℕ} (hd : Odd d) :
    Tendsto (fun N : ℕ => fwdSum d N / (N : ℝ)) atTop (𝓝 0) := by
  have htop : Tendsto (fun N : ℕ => (Real.log 2) ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards with N
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg N)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact div_le_div_of_nonneg_right (fwdSum_odd_le hd N) (by positivity)

private lemma tendsto_bwdSum_odd_div {d : ℕ} (hd : Odd d) :
    Tendsto (fun N : ℕ => bwdSum d N / (N : ℝ)) atTop (𝓝 0) := by
  have htop : Tendsto (fun N : ℕ => (Real.log ((d + 2 : ℕ) : ℝ)) ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards with N
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg N)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact div_le_div_of_nonneg_right (bwdSum_odd_le hd N) (by positivity)

/-! ### Part 3: Unconditional forward-vs-backward shift equivalence and uniform bound -/

private lemma bwdSum_eq_shifted_sum (d N : ℕ) :
    bwdSum d N =
      ∑ r ∈ (Finset.Icc 2 (N - d)).filter (fun r => r.Prime ∧ (r + d).Prime),
        (Real.log ((r + d : ℕ) : ℝ)) ^ 2 := by
  unfold bwdSum
  refine Finset.sum_bij (fun p _ => p - d) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have h2 : 2 ≤ p - d := hp.2.2.2.two_le
    refine ⟨⟨h2, by omega⟩, hp.2.2.2, ?_⟩
    have : p - d + d = p := by omega
    rw [this]
    exact hp.2.1
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_filter] at hp1 hp2
    omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    refine ⟨r + d, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hsub : r + d - d = r := by omega
    have hpr : (r + d - d).Prime := by rw [hsub]; exact hr.2.1
    exact ⟨⟨by omega, by omega⟩, hr.2.2, by omega, hpr⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    have : p - d + d = p := by omega
    rw [this]

private lemma sqrt_mul_log_sq_le_sixteen_mul {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ 16 * (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hquart : Real.log (N : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (N : ℝ)) := by
    have hpos4 : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := by positivity
    have h1 : Real.log (Real.sqrt (Real.sqrt (N : ℝ))) ≤ Real.sqrt (Real.sqrt (N : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hpos4
    have h2 : Real.log (Real.sqrt (Real.sqrt (N : ℝ))) = Real.log (N : ℝ) / 4 := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (le_of_lt hNpos)]
      ring
    linarith
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hquart 2
    have h2 : (4 * Real.sqrt (Real.sqrt (N : ℝ))) ^ 2 = 16 * Real.sqrt (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (N : ℝ))
  have hsqN : Real.sqrt (N : ℝ) * (16 * Real.sqrt (N : ℝ)) = 16 * (N : ℝ) := by
    have : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hNpos)
    linarith
  linarith

private lemma bwdSum_le_sixteen_add_four_fwdSum (d N : ℕ) (hN : 2 ≤ N) :
    bwdSum d N ≤ 16 * (N : ℝ) + 4 * fwdSum d N := by
  rw [bwdSum_eq_shifted_sum]
  set S : Finset ℕ := (Finset.Icc 2 (N - d)).filter (fun r => r.Prime ∧ (r + d).Prime)
  set S_lo : Finset ℕ := S.filter (fun r => r ≤ Nat.sqrt N)
  set S_hi : Finset ℕ := S.filter (fun r => ¬ r ≤ Nat.sqrt N)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun r => r ≤ Nat.sqrt N)]
  have hlo : ∑ r ∈ S_lo, (Real.log ((r + d : ℕ) : ℝ)) ^ 2 ≤ 16 * (N : ℝ) := by
    have hcard : S_lo.card ≤ Nat.sqrt N := by
      have hsub : S_lo ⊆ Finset.Icc 1 (Nat.sqrt N) := by
        intro r hr
        simp only [S_lo, S, Finset.mem_filter, Finset.mem_Icc] at hr
        rw [Finset.mem_Icc]
        omega
      calc S_lo.card ≤ (Finset.Icc 1 (Nat.sqrt N)).card := Finset.card_le_card hsub
        _ = Nat.sqrt N := by simp
    have hterm : ∀ r ∈ S_lo, (Real.log ((r + d : ℕ) : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
      intro r hr
      simp only [S_lo, S, Finset.mem_filter, Finset.mem_Icc] at hr
      have hpos_rd : (0 : ℝ) < ((r + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + d)
      have hle : ((r + d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r + d ≤ N)
      have hlog_nn : 0 ≤ Real.log ((r + d : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r + d))
      have hlog_le := Real.log_le_log hpos_rd hle
      exact pow_le_pow_left₀ hlog_nn hlog_le 2
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have : Nat.sqrt N ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      exact_mod_cast this
    calc ∑ r ∈ S_lo, (Real.log ((r + d : ℕ) : ℝ)) ^ 2
        ≤ ∑ _ ∈ S_lo, (Real.log (N : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (S_lo.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.sqrt N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)
      _ ≤ 16 * (N : ℝ) := sqrt_mul_log_sq_le_sixteen_mul hN
  have hhi : ∑ r ∈ S_hi, (Real.log ((r + d : ℕ) : ℝ)) ^ 2 ≤ 4 * fwdSum d N := by
    have hterm : ∀ r ∈ S_hi, (Real.log ((r + d : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (r : ℝ)) ^ 2 := by
      intro r hr
      simp only [S_hi, S, Finset.mem_filter, Finset.mem_Icc] at hr
      have hgt : Nat.sqrt N < r := Nat.lt_of_not_le hr.2
      have hr2 : N < r ^ 2 := by
        have := Nat.lt_succ_sqrt N
        nlinarith
      have hpos_rd : (0 : ℝ) < ((r + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + d)
      have hle : ((r + d : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast (by omega : r + d ≤ r ^ 2)
      have hlog_nn : 0 ≤ Real.log ((r + d : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r + d))
      have hlog_le : Real.log ((r + d : ℕ) : ℝ) ≤ 2 * Real.log (r : ℝ) := by
        have h1 := Real.log_le_log hpos_rd hle
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
      linarith
    have hsub : S_hi ⊆ (Finset.Icc 2 N).filter (fun r => r.Prime ∧ (r + d).Prime) := by
      intro r hr
      simp only [S_hi, S, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨hr.1.1.1, by omega⟩, hr.1.2⟩
    calc ∑ r ∈ S_hi, (Real.log ((r + d : ℕ) : ℝ)) ^ 2
        ≤ ∑ r ∈ S_hi, 4 * (Real.log (r : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = 4 * ∑ r ∈ S_hi, (Real.log (r : ℝ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * fwdSum d N := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  linarith

private lemma bwdSum_sub_fwdSum_div_tendsto_zero (d : ℕ) :
    Tendsto (fun N : ℕ => (bwdSum d N - fwdSum d N) / (N : ℝ)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hlog4_div : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 4 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hlog_sqrt : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlog4_div (ε ^ 2) (by positivity)
    refine ⟨max M 2, fun N hN => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hM' := hM N (le_trans (le_max_left _ _) hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hnn : 0 ≤ (Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hsq : ((Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 4 / (N : ℝ) := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hNpos)]
      ring
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hε) (hsq.symm ▸ hM')
  have hbound : ∀ᶠ N : ℕ in atTop,
      |(bwdSum d N - fwdSum d N) / (N : ℝ)| ≤
        ((d : ℝ) + 2) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
        (2 * (d : ℝ) + 1) * ((Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max d 4)] with N hN
    have hdN : d ≤ N := le_trans (le_max_left _ _) hN
    have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h3e : Real.exp 1 ≤ (4 : ℝ) := by have := Real.exp_one_lt_d9; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) (le_trans h3e (by exact_mod_cast hN4))
    rw [bwdSum_eq_shifted_sum]
    set S1 : Finset ℕ := (Finset.Icc 2 (N - d)).filter (fun r => r.Prime ∧ (r + d).Prime)
    set S2 : Finset ℕ := (Finset.Icc 2 N).filter (fun r => r.Prime ∧ (r + d).Prime)
    set S_tail : Finset ℕ := S2.filter (fun r => N - d < r)
    have hF_split : fwdSum d N = (∑ r ∈ S1, (Real.log (r : ℝ)) ^ 2) + ∑ r ∈ S_tail, (Real.log (r : ℝ)) ^ 2 := by
      unfold fwdSum
      have hdisj : Disjoint S1 S_tail := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [S1, S_tail, S2, Finset.mem_filter, Finset.mem_Icc] at hr1 hr2
        omega
      have hunion : S1 ∪ S_tail = S2 := by
        ext r
        simp only [S1, S_tail, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨⟨h1, h2⟩, hp⟩, _⟩)
          · exact ⟨⟨h1, by omega⟩, hp⟩
          · exact ⟨⟨h1, h2⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hle : r ≤ N - d
          · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
          · exact Or.inr ⟨⟨⟨h1, h2⟩, hp⟩, by omega⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hdiff_eq :
        (∑ r ∈ S1, (Real.log ((r + d : ℕ) : ℝ)) ^ 2) - fwdSum d N =
          (∑ r ∈ S1, ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2)) -
            ∑ r ∈ S_tail, (Real.log (r : ℝ)) ^ 2 := by
      rw [hF_split, Finset.sum_sub_distrib]
      ring
    have htail_le : ∑ r ∈ S_tail, (Real.log (r : ℝ)) ^ 2 ≤ (d : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hcard : S_tail.card ≤ d := by
        have hsub : S_tail ⊆ Finset.Ioc (N - d) N := by
          intro r hr
          simp only [S_tail, S2, Finset.mem_filter, Finset.mem_Icc] at hr
          rw [Finset.mem_Ioc]
          omega
        calc S_tail.card ≤ (Finset.Ioc (N - d) N).card := Finset.card_le_card hsub
          _ = N - (N - d) := Nat.card_Ioc (N - d) N
          _ = d := by omega
      have hterm : ∀ r ∈ S_tail, (Real.log (r : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
        intro r hr
        simp only [S_tail, S2, Finset.mem_filter, Finset.mem_Icc] at hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
        exact pow_le_pow_left₀ hlog_nn (Real.log_le_log hr_pos (by exact_mod_cast hr.1.1.2)) 2
      calc ∑ r ∈ S_tail, (Real.log (r : ℝ)) ^ 2
          ≤ ∑ _ ∈ S_tail, (Real.log (N : ℝ)) ^ 2 := Finset.sum_le_sum hterm
        _ = (S_tail.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    have htail_nn : 0 ≤ ∑ r ∈ S_tail, (Real.log (r : ℝ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmain_nn : 0 ≤ ∑ r ∈ S1, ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2) := by
      refine Finset.sum_nonneg fun r hr => ?_
      simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
      have hle_rd : (r : ℝ) ≤ ((r + d : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ r + d)
      have hle : Real.log (r : ℝ) ≤ Real.log ((r + d : ℕ) : ℝ) :=
        Real.log_le_log hr_pos hle_rd
      have hsq := pow_le_pow_left₀ hlog_nn hle 2
      linarith
    have hmain_le :
        ∑ r ∈ S1, ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2) ≤
          Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
            (2 * (d : ℝ)) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S1 (fun r => r ≤ Nat.sqrt N)]
      have hlo :
          ∑ r ∈ S1.filter (fun r => r ≤ Nat.sqrt N),
              ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2) ≤
            Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hcard : (S1.filter (fun r => r ≤ Nat.sqrt N)).card ≤ Nat.sqrt N := by
          have hsub : S1.filter (fun r => r ≤ Nat.sqrt N) ⊆ Finset.Icc 1 (Nat.sqrt N) := by
            intro r hr
            simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hr
            rw [Finset.mem_Icc]; omega
          calc (S1.filter (fun r => r ≤ Nat.sqrt N)).card
              ≤ (Finset.Icc 1 (Nat.sqrt N)).card := Finset.card_le_card hsub
            _ = Nat.sqrt N := by simp
        have hterm : ∀ r ∈ S1.filter (fun r => r ≤ Nat.sqrt N),
            (Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
          intro r hr
          simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hr
          have hpos_rd : (0 : ℝ) < ((r + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + d)
          have hle_rd : ((r + d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r + d ≤ N)
          have hlog_nn : 0 ≤ Real.log ((r + d : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r + d))
          have hle := pow_le_pow_left₀ hlog_nn (Real.log_le_log hpos_rd hle_rd) 2
          linarith [sq_nonneg (Real.log (r : ℝ))]
        have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)
        calc ∑ r ∈ S1.filter (fun r => r ≤ Nat.sqrt N),
                ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2)
            ≤ ∑ _ ∈ S1.filter (fun r => r ≤ Nat.sqrt N), (Real.log (N : ℝ)) ^ 2 :=
              Finset.sum_le_sum hterm
          _ = ((S1.filter (fun r => r ≤ Nat.sqrt N)).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.sqrt N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
          _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)
      have hhi :
          ∑ r ∈ S1.filter (fun r => ¬ r ≤ Nat.sqrt N),
              ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2) ≤
            (2 * (d : ℝ)) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
        have hcard : (S1.filter (fun r => ¬ r ≤ Nat.sqrt N)).card ≤ N := by
          have hsub : S1.filter (fun r => ¬ r ≤ Nat.sqrt N) ⊆ Finset.Icc 1 N := by
            intro r hr
            simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hr
            rw [Finset.mem_Icc]; omega
          calc (S1.filter (fun r => ¬ r ≤ Nat.sqrt N)).card
              ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
            _ = N := by simp
        have hterm : ∀ r ∈ S1.filter (fun r => ¬ r ≤ Nat.sqrt N),
            (Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2 ≤
              (2 * (d : ℝ) * Real.log (N : ℝ)) / Real.sqrt (N : ℝ) := by
          intro r hr
          simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hr
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have hr_gt_sqrt : Real.sqrt (N : ℝ) ≤ (r : ℝ) := by
            have hgt : Nat.sqrt N < r := Nat.lt_of_not_le hr.2
            have hsq : N < r ^ 2 := by have := Nat.lt_succ_sqrt N; nlinarith
            rw [Real.sqrt_le_iff]
            exact ⟨le_of_lt hr_pos, by exact_mod_cast le_of_lt hsq⟩
          have hpos_rd : (0 : ℝ) < ((r + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + d)
          have hdiff_log : Real.log ((r + d : ℕ) : ℝ) - Real.log (r : ℝ) ≤ (d : ℝ) / Real.sqrt (N : ℝ) := by
            have hdiv : ((r + d : ℕ) : ℝ) / (r : ℝ) = 1 + (d : ℝ) / (r : ℝ) := by
              push_cast; field_simp [ne_of_gt hr_pos]
            have h1 : Real.log ((r + d : ℕ) : ℝ) - Real.log (r : ℝ) =
                Real.log (((r + d : ℕ) : ℝ) / (r : ℝ)) :=
              (Real.log_div (ne_of_gt hpos_rd) (ne_of_gt hr_pos)).symm
            rw [h1, hdiv]
            have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (d : ℝ) / (r : ℝ))
            have h3 : (d : ℝ) / (r : ℝ) ≤ (d : ℝ) / Real.sqrt (N : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) hr_gt_sqrt
            linarith
          have hsum_log : Real.log ((r + d : ℕ) : ℝ) + Real.log (r : ℝ) ≤ 2 * Real.log (N : ℝ) := by
            have hle1 : ((r + d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r + d ≤ N)
            have hle2 : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r ≤ N)
            have h1 := Real.log_le_log hpos_rd hle1
            have h2 := Real.log_le_log hr_pos hle2
            linarith
          have hdiff_nn : 0 ≤ Real.log ((r + d : ℕ) : ℝ) - Real.log (r : ℝ) := by
            have hle_rd : (r : ℝ) ≤ ((r + d : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ r + d)
            have := Real.log_le_log hr_pos hle_rd
            linarith
          have hsum_nn : 0 ≤ Real.log ((r + d : ℕ) : ℝ) + Real.log (r : ℝ) := by
            have h1 : 0 ≤ Real.log ((r + d : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r + d))
            have h2 : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
            linarith
          have hfac : (Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2 =
              (Real.log ((r + d : ℕ) : ℝ) - Real.log (r : ℝ)) *
                (Real.log ((r + d : ℕ) : ℝ) + Real.log (r : ℝ)) := by ring
          rw [hfac]
          have hmul := mul_le_mul hdiff_log hsum_log hsum_nn (by positivity)
          have hrew : (d : ℝ) / Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) =
              2 * (d : ℝ) * Real.log (N : ℝ) / Real.sqrt (N : ℝ) := by ring
          linarith
        calc ∑ r ∈ S1.filter (fun r => ¬ r ≤ Nat.sqrt N),
                ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2)
            ≤ ∑ _ ∈ S1.filter (fun r => ¬ r ≤ Nat.sqrt N),
                (2 * (d : ℝ) * Real.log (N : ℝ)) / Real.sqrt (N : ℝ) := Finset.sum_le_sum hterm
          _ = ((S1.filter (fun r => ¬ r ≤ Nat.sqrt N)).card : ℝ) *
                ((2 * (d : ℝ) * Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((2 * (d : ℝ) * Real.log (N : ℝ)) / Real.sqrt (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = (2 * (d : ℝ)) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
              have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
                Real.mul_self_sqrt (le_of_lt hNpos)
              have hsnz : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (by positivity)
              field_simp [hsnz]
              nlinarith
      linarith
    rw [hdiff_eq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    have habs :
        |(∑ r ∈ S1, ((Real.log ((r + d : ℕ) : ℝ)) ^ 2 - (Real.log (r : ℝ)) ^ 2)) -
            ∑ r ∈ S_tail, (Real.log (r : ℝ)) ^ 2| ≤
          (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
            (2 * (d : ℝ)) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ))) +
          (d : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hlog_le_sq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hterm_log : (2 * (d : ℝ)) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
        (2 * (d : ℝ)) * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le_sq (Real.sqrt_nonneg _)) (by positivity)
    have hrew :
        (((d : ℝ) + 2) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
          (2 * (d : ℝ) + 1) * ((Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ))) * (N : ℝ) =
        ((d : ℝ) + 2) * (Real.log (N : ℝ)) ^ 2 +
          (2 * (d : ℝ) + 1) * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hNpos)
      have hsnz : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (by positivity)
      field_simp [ne_of_gt hNpos, hsnz]
      nlinarith
    rw [hrew]
    have hnn_extra : 0 ≤ 2 * (Real.log (N : ℝ)) ^ 2 := by positivity
    linarith
  have htop : Tendsto (fun N : ℕ =>
      ((d : ℝ) + 2) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
        (2 * (d : ℝ) + 1) * ((Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    have h1 := hlog_div.const_mul ((d : ℝ) + 2)
    have h2 := hlog_sqrt.const_mul (2 * (d : ℝ) + 1)
    simpa using h1.add h2
  have habs_tend : Tendsto (fun N : ℕ => |(bwdSum d N - fwdSum d N) / (N : ℝ)|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ hbound
    filter_upwards with N
    exact abs_nonneg _
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (habs_tend.congr fun N => (Real.norm_eq_abs _).symm)

end Helpers

def H1 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => ((Nat.primeCounting N : ℝ) * Real.log (N : ℝ)) / (N : ℝ))
    Filter.atTop (nhds 1)

def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ k N : ℕ, 1 ≤ k → 2 ≤ N →
      (∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ (p + 2 * k).Prime),
          (Real.log (p : ℝ)) ^ 2) ≤
        C * Real.sqrt ((2 * k : ℕ) : ℝ) * (N : ℝ)

def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ (p + 2 * k).Prime),
            (Real.log (p : ℝ)) ^ 2) / (N : ℝ))
      Filter.atTop (nhds (singular (2 * k)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_401855_c2.main := by
  intro h1 h2 h3
  obtain ⟨C, hC_nn, hC_bound⟩ := h2
  have hterm_tend : ∀ n : ℕ,
      Tendsto (fun N : ℕ => (fwdSum (n + 1) N + bwdSum (n + 1) N) / ((n : ℝ) + 1) ^ 2 / (N : ℝ))
        atTop (𝓝 (2 * singular (n + 1) / ((n : ℝ) + 1) ^ 2)) := by
    intro n
    have hpair : Tendsto (fun N : ℕ => (fwdSum (n + 1) N + bwdSum (n + 1) N) / (N : ℝ))
        atTop (𝓝 (2 * singular (n + 1))) := by
      by_cases hev : Even (n + 1)
      · rcases hev with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by omega
        have heq2k : n + 1 = 2 * k := by omega
        rw [heq2k]
        have hfwd : Tendsto (fun N : ℕ => fwdSum (2 * k) N / (N : ℝ)) atTop (𝓝 (singular (2 * k))) :=
          h3 k hk1
        have hbwd : Tendsto (fun N : ℕ => bwdSum (2 * k) N / (N : ℝ)) atTop (𝓝 (singular (2 * k))) := by
          have hadd := hfwd.add (bwdSum_sub_fwdSum_div_tendsto_zero (2 * k))
          rw [add_zero] at hadd
          refine hadd.congr fun N => ?_
          ring
        have hsum := hfwd.add hbwd
        rw [← two_mul] at hsum
        refine hsum.congr fun N => ?_
        ring
      · have hodd : Odd (n + 1) := Nat.not_even_iff_odd.mp hev
        have hsing : singular (n + 1) = 0 := by unfold singular; rw [if_neg hev]
        rw [hsing, mul_zero]
        have hsum := (tendsto_fwdSum_odd_div hodd).add (tendsto_bwdSum_odd_div hodd)
        rw [add_zero] at hsum
        refine hsum.congr fun N => ?_
        ring
    have hdiv := hpair.div_const (((n : ℝ) + 1) ^ 2)
    refine hdiv.congr fun N => ?_
    ring
  set bound : ℕ → ℝ := fun n =>
    (16 + 5 * (Real.log 2) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) +
      (5 * C) * (Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)
  have hbound_summ : Summable bound :=
    (summable_one_div_succ_sq.mul_left _).add (summable_sqrt_div_succ_sq.mul_left _)
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖(fwdSum (n + 1) N + bwdSum (n + 1) N) / ((n : ℝ) + 1) ^ 2 / (N : ℝ)‖ ≤ bound n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN n
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hfwd_nn : 0 ≤ fwdSum (n + 1) N := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbwd_nn : 0 ≤ bwdSum (n + 1) N := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbwd_le := bwdSum_le_sixteen_add_four_fwdSum (n + 1) N hN
    have hfwd_le : fwdSum (n + 1) N ≤
        (Real.log 2) ^ 2 * (N : ℝ) + C * Real.sqrt ((n : ℝ) + 1) * (N : ℝ) := by
      by_cases hev : Even (n + 1)
      · rcases hev with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by omega
        have heq2k : n + 1 = 2 * k := by omega
        have hb := hC_bound k N hk1 hN
        have hcast : ((2 * k : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast heq2k.symm
        rw [hcast] at hb
        change fwdSum (2 * k) N ≤ C * Real.sqrt ((n : ℝ) + 1) * (N : ℝ) at hb
        have hnn1 : 0 ≤ (Real.log 2) ^ 2 * (N : ℝ) := by positivity
        rw [heq2k]
        linarith
      · have hodd : Odd (n + 1) := Nat.not_even_iff_odd.mp hev
        have h1 := fwdSum_odd_le hodd N
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have h2 : (Real.log 2) ^ 2 ≤ (Real.log 2) ^ 2 * (N : ℝ) := by nlinarith [sq_nonneg (Real.log 2)]
        have hnn2 : 0 ≤ C * Real.sqrt ((n : ℝ) + 1) * (N : ℝ) := by positivity
        linarith
    have hnum_le : fwdSum (n + 1) N + bwdSum (n + 1) N ≤
        ((16 + 5 * (Real.log 2) ^ 2) + 5 * C * Real.sqrt ((n : ℝ) + 1)) * (N : ℝ) := by
      linarith
    have hdiv1 : (fwdSum (n + 1) N + bwdSum (n + 1) N) / ((n : ℝ) + 1) ^ 2 / (N : ℝ) =
        (fwdSum (n + 1) N + bwdSum (n + 1) N) / (N : ℝ) / ((n : ℝ) + 1) ^ 2 := by ring
    rw [hdiv1]
    have hstep1 : (fwdSum (n + 1) N + bwdSum (n + 1) N) / (N : ℝ) ≤
        (16 + 5 * (Real.log 2) ^ 2) + 5 * C * Real.sqrt ((n : ℝ) + 1) :=
      (div_le_iff₀ hNpos).mpr hnum_le
    have hstep2 := div_le_div_of_nonneg_right hstep1 (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)
    have hrew : ((16 + 5 * (Real.log 2) ^ 2) + 5 * C * Real.sqrt ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2 =
        bound n := by
      simp only [bound]
      ring
    linarith
  have htsum_tend :
      Tendsto (fun N : ℕ =>
          ∑' n : ℕ, (fwdSum (n + 1) N + bwdSum (n + 1) N) / ((n : ℝ) + 1) ^ 2 / (N : ℝ))
        atTop (𝓝 (∑' n : ℕ, 2 * singular (n + 1) / ((n : ℝ) + 1) ^ 2)) :=
    tendsto_tsum_of_dominated_convergence hbound_summ hterm_tend hdom
  have hpred_eq : ∑' n : ℕ, 2 * singular (n + 1) / ((n : ℝ) + 1) ^ 2 = predicted := by
    unfold predicted
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    ring
  rw [hpred_eq] at htsum_tend
  have halpha_div_N :
      Tendsto (fun N : ℕ => (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, alpha p) / (N : ℝ))
        atTop (𝓝 predicted) := by
    refine htsum_tend.congr fun N => ?_
    rw [sum_alpha_eq_tsum N, ← tsum_div_const]
  have hfinal := halpha_div_N.div h1 one_ne_zero
  rw [div_one] at hfinal
  refine Tendsto.congr' ?_ hfinal
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (ne_of_gt hNpos) _ _

end OMA.R_mo_401855_c2_R1
