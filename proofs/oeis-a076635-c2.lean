import OMAStatements.S_oeis_a076635_c2

open OMA.S_oeis_a076635_c2 Filter
open scoped Topology

/- The printed limit cannot be finite for any parameter. It would force
linear growth, whereas every positive tail is nonincreasing. -/
private theorem no_limit (n : ℕ) (L : ℝ)
    (h : Tendsto (fun k : ℕ => (b n k - k) / Real.log k) atTop (𝓝 L)) : False := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => Real.log k / (k : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hlarge : ∀ᶠ k : ℕ in atTop, (k : ℝ) / 2 < b n k := by
    filter_upwards [(h.mul hl).eventually (lt_mem_nhds (show -(1:ℝ)/2 < L * 0 by norm_num)),
      eventually_gt_atTop 1] with k hk hk1
    have hk' : (1 : ℝ) < k := by exact_mod_cast hk1
    have hp := Real.log_pos hk'
    have he : (b n k - k) / Real.log k * (Real.log k / k) = (b n k - k) / k := by
      field_simp
    change -(1:ℝ)/2 < (b n k - k) / Real.log k * (Real.log k / k) at hk
    rw [he, lt_div_iff₀ (by linarith : (0:ℝ) < k)] at hk
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 hlarge
  have bound (k : ℕ) (hk : N ≤ k) : b n (k+2) ≤ b n (N+2) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hpos : 0 < b n (k+2) :=
        lt_of_le_of_lt (by positivity) (hN (k+2) (by omega))
      change b n (k+3) ≤ _
      rw [b, abs_of_pos hpos]
      exact (sub_le_self _ (sq_nonneg _)).trans ih
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop N).and
    (hn.eventually (eventually_gt_atTop (2 * b n (N+2))))).exists
  have := hN (k+2) (by omega)
  push_cast at this
  change 2 * b n (N+2) < (k : ℝ) at hk'
  linarith [bound k hk]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635_c2.main) := by
  intro h
  obtain ⟨L,hL⟩ := (h 2 le_rfl).2
  exact no_limit 2 L hL
