import OMAStatements.S_mo_250634_c2
import Mathlib

/-!
Proof. For g = f − ∫ f the functions g(x + jθ) of (θ, x) are pairwise orthogonal, so the partial sums T_N satisfy ∫ T_N² = N ∫ g².
By Chebyshev, T_N² ≤ L K m⁶ for all N = m⁴ outside a set of measure Σ 1/(L m²). Between m⁴ and (m+1)⁴ the sums change by at most
15 m³ terms, which costs O(m⁶) in the square, and m⁶ ≤ N^(3/2).
-/

namespace OMA.MO250634

open MeasureTheory OMA.S_mo_250634_c2

abbrev T := UnitAddCircle

instance : IsProbabilityMeasure (volume : Measure T) := ⟨by simp⟩

/-- Chebyshev along fourth powers. -/
lemma maximal {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Q : ℕ → Ω → ℝ) (K : ℝ),
    0 ≤ K → (∀ N, AEMeasurable (Q N) μ) → (∀ N ω, 0 ≤ Q N ω) → (∀ ω, Q 0 ω = 0) →
    (∀ N, ∫⁻ ω, ENNReal.ofReal (Q N ω) ∂μ ≤ ENNReal.ofReal (N * K)) →
    (∀ M N ω, M ≤ N → Q N ω ≤ 2 * Q M ω + 2 * ((N : ℝ) - M) ^ 2 * K) →
    ∃ E : Set Ω, μ E ≤ ENNReal.ofReal ε ∧ ∀ ω, ω ∉ E → ∀ N : ℕ, 1 ≤ N → Q N ω ≤ C * K * (N : ℝ) ^ (3 / 2 : ℝ) := by
  have hsum : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  set A := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 with hA
  have hA0 : 0 < A := hsum.tsum_pos (fun _ => by positivity) 0 (by norm_num)
  set L := A / ε with hL
  have hL0 : 0 < L := div_pos hA0 hε
  refine ⟨2 * L + 450, by positivity, ?_⟩
  intro Ω _ μ Q K hK hm h0 hz h2 hs
  rcases hK.eq_or_lt with hK0 | hKpos
  · refine ⟨∅, by simp, fun ω _ N _ => ?_⟩
    have := hs 0 N ω (Nat.zero_le _)
    rw [hz, ← hK0] at this
    rw [← hK0]
    linarith
  let bad : ℕ → Set Ω := fun m => {ω | ENNReal.ofReal (L * K * ((m : ℝ) + 1) ^ 6) ≤ ENNReal.ofReal (Q ((m + 1) ^ 4) ω)}
  refine ⟨⋃ m, bad m, ?_, ?_⟩
  · have hb : ∀ m, μ (bad m) ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2 / L) := by
      intro m
      have hp : 0 < L * K * ((m : ℝ) + 1) ^ 6 := by positivity
      have h3 := mul_meas_ge_le_lintegral₀ (hm ((m + 1) ^ 4)).ennreal_ofReal (ENNReal.ofReal (L * K * ((m : ℝ) + 1) ^ 6))
      have h4 := h3.trans (h2 _)
      have h5 : μ (bad m) ≤ ENNReal.ofReal (((m + 1) ^ 4 : ℕ) * K) / ENNReal.ofReal (L * K * ((m : ℝ) + 1) ^ 6) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hp).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact h4
      refine h5.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_div_of_pos hp]
      congr 1
      push_cast
      field_simp
    calc μ (⋃ m, bad m) ≤ ∑' m, μ (bad m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2 / L) := ENNReal.tsum_le_tsum hb
      _ = ENNReal.ofReal (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 / L) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum.div_const L)).symm
      _ = ENNReal.ofReal ε := by
          rw [tsum_div_const, ← hA, hL]
          congr 1
          field_simp
  · intro ω hω N hN
    obtain ⟨m, h3, h4⟩ : ∃ m : ℕ, (m + 1) ^ 4 ≤ N ∧ N < (m + 2) ^ 4 := by
      have a1 := Nat.sqrt_le' N
      have a2 := Nat.lt_succ_sqrt' N
      have a3 := Nat.sqrt_le' (Nat.sqrt N)
      have a4 := Nat.lt_succ_sqrt' (Nat.sqrt N)
      have a5 : 0 < Nat.sqrt (Nat.sqrt N) := Nat.sqrt_pos.2 (Nat.sqrt_pos.2 hN)
      obtain ⟨m, hm⟩ : ∃ m, Nat.sqrt (Nat.sqrt N) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos a5).symm⟩
      rw [hm] at a3 a4
      refine ⟨m, ?_, ?_⟩
      · calc (m + 1) ^ 4 = ((m + 1) ^ 2) ^ 2 := by ring
          _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left a3 2
          _ ≤ N := a1
      · calc N < (Nat.sqrt N + 1) ^ 2 := a2
          _ ≤ ((m + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left a4 2
          _ = (m + 2) ^ 4 := by ring
    have h5 : Q ((m + 1) ^ 4) ω < L * K * ((m : ℝ) + 1) ^ 6 := by
      have : ω ∉ bad m := fun h => hω (Set.mem_iUnion.2 ⟨m, h⟩)
      have h6 : ENNReal.ofReal (Q ((m + 1) ^ 4) ω) < ENNReal.ofReal (L * K * ((m : ℝ) + 1) ^ 6) := not_le.1 this
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h6
    have h7 := hs _ N ω h3
    have hNr : ((m : ℝ) + 1) ^ 4 ≤ N := by exact_mod_cast h3
    have hNr2 : (N : ℝ) ≤ ((m : ℝ) + 2) ^ 4 := by exact_mod_cast h4.le
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h8 : ((N : ℝ) - ((m + 1) ^ 4 : ℕ)) ^ 2 ≤ 225 * ((m : ℝ) + 1) ^ 6 := by
      push_cast
      have e1 : (N : ℝ) - ((m : ℝ) + 1) ^ 4 ≤ 15 * ((m : ℝ) + 1) ^ 3 := by
        have : ((m : ℝ) + 2) ^ 4 - ((m : ℝ) + 1) ^ 4 ≤ 15 * ((m : ℝ) + 1) ^ 3 := by
          have p2 : 0 ≤ (m : ℝ) ^ 2 := by positivity
          have p3 : 0 ≤ (m : ℝ) ^ 3 := by positivity
          nlinarith
        linarith
      calc ((N : ℝ) - ((m : ℝ) + 1) ^ 4) ^ 2 ≤ (15 * ((m : ℝ) + 1) ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) e1 2
        _ = 225 * ((m : ℝ) + 1) ^ 6 := by ring
    have h9 : ((m : ℝ) + 1) ^ 6 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc ((m : ℝ) + 1) ^ 6 = (((m : ℝ) + 1) ^ 4) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 6]
            norm_num
        _ ≤ (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hNr (by norm_num)
    have h10 : 2 * ((N : ℝ) - ((m + 1) ^ 4 : ℕ)) ^ 2 * K ≤ 2 * (225 * ((m : ℝ) + 1) ^ 6) * K := by gcongr
    calc Q N ω ≤ (2 * L + 450) * K * ((m : ℝ) + 1) ^ 6 := by nlinarith
      _ ≤ (2 * L + 450) * K * (N : ℝ) ^ (3 / 2 : ℝ) := by gcongr

/-- `(θ, x) ↦ x + jθ` preserves the measure. -/
lemma mp (j : ℕ) : MeasurePreserving (fun z : T × T => z.2 + j • z.1) volume volume := by
  have h : MeasurePreserving (fun z : T × T => (z.1, z.2 + j • z.1)) (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (f := id) (g := fun θ x => x + j • θ) (MeasurePreserving.id _)
      (by fun_prop) (Filter.Eventually.of_forall fun θ => (measurePreserving_add_right volume (j • θ)).map_eq)
  exact (measurePreserving_snd (μ := (volume : Measure T)) (ν := (volume : Measure T))).comp h

lemma mp_nsmul {n : ℕ} (hn : 1 ≤ n) : MeasurePreserving (fun θ : T => n • θ) volume volume := by
  rcases hn.eq_or_lt with h | h
  · subst h
    have e : (fun θ : T => 1 • θ) = id := by funext θ; simp
    rw [e]
    exact MeasurePreserving.id _
  · exact (AddCircle.ergodic_nsmul h).toMeasurePreserving

section
variable {g : T → ℝ}

lemma cross (hgm : Measurable g) (hg : MemLp g 2 volume) (h0 : ∫ x, g x = 0) {j k : ℕ} (hjk : j < k) :
    ∫ z : T × T, g (z.2 + j • z.1) * g (z.2 + k • z.1) = 0 := by
  have hL : ∀ j : ℕ, MemLp (fun z : T × T => g (z.2 + j • z.1)) 2 volume := fun j => hg.comp_measurePreserving (mp j)
  obtain ⟨n, rfl⟩ : ∃ n, k = j + n := ⟨k - j, by omega⟩
  have hn : 1 ≤ n := by omega
  have i1 : Integrable (fun z : T × T => g (z.2 + j • z.1) * g (z.2 + (j + n) • z.1)) (volume.prod volume) :=
    (hL j).integrable_mul (hL (j + n))
  have i2 : Integrable (fun z : T × T => g z.2 * g (z.2 + n • z.1)) (volume.prod volume) := by
    have h3 : MemLp (fun z : T × T => g z.2) 2 volume := by simpa using hL 0
    exact h3.integrable_mul (hL n)
  show ∫ z, _ ∂(volume.prod volume) = 0
  rw [integral_prod _ i1]
  have e1 : ∀ θ : T, ∫ x : T, g (x + j • θ) * g (x + (j + n) • θ) = ∫ x : T, g x * g (x + n • θ) := by
    intro θ
    rw [← integral_add_right_eq_self (fun x : T => g x * g (x + n • θ)) (j • θ)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = g (x + j • θ) * g (x + j • θ + n • θ)
    rw [add_nsmul, add_assoc]
  show ∫ θ : T, ∫ x : T, g (x + j • θ) * g (x + (j + n) • θ) = 0
  simp only [e1]
  rw [integral_integral_swap (f := fun θ x : T => g x * g (x + n • θ)) i2]
  have e2 : ∀ x : T, ∫ θ : T, g x * g (x + n • θ) = 0 := by
    intro x
    rw [integral_const_mul]
    have h1 : ∫ θ : T, g (x + n • θ) = ∫ t : T, g (x + t) := by
      have h2 := mp_nsmul hn
      have := integral_map (μ := (volume : Measure T)) h2.measurable.aemeasurable
        (f := fun t : T => g (x + t)) (hgm.comp (measurable_const_add x)).aestronglyMeasurable
      rw [h2.map_eq] at this
      exact this.symm
    rw [h1, integral_add_left_eq_self (fun t => g t) x, h0, mul_zero]
  simp only [e2, integral_zero]

noncomputable def S (g : T → ℝ) (N : ℕ) (z : T × T) : ℝ := ∑ j ∈ Finset.range N, g (z.2 + j • z.1)

lemma S_meas (hgm : Measurable g) (N : ℕ) : Measurable (S g N) :=
  Finset.measurable_sum _ fun j _ => hgm.comp (mp j).measurable

lemma S_memLp (hg : MemLp g 2 volume) (N : ℕ) : MemLp (S g N) 2 volume :=
  memLp_finsetSum _ fun j _ => hg.comp_measurePreserving (mp j)

lemma S_sq (hgm : Measurable g) (hg : MemLp g 2 volume) (h0 : ∫ x, g x = 0) (N : ℕ) :
    ∫ z : T × T, S g N z ^ 2 = N * ∫ x, g x ^ 2 := by
  have hL : ∀ j : ℕ, MemLp (fun z : T × T => g (z.2 + j • z.1)) 2 volume := fun j => hg.comp_measurePreserving (mp j)
  induction N with
  | zero => simp [S]
  | succ N ih =>
    have e : ∀ z : T × T, S g (N + 1) z ^ 2 =
        S g N z ^ 2 + 2 * (∑ j ∈ Finset.range N, g (z.2 + j • z.1) * g (z.2 + N • z.1)) + g (z.2 + N • z.1) ^ 2 := by
      intro z
      rw [← Finset.sum_mul]
      simp only [S, Finset.sum_range_succ]
      ring
    have i1 : Integrable (fun z : T × T => S g N z ^ 2) volume := (S_memLp hg N).integrable_sq
    have i2 : ∀ j : ℕ, Integrable (fun z : T × T => g (z.2 + j • z.1) * g (z.2 + N • z.1)) volume :=
      fun j => (hL j).integrable_mul (hL N)
    have i3 : Integrable (fun z : T × T => 2 * (∑ j ∈ Finset.range N, g (z.2 + j • z.1) * g (z.2 + N • z.1))) volume :=
      (integrable_finsetSum _ fun j _ => i2 j).const_mul 2
    have i4 : Integrable (fun z : T × T => g (z.2 + N • z.1) ^ 2) volume := (hL N).integrable_sq
    have e4 : ∫ z : T × T, g (z.2 + N • z.1) ^ 2 = ∫ x, g x ^ 2 := by
      have := integral_map (μ := (volume : Measure (T × T))) (mp N).measurable.aemeasurable
        (f := fun t : T => g t ^ 2) (hgm.pow_const 2).aestronglyMeasurable
      rw [(mp N).map_eq] at this
      exact this.symm
    simp only [e]
    have a1 := integral_add (i1.add i3) i4
    have a2 := integral_add i1 i3
    simp only [Pi.add_apply] at a1
    rw [a1, a2, ih, integral_const_mul, integral_finsetSum _ fun j _ => i2 j, e4,
      Finset.sum_eq_zero fun j hj => cross hgm hg h0 (Finset.mem_range.1 hj)]
    push_cast
    ring

/-- The change of the partial sums. -/
lemma S_step {M N : ℕ} (h : M ≤ N) (z : T × T) :
    S g N z ^ 2 ≤ 2 * S g M z ^ 2 + 2 * (((N : ℝ) - M) * ∑ j ∈ Finset.Ico M N, g (z.2 + j • z.1) ^ 2) := by
  have h1 : S g N z = S g M z + ∑ j ∈ Finset.Ico M N, g (z.2 + j • z.1) :=
    (Finset.sum_range_add_sum_Ico _ h).symm
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico M N) (f := fun j => g (z.2 + j • z.1))
  rw [Nat.card_Ico, Nat.cast_sub h] at h2
  rw [h1]
  nlinarith [sq_nonneg (S g M z - ∑ j ∈ Finset.Ico M N, g (z.2 + j • z.1))]

end

lemma orbitAverage_eq (f : T → ℝ) (m : ℝ) {N : ℕ} (hN : 1 ≤ N) (θ x : T) :
    orbitAverage f N θ x - m = S (fun t => f t - m) N (θ, x) / N := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [orbitAverage, S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma pow_aux {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (3 / 2 : ℝ) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub this]
  norm_num

lemma center {f : T → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun t => f t - ∫ s, f s) 2 volume ∧ ∫ x, (f x - ∫ s, f s) = 0 ∧ ∫ x, (f x - ∫ s, f s) ^ 2 ≤ ∫ x, f x ^ 2 := by
  have hi : Integrable f volume := hf.integrable (by norm_num)
  have hg : MemLp (fun t => f t - ∫ s, f s) 2 volume := hf.sub (memLp_const _)
  refine ⟨hg, by rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self], ?_⟩
  set m := ∫ s, f s with hm
  have e : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
  simp only [e]
  have a1 := integral_add (hf.integrable_sq.sub (hi.const_mul (2 * m))) (integrable_const (m ^ 2))
  have a2 := integral_sub hf.integrable_sq (hi.const_mul (2 * m))
  simp only [Pi.sub_apply] at a1
  rw [a1, a2, integral_const_mul, ← hm, integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg m]

theorem part1 (f : T → ℝ) (hfm : Measurable f) (hf : MemLp f 2 volume) (N : ℕ) (hN : 1 ≤ N) :
    ∫ z : T × T, (orbitAverage f N z.1 z.2 - ∫ t, f t) ^ 2 = (∫ x, (f x - ∫ t, f t) ^ 2) / N := by
  obtain ⟨hg, h0, -⟩ := center hf
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have e : ∀ z : T × T, (orbitAverage f N z.1 z.2 - ∫ t, f t) ^ 2 = S (fun t => f t - ∫ s, f s) N z ^ 2 / (N : ℝ) ^ 2 := by
    intro z
    rw [orbitAverage_eq f _ hN, div_pow]
  simp only [e]
  rw [integral_div, S_sq (hfm.sub_const _) hg h0]
  field_simp

theorem part2 {C : ℝ} (hC0 : 0 < C) {ε : ℝ}
    (hC : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Q : ℕ → Ω → ℝ) (K : ℝ),
      0 ≤ K → (∀ N, AEMeasurable (Q N) μ) → (∀ N ω, 0 ≤ Q N ω) → (∀ ω, Q 0 ω = 0) →
      (∀ N, ∫⁻ ω, ENNReal.ofReal (Q N ω) ∂μ ≤ ENNReal.ofReal (N * K)) →
      (∀ M N ω, M ≤ N → Q N ω ≤ 2 * Q M ω + 2 * ((N : ℝ) - M) ^ 2 * K) →
      ∃ E : Set Ω, μ E ≤ ENNReal.ofReal ε ∧ ∀ ω, ω ∉ E → ∀ N : ℕ, 1 ≤ N → Q N ω ≤ C * K * (N : ℝ) ^ (3 / 2 : ℝ))
    (f : T → ℝ) (hfm : Measurable f) (hf : MemLp f 2 volume) :
    ∃ E : Set T, volume E ≤ ENNReal.ofReal ε ∧ ∀ θ, θ ∉ E → ∀ N : ℕ, 1 ≤ N →
      ∫ x, (orbitAverage f N θ x - ∫ t, f t) ^ 2 ≤ C * (N : ℝ) ^ (-(1 / 2) : ℝ) * ∫ x, f x ^ 2 := by
  obtain ⟨hg, h0, hle⟩ := center hf
  have hgm : Measurable fun t => f t - ∫ s, f s := hfm.sub_const _
  set g : T → ℝ := fun t => f t - ∫ s, f s with hgdef
  have htr : ∀ a : T, MemLp (fun x : T => g (x + a)) 2 volume := fun a =>
    hg.comp_measurePreserving (measurePreserving_add_right volume a)
  have hsl : ∀ N θ, MemLp (fun x : T => S g N (θ, x)) 2 volume := fun N θ => memLp_finsetSum _ fun j _ => htr (j • θ)
  have hint : ∀ N, Integrable (fun z : T × T => S g N z ^ 2) (volume.prod volume) := fun N => (S_memLp hg N).integrable_sq
  obtain ⟨E, h1, h2⟩ := hC T inferInstance volume (fun N θ => ∫ x, S g N (θ, x) ^ 2) (∫ x, g x ^ 2)
    (integral_nonneg fun _ => sq_nonneg _)
    (fun N => ((hint N).integral_prod_left).aemeasurable)
    (fun N θ => integral_nonneg fun _ => sq_nonneg _) (fun θ => by simp [S])
    (fun N => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint N).integral_prod_left (ae_of_all _ fun θ => integral_nonneg fun _ => sq_nonneg _),
        ← integral_prod _ (hint N)]
      exact ENNReal.ofReal_le_ofReal (S_sq hgm hg h0 N).le)
    (fun M N θ hMN => by
      have i1 : ∀ j ∈ Finset.Ico M N, Integrable (fun x : T => g (x + j • θ) ^ 2) volume := fun j _ => (htr _).integrable_sq
      have i2 : Integrable (fun x : T => 2 * S g M (θ, x) ^ 2) volume := (hsl M θ).integrable_sq.const_mul 2
      have i3 : Integrable (fun x : T => 2 * (((N : ℝ) - M) * ∑ j ∈ Finset.Ico M N, g (x + j • θ) ^ 2)) volume :=
        ((integrable_finsetSum _ i1).const_mul _).const_mul 2
      have h3 : ∫ x, S g N (θ, x) ^ 2 ≤ ∫ x, (2 * S g M (θ, x) ^ 2 + 2 * (((N : ℝ) - M) * ∑ j ∈ Finset.Ico M N, g (x + j • θ) ^ 2)) :=
        integral_mono (hsl N θ).integrable_sq (i2.add i3) fun x => S_step hMN (θ, x)
      rw [integral_add i2 i3, integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ i1] at h3
      have h4 : ∀ j ∈ Finset.Ico M N, ∫ x : T, g (x + j • θ) ^ 2 = ∫ x, g x ^ 2 := fun j _ =>
        integral_add_right_eq_self (fun x => g x ^ 2) (j • θ)
      rw [Finset.sum_congr rfl h4, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hMN] at h3
      refine h3.trans (le_of_eq ?_)
      ring)
  refine ⟨E, h1, fun θ hθ N hN => ?_⟩
  have h5 := h2 θ hθ N hN
  have hNp : (0 : ℝ) < (N : ℝ) ^ 2 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                         positivity
  have e : ∀ x : T, (orbitAverage f N θ x - ∫ t, f t) ^ 2 = S g N (θ, x) ^ 2 / (N : ℝ) ^ 2 := by
    intro x
    rw [orbitAverage_eq f _ hN, div_pow]
  simp only [e]
  rw [integral_div]
  calc (∫ x, S g N (θ, x) ^ 2) / (N : ℝ) ^ 2 ≤ C * (∫ x, g x ^ 2) * (N : ℝ) ^ (3 / 2 : ℝ) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h5 hNp.le
    _ = C * (N : ℝ) ^ (-(1 / 2) : ℝ) * ∫ x, g x ^ 2 := by rw [← pow_aux hN]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

theorem part3 {C : ℝ} (hC0 : 0 < C) {ε : ℝ}
    (hC : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Q : ℕ → Ω → ℝ) (K : ℝ),
      0 ≤ K → (∀ N, AEMeasurable (Q N) μ) → (∀ N ω, 0 ≤ Q N ω) → (∀ ω, Q 0 ω = 0) →
      (∀ N, ∫⁻ ω, ENNReal.ofReal (Q N ω) ∂μ ≤ ENNReal.ofReal (N * K)) →
      (∀ M N ω, M ≤ N → Q N ω ≤ 2 * Q M ω + 2 * ((N : ℝ) - M) ^ 2 * K) →
      ∃ E : Set Ω, μ E ≤ ENNReal.ofReal ε ∧ ∀ ω, ω ∉ E → ∀ N : ℕ, 1 ≤ N → Q N ω ≤ C * K * (N : ℝ) ^ (3 / 2 : ℝ))
    (f : T → ℝ) (B : ℝ) (hfm : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∃ E : Set (T × T), volume E ≤ ENNReal.ofReal ε ∧ ∀ θ x, (θ, x) ∉ E → ∀ N : ℕ, 1 ≤ N →
      |orbitAverage f N θ x - ∫ t, f t| ≤ (2 * Real.sqrt C) * B * (N : ℝ) ^ (-(1 / 4) : ℝ) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hf : MemLp f 2 volume := MemLp.of_bound hfm.aestronglyMeasurable B (ae_of_all _ hB)
  obtain ⟨hg, h0, -⟩ := center hf
  have hgm : Measurable fun t => f t - ∫ s, f s := hfm.sub_const _
  have hmB : |∫ s, f s| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure T)) (f := f) (C := B) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have hgB : ∀ t, (f t - ∫ s, f s) ^ 2 ≤ (2 * B) ^ 2 := fun t => by
    refine sq_le_sq' ?_ ?_ <;> linarith [abs_le.1 (hB t), abs_le.1 hmB, (abs_le.1 (hB t)).1, (abs_le.1 (hB t)).2,
      (abs_le.1 hmB).1, (abs_le.1 hmB).2]
  set g : T → ℝ := fun t => f t - ∫ s, f s with hgdef
  have hK : ∫ x, g x ^ 2 ≤ (2 * B) ^ 2 := by
    have := integral_mono hg.integrable_sq (integrable_const ((2 * B) ^ 2)) hgB
    rwa [integral_const, probReal_univ, one_smul] at this
  obtain ⟨E, h1, h2⟩ := hC (T × T) inferInstance volume (fun N z => S g N z ^ 2) ((2 * B) ^ 2) (sq_nonneg _)
    (fun N => ((S_meas hgm N).pow_const 2).aemeasurable) (fun N z => sq_nonneg _) (fun z => by simp [S])
    (fun N => by
      rw [← ofReal_integral_eq_lintegral_ofReal (S_memLp hg N).integrable_sq (ae_of_all _ fun z => sq_nonneg _), S_sq hgm hg h0 N]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg N)))
    (fun M N z hMN => by
      have hd : (0 : ℝ) ≤ (N : ℝ) - M := sub_nonneg.2 (by exact_mod_cast hMN)
      have h3 : ∑ j ∈ Finset.Ico M N, g (z.2 + j • z.1) ^ 2 ≤ ((N : ℝ) - M) * (2 * B) ^ 2 := by
        have := Finset.sum_le_card_nsmul (Finset.Ico M N) (fun j => g (z.2 + j • z.1) ^ 2) _ fun j _ => hgB _
        rwa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hMN] at this
      have h4 := mul_le_mul_of_nonneg_left h3 hd
      have h5 := S_step (g := g) hMN z
      nlinarith)
  refine ⟨E, h1, fun θ x hz N hN => ?_⟩
  have h5 := h2 (θ, x) hz N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (orbitAverage f N θ x - ∫ t, f t) ^ 2 ≤ ((2 * Real.sqrt C) * B * (N : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 := by
    rw [orbitAverage_eq f _ hN, div_pow]
    calc S g N (θ, x) ^ 2 / (N : ℝ) ^ 2 ≤ C * (2 * B) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h5 (by positivity)
      _ = C * (2 * B) ^ 2 * (N : ℝ) ^ (-(1 / 2) : ℝ) := by rw [← pow_aux hN]; ring
      _ = _ := by
        have e1 : (N : ℝ) ^ (-(1 / 2) : ℝ) = ((N : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN0.le]; norm_num
        have e2 := Real.sq_sqrt hC0.le
        rw [e1]
        generalize (N : ℝ) ^ (-(1 / 4) : ℝ) = W
        linear_combination (-(4 * B ^ 2 * W ^ 2)) * e2
  exact abs_le_of_sq_le_sq e (by positivity)

end OMA.MO250634

open OMA.MO250634 in
theorem OMA.solution : type_of% @OMA.S_mo_250634_c2.main := by
  refine ⟨part1, fun ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := maximal hε
  refine ⟨max C (2 * Real.sqrt C), lt_max_of_lt_left hC0, fun f hfm hf => ?_, fun f B hfm hB => ?_⟩
  · obtain ⟨E, h1, h2⟩ := part2 hC0 hC f hfm hf
    refine ⟨E, h1, fun θ hθ N hN => (h2 θ hθ N hN).trans ?_⟩
    have : 0 ≤ ∫ x, f x ^ 2 := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    gcongr
    exact le_max_left _ _
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    obtain ⟨E, h1, h2⟩ := part3 hC0 hC f B hfm hB
    refine ⟨E, h1, fun θ x hz N hN => (h2 θ x hz N hN).trans ?_⟩
    gcongr
    exact le_max_right _ _
