import OMAStatements.S_mo_374989_c2
open OMA.S_mo_374989_c2 Filter Topology Set
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_374989_c2.main := by
  intro m n A b f g x₀ C h₀ hg
  let a : Fin m → Vec n := fun i => WithLp.toLp 2 (A i)
  have closed : IsClosed C := by
    change IsClosed {x : Vec n | ∀ i, ⟪a i, x⟫ ≤ b i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have cv : Convex ℝ C := by
    intro x hx y hy r s hr hs hrs i
    change ⟪a i, r • x + s • y⟫ ≤ b i
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      _ ≤ r * b i + s * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hr) (mul_le_mul_of_nonneg_left (hy i) hs)
      _ = _ := by rw [← add_mul, hrs, one_mul]
  choose p hp he using fun x : Vec n =>
    exists_norm_eq_iInf_of_complete_convex (K := C) ⟨x₀, h₀⟩ closed.isComplete cv (x - g x)
  let d := fun x => p x - x
  have ep (x) : x + d x = p x := by unfold d; abel

  have proj (x) := (norm_eq_iInf_iff_real_inner_le_zero cv (hp x)).mp (he x)
  have desc (x) (hx : x ∈ C) : ⟪g x, d x⟫ ≤ -‖d x‖ ^ 2 := by
    have h := proj x x hx
    rw [show x - g x - p x = -(g x + d x) by unfold d; abel,
        show x - p x = -d x by unfold d; abel,
        inner_neg_left, inner_neg_right, neg_neg, inner_add_left,
        real_inner_self_eq_norm_sq] at h
    linarith
  have mem (x) (hx : x ∈ C) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      x + s • d x ∈ C := cv.add_smul_sub_mem hx (hp x) hs
  have line (x) (hx : x ∈ C) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r : ℝ => f (x + r • d x)) ⟪g (x + s • d x), d x⟫ s := by
    have h : HasDerivAt (fun r : ℝ => x + r • d x) (d x) s := by
      simpa using (((hasDerivAt_id' s).smul_const (d x)).const_add x)
    exact (hg _ (mem x hx s hs)).hasFDerivAt.comp_hasDerivAt s h
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [ep]
    exact ⟨hp x, he x⟩
  · intro x hx
    constructor
    · intro hz y hy
      have h := proj x y hy
      rw [← ep, hz, add_zero, show x - g x - x = -g x by abel, inner_neg_left] at h
      exact neg_nonpos.mp h
    · intro h
      have h₁ : 0 ≤ ⟪g x, d x⟫ := h _ (hp x)
      by_contra ne
      have h₂ := sq_pos_of_pos (norm_pos_iff.mpr ne)
      linarith [desc x hx]
  · intro x hx
    have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
      exact ⟨le_of_lt ht, le_of_lt ht'⟩
    by_cases hz : d x = 0
    · filter_upwards [small] with t ht
      exact ⟨mem x hx t ht, by simp [hz]⟩
    have h := (line x hx 0 (by simp)).tendsto_slope_zero_right
    simp only [zero_smul, add_zero, zero_add, smul_eq_mul] at h
    have hlt : ⟪g x, d x⟫ < -(‖d x‖ ^ 2) / 2 := by
      linarith [desc x hx, sq_pos_of_pos (norm_pos_iff.mpr hz)]
    filter_upwards [small, self_mem_nhdsWithin, h.eventually (gt_mem_nhds hlt)]
      with t ht ht' hval
    refine ⟨mem x hx t ht, ?_⟩
    change t⁻¹ * (f (x + t • d x) - f x) < _ at hval
    have h' := (inv_mul_lt_iff₀ (show 0 < t from ht')).mp hval
    linarith
  · intro L hL lip t ht ht₁ hLt X
    have step (k : ℕ) : X (k+1) = X k + t • d (X k) :=
      Function.iterate_succ_apply' _ _ _
    have feas (k : ℕ) : X k ∈ C := by
      induction k with
      | zero => exact h₀
      | succ k ih => rw [step]; exact mem _ ih t ⟨ht.le, ht₁⟩
    have dec (k : ℕ) : f (X (k+1)) ≤ f (X k) - t / 2 * ‖d (X k)‖ ^ 2 := by
      rw [step]
      let x := X k
      have hx : x ∈ C := feas k
      have sub (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc (0 : ℝ) 1 :=
        ⟨hs.1, hs.2.trans ht₁⟩
      obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope
        (fun r : ℝ => f (x + r • d x)) (fun r => ⟪g (x + r • d x), d x⟫) ht
        (fun r hr => (line x hx r (sub r hr)).continuousAt.continuousWithinAt)
        (fun r hr => line x hx r (sub r (Ioo_subset_Icc_self hr)))
      simp only [zero_smul, add_zero, sub_zero] at eq
      have bound := lip _ (mem x hx s (sub s (Ioo_subset_Icc_self hs))) x hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at bound
      have hi := (real_inner_le_norm (g (x + s • d x) - g x) (d x)).trans
        (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
      rw [inner_sub_left] at hi
      have ls : 2 * L * s ≤ 1 :=
        (mul_le_mul_of_nonneg_left hs.2.le (by positivity : 0 ≤ 2 * L)).trans hLt
      have hder : ⟪g (x + s • d x), d x⟫ ≤ -(‖d x‖ ^ 2) / 2 := by
        linarith [desc x hx, mul_le_mul_of_nonneg_right ls (sq_nonneg ‖d x‖)]
      rw [eq, div_le_iff₀ ht] at hder
      change f (x + t • d x) ≤ f x - t / 2 * ‖d x‖ ^ 2
      linarith
    refine ⟨fun k => ⟨feas k, dec k⟩, ?_⟩
    intro B hB
    have summ : Summable (fun k => ‖d (X k)‖ ^ 2) := by
      apply summable_of_sum_range_le (c := (f x₀ - B) / (t / 2)) (fun i => sq_nonneg _)
      intro k
      rw [le_div_iff₀ (by positivity : 0 < t / 2)]
      have tel (j : ℕ) :
          (∑ i ∈ Finset.range j, ‖d (X i)‖ ^ 2) * (t / 2) ≤ f x₀ - f (X j) := by
        induction j with
        | zero => simp [X]
        | succ j ih => rw [Finset.sum_range_succ]; linarith [dec j]
      exact (tel k).trans (sub_le_sub_left (hB _ (feas k)) _)
    exact ⟨summ, by simpa using summ.tendsto_atTop_zero.sqrt⟩
