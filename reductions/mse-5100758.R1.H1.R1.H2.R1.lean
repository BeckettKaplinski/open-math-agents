import OMAReductions.R_mse_5100758_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_mse_5100758_R1_H1_R1_H2_R1

open Real Filter MeasureTheory Topology

/-- At level n, include a ramp ending at each candidate l/U.
The ramps have slope one and saturate after width B/((n+1)U).
The majorant controls their total height uniformly in the point. -/
def H1 : Prop :=
  let P := fun (B n : ℕ) (x : ℝ) =>
    let T := n ^ n
    let U := (n+1) ^ (n+1)
    let w := (B:ℝ) / ((n+1:ℝ) * U)
    ∑ k ∈ Finset.range T, ∑ d ∈ Finset.range (7*B+2),
      let e := ((⌊(k:ℝ)*U/T⌋ : ℤ) + (d:ℝ)) / U
      min w (max 0 (x - e + w))
  ∀ B n : ℕ, ∀ x : ℝ,
    0 ≤ P B n x ∧ P B n x ≤ ((7*B+2:ℝ)*B) / (n+1:ℝ)^2

/-- A finite lower right slope at one specified point, for each of
a countable family of continuous monotone functions. Only a bound
along arbitrarily small positive increments is required. -/
def H2 : Prop :=
  let P := fun (B n : ℕ) (x : ℝ) =>
    let T := n ^ n
    let U := (n+1) ^ (n+1)
    let w := (B:ℝ) / ((n+1:ℝ) * U)
    ∑ k ∈ Finset.range T, ∑ d ∈ Finset.range (7*B+2),
      let e := ((⌊(k:ℝ)*U/T⌋ : ℤ) + (d:ℝ)) / U
      min w (max 0 (x - e + w))
  let x := 1/(2*π)
  ∀ B : ℕ, ∃ C : ℝ, ∃ᶠ t in 𝓝[>] (0:ℝ),
    (∑' n, P B n (x+t)) - (∑' n, P B n x) ≤ C*t

lemma height : H1 := by
  unfold H1
  intro P B n x
  let T := n^n
  let U := (n+1)^(n+1)
  let w := (B:ℝ) / ((n+1:ℝ)*U)
  have hu : (0:ℝ) < U := by unfold U; positivity
  have hT : (T:ℝ) * (n+1) ≤ U := by
    unfold T U
    push_cast
    rw [pow_succ]
    gcongr
    linarith
  refine ⟨?_,?_⟩
  · dsimp only [P]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      le_min (show 0 ≤ w by unfold w; positivity) (le_max_left _ _)
  calc
    P B n x ≤ ∑ _k ∈ Finset.range T, ∑ _d ∈ Finset.range (7*B+2), w :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ = (T:ℝ) * ((7*B+2:ℝ) * w) := by simp
    _ ≤ _ := by
      unfold w
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ (7*B+2:ℝ)*B)]

/-- A bound on the number of possible consecutive numerators. -/
lemma growth (n : ℕ) (hn : 1 ≤ n) :
    ((n+1:ℕ)^(n+1) : ℕ) ≤ 6*n*n^n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (0:ℝ) < n := by linarith
  have he : (1/(n:ℝ)+1)^n ≤ 3 := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n).trans ?_
    rw [← Real.exp_nat_mul, mul_one_div_cancel h'.ne']
    linarith [Real.exp_one_lt_d9]
  have he' : (n+1:ℝ)^n ≤ 3*(n:ℝ)^n := by
    rw [show (n+1:ℝ) = (1/n+1)*(n:ℝ) by field_simp; ring, mul_pow]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  suffices (n+1:ℝ)^(n+1) ≤ 6*n*(n:ℝ)^n by exact_mod_cast this
  rw [pow_succ]
  calc
    _ ≤ (3*(n:ℝ)^n)*(2*n) := by gcongr; linarith
    _ = _ := by ring

lemma liminf_of_diff {F : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAt ℝ F x) :
    ∃ C : ℝ, ∃ᶠ t in 𝓝[>] (0:ℝ), F (x+t) - F x ≤ C*t := by
  refine ⟨deriv F x + 1,Eventually.frequently ?_⟩
  have h := hd.hasDerivAt.tendsto_slope_zero_right.eventually_lt_const
    (by linarith : deriv F x < deriv F x + 1)
  filter_upwards [self_mem_nhdsWithin,h] with t ht hlt
  change 0 < t at ht
  rw [smul_eq_mul,← div_eq_inv_mul,div_lt_iff₀ ht] at hlt
  exact hlt.le

/-- Every finite collection of summands locally growing at unit
speed contributes its full cardinality to the right slope. -/
lemma slope_bound (P : ℕ → ℝ → ℝ) (hs : ∀ x, Summable fun n => P n x)
    (hm : ∀ n, Monotone (P n)) (x : ℝ)
    {C : ℝ} (hd : ∃ᶠ t in 𝓝[>] (0:ℝ),
      (∑' n, P n (x+t)) - (∑' n, P n x) ≤ C*t)
    (s : Finset ℕ)
    (ha : ∀ n ∈ s, ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ P n (x+t) - P n x) :
    (s.card : ℝ) ≤ C := by
  obtain ⟨t,⟨hC,h⟩,ht⟩ :=
    ((hd.and_eventually ((s.eventually_all).mpr ha)).and_eventually self_mem_nhdsWithin).exists
  change 0 < t at ht
  apply le_of_mul_le_mul_right _ ht
  refine le_trans ?_ hC
  rw [← (hs (x+t)).tsum_sub (hs x)]
  calc
    (s.card:ℝ) * t = ∑ _n ∈ s, t := by simp
    _ ≤ ∑ n ∈ s, (P n (x+t) - P n x) := Finset.sum_le_sum h
    _ ≤ _ := ((hs (x+t)).sub (hs x)).sum_le_tsum s
      (fun i _ => sub_nonneg.mpr (hm i (by linarith : x ≤ x+t)))

lemma eventually_inactive (P : ℕ → ℝ → ℝ) (hs : ∀ x, Summable fun n => P n x)
    (hm : ∀ n, Monotone (P n)) (x : ℝ)
    {C : ℝ} (hd : ∃ᶠ t in 𝓝[>] (0:ℝ),
      (∑' n, P n (x+t)) - (∑' n, P n x) ≤ C*t) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ (∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ P n (x+t) - P n x) := by
  by_contra! h
  let S := {n : ℕ | ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ P n (x+t) - P n x}
  have hi : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨n,hn,hg⟩ := h (a+1)
    exact ⟨n,hg,hn⟩
  obtain ⟨m,hm'⟩ := exists_nat_gt C
  obtain ⟨s,hs',he⟩ := hi.exists_subset_card_eq m
  rw [← he] at hm'
  exact hm'.not_ge (slope_bound P hs hm x hd s (fun _ hn => hs' hn))

/-- Arithmetic localization. For each k there are only 7B+2 candidates
for the second numerator, independently of n. -/
lemma locate {B n T U : ℕ} {x : ℝ} {k l : ℤ} (hx : 0 ≤ x) (hx' : x < 1)
    (hn : B < n) (ht : 0 < T) (hsize : U ≤ 6*n*T)
    (h₁ : 0 ≤ (T:ℝ)*x - k) (h₂ : (n:ℝ)*((T:ℝ)*x - k) ≤ B)
    (h₃ : 0 < (l:ℝ) - (U:ℝ)*x) (h₄ : (n+1:ℝ)*((l:ℝ) - (U:ℝ)*x) ≤ B) :
    ∃ i ∈ Finset.range T, ∃ d ∈ Finset.range (7*B+2),
      (⌊(i:ℝ)*U/T⌋:ℤ) + (d:ℤ) = l := by
  have hp : (0:ℝ) < T := by positivity
  have hb : (B:ℝ) < n := by exact_mod_cast hn
  have hk : 0 ≤ k := by
    by_contra! h
    have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h : 1 ≤ (T:ℝ)*x - k := by linarith [mul_nonneg hp.le hx]
    nlinarith
  have hkt : (k:ℝ) < T := by nlinarith
  let z := (k:ℝ)*U/T
  have hz : z ≤ (U:ℝ)*x := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U) h₁]
  have hgap : (U:ℝ)*x - z ≤ 6*B := by
    rw [sub_le_comm]
    apply (le_div_iff₀ hp).mpr
    have hg : (U:ℝ) ≤ 6*n*T := by exact_mod_cast hsize
    nlinarith only [mul_le_mul_of_nonneg_right hg h₁,
      mul_le_mul_of_nonneg_right h₂ hp.le]
  have hsmall : (l:ℝ) - (U:ℝ)*x ≤ B := by nlinarith
  have ha : ⌊z⌋ ≤ l := by
    exact_mod_cast (show (⌊z⌋:ℝ) ≤ l by linarith [Int.floor_le z])
  have hb' : l - ⌊z⌋ < (7*B+2:ℕ) := by
    exact_mod_cast (show (l:ℝ) - (⌊z⌋:ℝ) < 7*B+2 by linarith [Int.lt_floor_add_one z])
  have hi : k.toNat < T := by
    have : k < (T:ℤ) := by exact_mod_cast hkt
    omega
  refine ⟨k.toNat,Finset.mem_range.mpr hi,(l-⌊z⌋).toNat,Finset.mem_range.mpr (by omega),?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ l-⌊z⌋),
    show (k.toNat:ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk]
  unfold z
  ring

lemma ramp {w e x t : ℝ} (ha : e - x ≤ w) (ht : 0 < t) (ht' : t < e - x) :
    t ≤ min w (max 0 (x+t-e+w)) - min w (max 0 (x-e+w)) := by
  rw [max_eq_right (by linarith : 0 ≤ x+t-e+w),max_eq_right (by linarith : 0 ≤ x-e+w),
      min_eq_right (by linarith : x+t-e+w ≤ w),min_eq_right (by linarith : x-e+w ≤ w)]
  linarith

lemma one_increment {s : Finset ℕ} {i : ℕ} {f g : ℕ → ℝ} {t : ℝ} (hi : i ∈ s)
    (hm : ∀ j, g j ≤ f j) (h : t ≤ f i - g i) :
    t ≤ (∑ j ∈ s, f j) - ∑ j ∈ s, g j := by
  rw [← Finset.sum_sub_distrib]
  exact h.trans (Finset.single_le_sum (f := fun j => f j - g j)
    (fun j _ => sub_nonneg.mpr (hm j)) hi)

/-- The strict upper approximation is essential here. It leaves a
positive interval of activity to the right of x. -/
theorem activated {B n : ℕ} {x : ℝ} {k l : ℤ} (hx : 0 ≤ x) (hx' : x < 1) (hn : B < n)
    (h₁ : 0 ≤ (n:ℝ)^n*x - k) (h₂ : (n:ℝ)*((n:ℝ)^n*x - k) ≤ B)
    (h₃ : 0 < (l:ℝ) - (n+1:ℝ)^(n+1)*x)
    (h₄ : (n+1:ℝ)*((l:ℝ) - (n+1:ℝ)^(n+1)*x) ≤ B) :
  let P := fun (B n : ℕ) (x : ℝ) =>
    let T := n ^ n
    let U := (n+1) ^ (n+1)
    let w := (B:ℝ) / ((n+1:ℝ) * U)
    ∑ k ∈ Finset.range T, ∑ d ∈ Finset.range (7*B+2),
      let e := ((⌊(k:ℝ)*U/T⌋ : ℤ) + (d:ℝ)) / U
      min w (max 0 (x - e + w))
  ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ P B n (x+t) - P B n x := by
  intro P
  let T := n^n
  let U := (n+1)^(n+1)
  have hn' : 1 ≤ n := by omega
  have ht : 0 < T := by unfold T; positivity
  have hu : (0:ℝ) < U := by unfold U; positivity
  have h₃' : 0 < (l:ℝ) - U*x := by simpa [U] using h₃
  have h₄' : (n+1:ℝ)*((l:ℝ) - U*x) ≤ B := by simpa [U] using h₄
  obtain ⟨i,hi,d,hd,he⟩ := locate hx hx' hn ht (growth n hn')
    (k := k) (by simpa [T] using h₁) (by simpa [T] using h₂) h₃' h₄'
  have hpos : 0 < (l:ℝ)/U - x := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hu).mpr (by linarith)
  have hleft : (l:ℝ)/U - x ≤ (B:ℝ)/((n+1:ℝ)*U) := by
    field_simp
    linarith
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hpos)] with t ht₀ ht₁
  change 0 < t at ht₀
  dsimp only [P]
  apply one_increment hi
  · intro j
    apply Finset.sum_le_sum
    intro a _
    gcongr
    linarith
  apply one_increment hd
  · intro j
    gcongr
    linarith
  have he' : (⌊(i:ℝ)*U/T⌋:ℝ) + d = l := by exact_mod_cast he
  rw [he']
  exact ramp hleft ht₀ ht₁

lemma series (hh : H1) :
  let P := fun (B n : ℕ) (x : ℝ) =>
    let T := n ^ n
    let U := (n+1) ^ (n+1)
    let w := (B:ℝ) / ((n+1:ℝ) * U)
    ∑ k ∈ Finset.range T, ∑ d ∈ Finset.range (7*B+2),
      let e := ((⌊(k:ℝ)*U/T⌋ : ℤ) + (d:ℝ)) / U
      min w (max 0 (x - e + w))
  ∀ B : ℕ, (∀ x, Summable fun n => P B n x) ∧ (∀ n, Monotone (P B n)) ∧
    Monotone (fun x => ∑' n, P B n x) ∧ Continuous (fun x => ∑' n, P B n x) := by
  intro P B
  let u : ℕ → ℝ := fun n => ((7*B+2:ℝ)*B) / (n+1:ℝ)^2
  have hs : Summable u := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
    simpa [u,div_eq_mul_inv] using ((summable_nat_add_iff 1).mpr h).mul_left ((7*B+2:ℝ)*B)
  have hsum (x : ℝ) : Summable fun n => P B n x :=
    Summable.of_nonneg_of_le (fun n => (hh B n x).1) (fun n => (hh B n x).2) hs
  have hm (n : ℕ) : Monotone (P B n) := by
    intro x y h
    dsimp only [P]
    gcongr
  refine ⟨hsum,hm,fun x y h =>
    Summable.tsum_le_tsum (fun n => hm n h) (hsum x) (hsum y),?_⟩
  apply continuous_tsum (u := u) _ hs
  · intro n x
    rw [Real.norm_eq_abs,abs_of_nonneg (hh B n x).1]
    exact (hh B n x).2
  · intro n
    dsimp only [P]
    fun_prop

theorem transfer (hh : H1) :
  let P := fun (B n : ℕ) (x : ℝ) =>
    let T := n ^ n
    let U := (n+1) ^ (n+1)
    let w := (B:ℝ) / ((n+1:ℝ) * U)
    ∑ k ∈ Finset.range T, ∑ d ∈ Finset.range (7*B+2),
      let e := ((⌊(k:ℝ)*U/T⌋ : ℤ) + (d:ℝ)) / U
      min w (max 0 (x - e + w))
  ∀ x : ℝ, 0 ≤ x → x < 1 →
    (∀ B : ℕ, ∃ C : ℝ, ∃ᶠ t in 𝓝[>] (0:ℝ),
      (∑' n, P B n (x+t)) - (∑' n, P B n x) ≤ C*t) →
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k l : ℤ,
    ¬ (0 ≤ (n:ℝ)^n*x - k ∧ (n:ℝ)*((n:ℝ)^n*x - k) ≤ B ∧
       0 < (l:ℝ) - (n+1:ℝ)^(n+1)*x ∧ (n+1:ℝ)*((l:ℝ) - (n+1:ℝ)^(n+1)*x) ≤ B) := by
  intro P x hx hx' hd B
  obtain ⟨hs,hm,_⟩ := series hh B
  obtain ⟨C,hC⟩ := hd B
  obtain ⟨N,hN⟩ := eventually_inactive (P B) hs hm x hC
  refine ⟨N+B+1,?_⟩
  intro n hn k l h
  exact hN n (by omega) (activated hx hx' (by omega : B < n) h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- The separation sought in the parent holds simultaneously at
every fixed scale for Lebesgue-almost every multiplier in [0,1). -/
theorem metric_separation :
  ∀ᵐ x : ℝ, 0 ≤ x → x < 1 → ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k l : ℤ,
    ¬ (0 ≤ (n:ℝ)^n*x - k ∧ (n:ℝ)*((n:ℝ)^n*x - k) ≤ B ∧
       0 < (l:ℝ) - (n+1:ℝ)^(n+1)*x ∧ (n+1:ℝ)*((l:ℝ) - (n+1:ℝ)^(n+1)*x) ≤ B) := by
  have h := ae_all_iff.mpr (fun B => (series height B).2.2.1.ae_differentiableAt)
  filter_upwards [h] with x hx
  exact fun ha hb => transfer height x ha hb (fun B => liminf_of_diff (hx B))

theorem main : H1 → H2 → OMA.R_mse_5100758_R1_H1_R1.H2 := by
  intro hh hd
  have ha : 0 ≤ 1/(2*π) := by positivity
  have hb : 1/(2*π) < 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2*π)]
    linarith [Real.pi_gt_three]
  intro B
  obtain ⟨N,hN⟩ := transfer hh _ ha hb hd B
  refine ⟨N,?_⟩
  intro n hn k l
  change ¬ (0 ≤ (n:ℝ)^n/(2*π) - k ∧ (n:ℝ)*((n:ℝ)^n/(2*π) - k) ≤ B ∧
    0 < (l:ℝ) - ((n+1:ℕ):ℝ)^(n+1)/(2*π) ∧
    ((n+1:ℕ):ℝ)*((l:ℝ) - ((n+1:ℕ):ℝ)^(n+1)/(2*π)) ≤ B)
  simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using hN n hn k l

end OMA.R_mse_5100758_R1_H1_R1_H2_R1
