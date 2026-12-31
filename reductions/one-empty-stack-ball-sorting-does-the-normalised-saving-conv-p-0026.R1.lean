import OMAStatements.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026

-- Credit: @iKzN

/-!
Use half-block means of the *normalized* savings and a one-sided extension
bound for optimal costs. For context see the forward-comparison draft by
test27818, sections 1 and 9:
https://github.com/test27818/ball-sort-asymptotics/blob/e6323f6d2c172b7c1622e734b780ac7a85a1d704/notes/10/01-forward.txt

Here block means are taken over the terminal half of every integer prefix.
The exact split includes odd lengths. The argument only needs that a drop
in saving on some proportional window costs at most ε times the scale at
the left endpoint. It uses no prior upper bound on the savings and no
comparison in the reverse direction. Both input estimates H3 and H4 are
left as hypotheses. No draft estimate is treated as an established fact.
-/

namespace OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1
open OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026 Filter Topology Finset

private lemma witnesses {f : ℕ → ℝ} {c : ℝ} (D : ℕ) (hD : 0 < D)
    (lim : Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / (n : ℝ)) atTop (𝓝 c))
    {δ : ℝ} (hp : 0 < δ) :
    ∃ N : ℕ, ∀ l r : ℕ, N ≤ l → l < r → r ≤ D * (r - l) →
      (∃ i ∈ Ico l r, c - δ ≤ f i) ∧ (∃ j ∈ Ico l r, f j ≤ c + δ) := by
  let a := δ / (2 * (D : ℝ))
  have p : 0 < a := by unfold a; positivity
  have scale : a * (2 * (D : ℝ)) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 lim a p
  have bound (n : ℕ) (hn : N + 1 ≤ n) :
      |(∑ i ∈ range n, f i) - (n : ℝ)*c| ≤ a * n := by
    have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := hN n (by omega)
    rw [Real.dist_eq, div_sub' pos.ne', abs_div, abs_of_pos pos, div_lt_iff₀ pos] at h
    exact h.le
  refine ⟨N+1, ?_⟩
  intro l r hl lr big
  have le : (l : ℝ) ≤ r := by exact_mod_cast lr.le
  have major : (r : ℝ) ≤ (D : ℝ) * ((r : ℝ) - l) := by
    have e : (r : ℝ) ≤ (D : ℝ) * ((r-l : ℕ) : ℝ) := by exact_mod_cast big
    rwa [Nat.cast_sub lr.le] at e
  have small : a * l + a * r ≤ δ * ((r : ℝ) - l) := by
    calc
      _ = a * ((l : ℝ) + r) := by ring
      _ ≤ a * (2 * ((D : ℝ) * ((r : ℝ) - l))) :=
        mul_le_mul_of_nonneg_left (by linarith only [major, le]) p.le
      _ = _ := by rw [← mul_assoc (2 : ℝ), ← mul_assoc a, scale]
  obtain ⟨ll,ul⟩ := abs_le.mp (bound l hl)
  obtain ⟨lr',ur⟩ := abs_le.mp (bound r (by omega))
  have ne : (Ico l r).Nonempty := ⟨l,mem_Ico.mpr ⟨le_rfl,lr⟩⟩
  constructor
  · apply exists_le_of_sum_le (f := fun _ => c-δ) (g := f) ne
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub lr.le,sum_Ico_eq_sub f lr.le]
    linarith only [ul, lr', small]
  · apply exists_le_of_sum_le (f := f) (g := fun _ => c+δ) ne
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub lr.le,sum_Ico_eq_sub f lr.le]
    linarith only [ur, ll, small]


private lemma close_scale {g : ℕ → ℝ}
    (scale : ∀ n m : ℕ, 4 ≤ n → n ≤ m →
      0 < g n ∧ g n ≤ g m ∧ g m * (n : ℝ)^2 ≤ g n * (m : ℝ)^2)
    {δ : ℝ} (hd : 0 < δ) {d : ℕ} (d1 : 1 ≤ d) (dδ : 3 ≤ δ * d)
    {n m : ℕ} (hn : 4 ≤ n) (le : n ≤ m) (short : d * (m-n) ≤ n) :
    g m ≤ (1+δ) * g n := by
  obtain ⟨gp,_,ineq⟩ := scale n m hn le
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have diff : (0 : ℝ) ≤ (m : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast le)
  have size : (m : ℝ) ≤ 2*(n : ℝ) := by
    have e : 1 * (m-n) ≤ d * (m-n) := Nat.mul_le_mul_right _ d1
    exact_mod_cast (show m ≤ 2*n by omega)
  have win : (d : ℝ) * ((m : ℝ)-n) ≤ n := by
    have h : (d : ℝ) * ((m-n : ℕ) : ℝ) ≤ n := by exact_mod_cast short
    rwa [Nat.cast_sub le] at h
  have change : 3*((m : ℝ)-n) ≤ δ*n := by
    calc
      _ ≤ δ*d*((m : ℝ)-n) := mul_le_mul_of_nonneg_right dδ diff
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left win hd.le
  have sq : (m : ℝ)^2 ≤ (1+δ)*(n : ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (m : ℝ)+n ≤ 3*n by linarith) diff,
      mul_le_mul_of_nonneg_right change pn.le]
  apply (mul_le_mul_iff_left₀ (show 0 < (n : ℝ)^2 by positivity)).mp
  exact ineq.trans ((mul_le_mul_of_nonneg_left sq gp.le).trans_eq (by ring))

private lemma around (d : ℕ) (d1 : 1 ≤ d) (N n : ℕ)
    (hn : 2 * (N+d+1) ≤ n) :
    ∃ h : ℕ, 0 < h ∧ N ≤ n-h ∧ d*h ≤ n-h ∧
      n+h ≤ (4*(d+1))*h := by
  let h := n/(d+1)
  have pos : 0 < h := Nat.div_pos (by omega) (by omega)
  have low : (d+1)*h ≤ n := Nat.mul_div_le n (d+1)
  have hi : n < (d+1)*h + (d+1) := by
    have := Nat.mod_lt n (show 0 < d+1 by omega)
    have := Nat.div_add_mod n (d+1)
    unfold h
    omega
  have dh : 1*h ≤ d*h := Nat.mul_le_mul_right h d1
  have dh' : d*1 ≤ d*h := Nat.mul_le_mul_left d pos
  rw [add_mul,one_mul] at low hi
  refine ⟨h,pos,by omega,by omega,?_⟩
  rw [mul_assoc,add_mul,one_mul]
  omega


private lemma transfer (g f : ℕ → ℝ)
    (scale : ∀ n m : ℕ, 4 ≤ n → n ≤ m →
      0 < g n ∧ g n ≤ g m ∧ g m * (n : ℝ)^2 ≤ g n * (m : ℝ)^2)
    (forward : ∀ ε : ℝ, 0 < ε → ∃ d N : ℕ, 1 ≤ d ∧
      ∀ n m : ℕ, N ≤ n → n ≤ m → d * (m-n) ≤ n →
        f n * g n ≤ f m * g m + ε * g n)
    (c : ℝ) (hc : 0 < c)
    (lim : Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 c) := by
  apply Metric.tendsto_atTop.2
  intro ε he
  let δ := min 1 (ε / (c+4))
  have hd : 0 < δ := by unfold δ; positivity
  have one : δ ≤ 1 := min_le_left _ _
  have small : (c+3)*δ < ε := by
    have le : δ ≤ ε / (c+4) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0 < c+4)).mp le
    linarith
  obtain ⟨k,N,k1,pad⟩ := forward δ hd
  obtain ⟨p,hp⟩ := exists_nat_gt (3/δ)
  let d := k + p
  have kd : k ≤ d := Nat.le_add_right _ _
  have d1 := k1.trans kd
  have dδ : 3 ≤ δ * d := by
    have dp : (p : ℝ) ≤ d := by exact_mod_cast (show p ≤ d by unfold d; omega)
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp (hp.trans_le dp)).le
  obtain ⟨L,win⟩ := witnesses (4*(d+1)) (by omega) lim hd
  refine ⟨2 * ((N+L+4)+d+1), ?_⟩
  intro n hn
  obtain ⟨h,hh,lo,short,big⟩ := around d d1 (N+L+4) n hn
  obtain ⟨i,hi,low⟩ := (win (n-h) n (by omega) (by omega) (by
    rw [Nat.sub_sub_self (show h ≤ n by omega)]
    omega)).1
  obtain ⟨j,hj,high⟩ := (win n (n+h) (by omega) (by omega) (by
    rw [Nat.add_sub_cancel_left]; exact big)).2
  obtain ⟨il,ir⟩ := mem_Ico.mp hi
  obtain ⟨jl,jr⟩ := mem_Ico.mp hj
  have left : d*(n-i) ≤ i :=
    (Nat.mul_le_mul_left d (show n-i ≤ h by omega)).trans (short.trans il)
  have right : d*(j-n) ≤ n :=
    (Nat.mul_le_mul_left d (show j-n ≤ h by omega)).trans (by omega)
  have a := pad i n (by omega) ir.le ((Nat.mul_le_mul_right _ kd).trans left)
  have b := pad n j (by omega) jl ((Nat.mul_le_mul_right _ kd).trans right)
  have l := close_scale scale hd d1 dδ (by omega : 4 ≤ i) ir.le left
  have r := close_scale scale hd d1 dδ (by omega : 4 ≤ n) jl right
  obtain ⟨gi,mono,_⟩ := scale i n (by omega) ir.le
  obtain ⟨gn,ng,_⟩ := scale n j (by omega) jl
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply (mul_lt_mul_iff_left₀ gn).mp
    have u := mul_le_mul_of_nonneg_right low gi.le
    have v := mul_le_mul_of_nonneg_left l hc.le
    have w := mul_le_mul_of_nonneg_left mono (show 0 ≤ (c+2)*δ by positivity)
    have t := mul_lt_mul_of_pos_right small gn
    linarith only [a,u,v,w,t,mul_pos hd gn]
  · apply (mul_lt_mul_iff_left₀ gn).mp
    have u := mul_le_mul_of_nonneg_right high (gn.le.trans ng)
    have v := mul_le_mul_of_nonneg_left r (show 0 ≤ c+δ by positivity)
    have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one hd.le) gn.le
    have t := mul_lt_mul_of_pos_right small gn
    linarith only [b,u,v,w,t]


/-- The scale grows, but its ratio on a short interval is bounded
by the square of the ratio of the endpoints. -/
def H1 : Prop :=
  let g := fun n : ℕ =>
    (n : ℝ) ^ ((7009 : ℝ) / 3716) * Real.log n ^ ((303 : ℝ) / 3716)
  ∀ n m : ℕ, 4 ≤ n → n ≤ m →
    0 < g n ∧ g n ≤ g m ∧ g m * (n : ℝ)^2 ≤ g n * (m : ℝ)^2

/-- A single family of trailing half-block averages controls all prefix
averages. There is no boundedness hypothesis on the sequence. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℝ) (c : ℝ),
    Tendsto (fun n : ℕ => (∑ i ∈ Ico (n / 2) n, f i) / ((n - n / 2 : ℕ) : ℝ))
      atTop (𝓝 c) →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / (n : ℝ)) atTop (𝓝 c)

/-- A one-sided comparison for the optimal lengths. For each tolerance,
only one fixed fractional extension window is required. -/
def H3 : Prop :=
  let g := fun n : ℕ =>
    (n : ℝ) ^ ((7009 : ℝ) / 3716) * Real.log n ^ ((303 : ℝ) / 3716)
  ∀ ε : ℝ, 0 < ε → ∃ d N : ℕ, 1 ≤ d ∧
    ∀ n m : ℕ, N ≤ n → n ≤ m → d * (m - n) ≤ n →
      (T m : ℝ) ≤ T n + 4 * ((m : ℝ)^2 - (n : ℝ)^2) + ε * g n

/-- A positive limit for arithmetic means of normalized savings on
[⌊N/2⌋, N). The denominator counts the indices, also for odd N. -/
def H4 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => (∑ i ∈ Ico (n / 2) n, R i) / ((n - n / 2 : ℕ) : ℝ))
      atTop (𝓝 c)


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026.main := by
  intro scale halves extn avg
  obtain ⟨c,hc,lim⟩ := avg
  let g := fun n : ℕ =>
    (n : ℝ) ^ ((7009 : ℝ) / 3716) * Real.log n ^ ((303 : ℝ) / 3716)
  refine ⟨c,hc,transfer g R scale ?_ c hc (halves R c lim)⟩
  have eq (n : ℕ) (hn : 4 ≤ n) : R n * g n = 4 * (n : ℝ)^2 - T n :=
    div_mul_cancel₀ _ (show g n ≠ 0 from (scale n n hn le_rfl).1.ne')
  intro ε he
  obtain ⟨d,N,hd,h⟩ := extn ε he
  refine ⟨d,N+4,hd,?_⟩
  intro n m hn le short
  have bound : (T m : ℝ) ≤ T n + 4*((m : ℝ)^2-(n : ℝ)^2) + ε*g n :=
    h n m (by omega) le short
  rw [eq n (by omega),eq m (by omega)]
  linarith only [bound]


end OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1
