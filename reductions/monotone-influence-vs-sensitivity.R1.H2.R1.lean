import OMAReductions.R_monotone_influence_vs_sensitivity_R1

-- Credit: @iKzN

/-!
Reduce the Servedio bound to counting incidences in a hypergraph.
A two-bit selector makes a monotone rule self-dual. Its winning
coalitions contain small intersecting certificates, and every
two-colouring has a monochromatic certificate. H3 concerns only
integer counts, with no unspecified multiplicative constant.

The constant-free form is motivated by composing a self-dual rule
on disjoint blocks. Such a rule is balanced, so the first-level sum
multiplies while the maximum sensitivity is submultiplicative.
-/

namespace OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1
open OMA.S_monotone_influence_vs_sensitivity Finset

/-- Add two selector bits. On the two mixed settings use the
original rule and its dual. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : Cube n → Bool), Monotone f → 0 < maxSens f →
    ∃ g : Cube (n+2) → Bool, Monotone g ∧
      (∀ x, g (fun i => !(x i)) = !(g x)) ∧ maxSens g ≤ maxSens f + 1 ∧
      (∑ i : Fin (n+2), ∑ x : Cube (n+2),
        (if g x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)) =
      4 * (2 : ℝ)^n + 2 * ∑ i : Fin n, ∑ x : Cube n,
        (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)

/-- Extract a bounded-rank family of winning certificates. -/
def H2 : Prop :=
  ∀ (n : ℕ) (g : Cube n → Bool), Monotone g →
    (∀ x, g (fun i => !(x i)) = !(g x)) →
    ∃ A : Finset (Finset (Fin n)),
      (∀ e ∈ A, e.card ≤ maxSens g) ∧
      (∀ e ∈ A, ∀ d ∈ A, ∃ i ∈ e, i ∈ d) ∧
      (∀ x : Cube n, ∃ e ∈ A, ∃ b : Bool, ∀ i ∈ e, x i = b) ∧
      ∀ x : Cube n, g x = true ↔ ∃ e ∈ A, ∀ i ∈ e, x i = true

/-- W is the family of colourings with an all-true edge.
P counts incidences of true vertices in W, including those
outside the monochromatic edges. -/
def H3 : Prop :=
  ∃ q : ℕ, 2 ≤ q ∧ ∀ (n r : ℕ) (A : Finset (Finset (Fin n))),
    (∀ e ∈ A, e.card ≤ r) →
    (∀ e ∈ A, ∀ d ∈ A, ∃ i ∈ e, i ∈ d) →
    (∀ x : Cube n, ∃ e ∈ A, ∃ b : Bool, ∀ i ∈ e, x i = b) →
    let W := univ.filter (fun x : Cube n => ∃ e ∈ A, ∀ i ∈ e, x i = true)
    let P := ∑ x ∈ W, (univ.filter (fun i => x i = true)).card
    (4 * P - 2 * n * W.card)^q ≤ r^(q-1) * (2^n)^q

lemma zero_sum {n : ℕ} (f : Cube n → Bool) (h : maxSens f = 0) :
    (∑ i : Fin n, ∑ x : Cube n,
      (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)) = 0 := by
  apply sum_eq_zero
  intro i _
  let flip := fun (x : Cube n) (j : Fin n) => if j = i then !(x j) else x j
  have inv : Function.Involutive flip := by
    intro x
    funext j
    by_cases hj : j = i <;> simp [flip,hj]
  have same (x : Cube n) : f (flip x) = f x := by
    by_contra bad
    have pos : 0 < sens f x :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
    exact (ne_of_gt (pos.trans_le (le_sup (mem_univ x) : sens f x ≤ maxSens f))) h
  let a := fun x : Cube n => (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)
  have neg (x) : a (flip x) = -a x := by
    unfold a
    rw [same]
    cases xval : x i <;> simp [flip,xval]
  have s := Equiv.sum_comp (Function.Involutive.toPerm flip inv) a
  change (∑ x, a (flip x)) = ∑ x, a x at s
  simp only [neg,sum_neg_distrib] at s
  change ∑ x, a x = 0
  linarith

lemma total_margin {n : ℕ} (g : Cube n → Bool) (W : Finset (Cube n))
    (cover : ∀ x : Cube n, x ∈ W ↔ g x = true) :
    (∑ i : Fin n, ∑ x : Cube n,
      (if g x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)) =
    4 * (∑ x ∈ W, ((univ.filter (fun i => x i = true)).card : ℝ)) -
      2 * n * W.card := by
  let w := fun x : Cube n => ∑ i : Fin n, if x i then (1 : ℝ) else -1
  have tot : ∑ x, w x = 0 := by
    have z := zero_sum (n:=n) (fun _ => true) (by simp [maxSens,sens])
    simp only [if_true,one_mul] at z
    unfold w
    rw [sum_comm]
    exact z
  have s (x : Cube n) : w x = 2 * (univ.filter (fun i => x i = true)).card - (n:ℝ) := by
    have point (i : Fin n) : (if x i then (1 : ℝ) else -1) =
        2 * (if x i then (1 : ℝ) else 0) - 1 := by cases x i <;> norm_num
    unfold w
    simp only [point,sum_sub_distrib,← mul_sum,sum_boole]
    simp
  have step (x : Cube n) : (if g x then (1 : ℝ) else -1) * w x =
      2 * (if x ∈ W then w x else 0) - w x := by
    simp only [cover]
    cases g x <;> norm_num
    ring
  rw [sum_comm]
  simp only [← mul_sum]
  change (∑ x, (if g x then (1 : ℝ) else -1) * w x) = _
  simp only [step,sum_sub_distrib,← mul_sum,tot,sub_zero,← sum_filter]
  rw [show univ.filter (fun x => x ∈ W) = W by ext; simp]
  simp only [s,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

lemma power_bound {n q r m k : ℕ} (hq : 2 ≤ q)
    (b : (m - k)^q ≤ r^(q-1) * (2^n)^q) :
    (m:ℝ) - k ≤ (r:ℝ)^(((q-1:ℕ):ℝ) / q) * 2^n := by
  have hn : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have l : (m:ℝ) - k ≤ ((m-k:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show m ≤ m-k+k by omega)
  refine l.trans (le_of_pow_le_pow_left₀ (n:=q) (by omega) (by positivity) ?_)
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg r),div_mul_cancel₀ _ hn.ne',
    Real.rpow_natCast]
  exact_mod_cast b

theorem main : H1 → H2 → H3 → OMA.R_monotone_influence_vs_sensitivity_R1.H2 := by
  intro lift core count
  obtain ⟨q,hq,bound⟩ := count
  let δ : ℝ := ((q-1:ℕ):ℝ) / q
  have hn : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hd : 0 < δ := div_pos (by exact_mod_cast (show 0 < q-1 by omega)) hn
  have dl : δ < 1 := (div_lt_one hn).mpr (by exact_mod_cast (show q-1 < q by omega))
  refine ⟨2 * 2^δ,δ,by positivity,hd,dl,?_⟩
  intro n f mono
  by_cases z : maxSens f = 0
  · rw [zero_sum f z,zero_div]
    positivity
  obtain ⟨g,mg,dual,small,amount⟩ := lift n f mono (Nat.pos_of_ne_zero z)
  obtain ⟨A,rank,meet,color,repr⟩ := core _ g mg dual
  let W := univ.filter (fun x : Cube (n+2) => ∃ e ∈ A, ∀ i ∈ e, x i = true)
  have cover (x) : x ∈ W ↔ g x = true := by simp only [W,mem_filter,mem_univ,true_and,repr]
  have est := power_bound hq (bound _ _ A rank meet color)
  have val := total_margin g W cover
  rw [amount] at val
  change (((4 * ∑ x ∈ W, (univ.filter (fun i => x i = true)).card : ℕ) : ℝ) -
    ((2 * (n+2) * W.card : ℕ) : ℝ)) ≤ (maxSens g : ℝ)^δ * 2^(n+2) at est
  push_cast at est val
  have s : (maxSens g : ℝ) ≤ 2 * maxSens f := by
    exact_mod_cast (show maxSens g ≤ 2 * maxSens f by omega)
  have b := est.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) s hd.le) (by positivity))
  rw [Real.mul_rpow (by norm_num) (by positivity),pow_add] at b
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [b,val,show (0:ℝ) < 2^n by positivity]

end OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1
