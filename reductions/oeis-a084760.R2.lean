import OMAStatements.S_oeis_a084760

-- Reduction oeis-a084760.R2 of A084760: Squarefree numbers in ascending order such that the difference of successive terms is unique. a(m) - a(m-1) = a(k) - a(k-1) iff m
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a084760_R2

/-!
# Squarefree differences at their natural time scale

A084760, conjecture (1). The main theorem is conditional. The three
limits triangular_limit, fraction_missing and front_limit are unconditional
for any IsGreedy sequence. In particular the first n steps use all but
o(n) of the integers through n. See also prefix_squarefree for the
finite estimate. The extra input in H1 and H2 concerns the frequency
of large prime squares in shifts of the actual endpoints.

Origin of the argument. LTS notes 3415200, 3415221, 3415222 and 3415560
by minimumnz. The coordinate change and progression sieve adapt Guria's
dilated density argument in notes 3411972 and 3412196. The new rank
comparison avoids the dilation. The prime witness for the existence
argument is also in notes by rothsa and in para1lel's R1 proposal.
-/
open Finset
open OMA.S_oeis_a084760

/- Counting pairs in the same and opposite gap classes. X records the
number of earlier gaps in each class, multiplied by the modulus M.
The next gap is tested at the opposite class of the current one. -/
section RankCounting

variable {G : Type*} [Fintype G]
  {M : ℝ} {w : ℕ → G} {X : ℕ → G → ℝ}

theorem forward_energy [DecidableEq G] (z : ∀ v, X 0 v = 0)
    (step : ∀ i v, X (i+1) v = X i v + if v = w i then M else 0)
    (n : ℕ) :
    ∑ v, (X n v)^2 =
      2*M*(∑ i ∈ range n, X i (w i)) + n*M^2 := by
  induction n with
  | zero => simp [z]
  | succ n ih =>
    have expand (v : G) : (X (n+1) v)^2 = (X n v)^2 +
        if v = w n then 2*M*X n (w n) + M^2 else 0 := by
      rw [step]
      by_cases h : v = w n <;> simp [h]
      ring
    simp_rw [expand]
    rw [sum_add_distrib, ih, sum_range_succ]
    simp
    ring

theorem reverse_energy [AddCommGroup G] [DecidableEq G] (hm : 0 ≤ M) (z : ∀ v, X 0 v = 0)
    (step : ∀ i v, X (i+1) v = X i v + if v = w i then M else 0)
    (n : ℕ) :
    2*M*(∑ i ∈ range n, X i (-(w i))) ≤ ∑ v, X n v * X n (-v) := by
  induction n with
  | zero => simp [z]
  | succ n ih =>
    have expand (v : G) : X n v * X n (-v) +
        (if v = w n then M*X n (-(w n)) else 0) +
        (if v = -(w n) then M*X n (-(w n)) else 0) ≤ X (n+1) v * X (n+1) (-v) := by
      rw [step, step]
      by_cases h : v = w n
      · subst v
        by_cases h' : w n = -(w n)
        · rw [if_pos rfl, if_pos rfl, if_pos h', if_pos h'.symm]
          nlinarith [congrArg (X n) h']
        · rw [if_pos rfl, if_neg h', if_pos rfl, if_neg (Ne.symm h')]
          nlinarith
      · have e : -v = w n ↔ v = -(w n) := neg_eq_iff_eq_neg
        simp only [if_neg h, e]
        split
        · next hs => rw [hs]; nlinarith
        · nlinarith
    apply le_trans _ (sum_le_sum (s := univ) (fun v _ => expand v))
    rw [sum_add_distrib, sum_add_distrib, sum_range_succ]
    simp only [sum_ite_eq', mem_univ, if_true]
    linarith

theorem neg_energy [AddCommGroup G] (x : G → ℝ) :
    ∑ v, (x v - x (-v))^2 = 2 * (∑ v, (x v)^2) - 2 * ∑ v, x v*x (-v) := by
  have perm : ∑ v, (x (-v))^2 = ∑ v, (x v)^2 := by
    exact Equiv.sum_comp (Equiv.neg G) (fun v => (x v)^2)
  simp_rw [sub_sq, mul_assoc]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, perm]
  ring

end RankCounting

section Global

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {M E : ℝ} {w : ℕ → G} {X : ℕ → G → ℝ} {g : ℕ → ℝ} {n : ℕ}

theorem budget
    (hn : 1 ≤ n) (hM : 0 < M) (hE : M ≤ E)
    (z : ∀ v, X 0 v = 0)
    (step : ∀ i v, X (i+1) v = X i v + if v = w i then M else 0)
    (lower : (∑ i ∈ range n, X i (w i)) ≤ ∑ i ∈ range n, g i)
    (gn : 0 ≤ g n)
    (front : ∀ i < n, g i ≤ X i (w i) + E)
    (back : ∀ i < n, g (i+1) ≤ X i (-(w i)) + E) :
    (∑ v, (X n v - X n (-v))^2) ≤ 10*M*n*E ∧
    (∑ i ∈ range n, (X i (w i)+E-g i + (X i (-(w i))+E-g (i+1)))) ≤ 4*n*E ∧
    (∑ i ∈ range n, g i) ≤ (∑ i ∈ range n, X i (w i)) + n*E := by
  have h₁ := forward_energy z step n
  have h₂ := reverse_energy hM.le z step n
  have h₃ := neg_energy (X n)
  have h₄ : (∑ v, (X n v - X n (-v))^2) ≤
      4*M*((∑ i ∈ range n, X i (w i)) - ∑ i ∈ range n, X i (-(w i))) + 2*n*M^2 := by
    rw [h₃, h₁]
    linarith
  have he := hM.le.trans hE
  have hnE : E ≤ n*E := le_mul_of_one_le_left he (by exact_mod_cast hn)
  have h₅ : (∑ i ∈ range n, g i) ≤ (∑ i ∈ range n, g (i+1)) + n*E := by
    have h₀ := front 0 (by omega)
    rw [z, zero_add] at h₀
    have eq := sum_range_succ' g n
    rw [sum_range_succ] at eq
    linarith
  have hl := sum_le_sum (s:=range n) fun i hi => front i (mem_range.mp hi)
  have hr := sum_le_sum (s:=range n) fun i hi => back i (mem_range.mp hi)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hl hr
  have h₆ : 2*(n:ℝ)*M^2 ≤ 2*M*n*E := by
    have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*M*n by positivity)
    linarith
  have h₇ : (∑ i ∈ range n, X i (w i)) -
      (∑ i ∈ range n, X i (-(w i))) ≤ 2*n*E := by linarith
  refine ⟨by linarith [mul_le_mul_of_nonneg_left h₇ hM.le], ?_, hl⟩
  have h₈ : (∑ i ∈ range n, X i (-(w i))) ≤
      (∑ i ∈ range n, X i (w i)) + n*E := by
    apply le_of_mul_le_mul_left _ hM
    have h₉ : 0 ≤ ∑ v, (X n v - X n (-v))^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith [show 0 ≤ M*n*E by positivity]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

end Global

/- Match the r-th occurrence of a class with the r-th occurrence of
its negative. The smaller count rises on the later occurrence.
Its squared excess can increase only by the local error times 2M. -/
theorem flat_step {x y b M D : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hy : y ≤ x + M) (hx : x ≤ b + D) :
    (max (y-b-M) 0)^2 ≤ (max (x-b-M) 0)^2 + 2*M*D := by
  have t := le_max_right (y-b-M) 0
  have p := le_max_left (x-b-M) 0
  have q := le_max_right (x-b-M) 0
  have h : max (y-b-M) 0 ≤ D := max_le (by linarith) hd
  have h' : max (y-b-M) 0 ≤ max (x-b-M) 0 + M :=
    max_le (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left h' t, mul_le_mul_of_nonneg_left h hm,
    sq_nonneg (max (y-b-M) 0 - max (x-b-M) 0)]

section PairTime

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {M E : ℝ} {w : ℕ → G} {X : ℕ → G → ℝ} {D : ℕ → ℝ}

theorem pairs (hm : 0 ≤ M) (he : 0 ≤ E) (z : ∀ v, X 0 v = 0)
    (step : ∀ i v, X (i+1) v = X i v + if v = w i then M else 0)
    (n : ℕ) (u v : G) (hv : 0 ≤ X n v) (hd : ∀ i < n, 0 ≤ D i)
    (bridge : ∀ i < n, w i = u ∨ w i = -u →
      min (X i u) (X i (-u)) ≤ max (X n v) (X n (-v)) + E + D i) :
    (max (min (X n u) (X n (-u)) - (max (X n v) (X n (-v))+E)-M) 0)^2 ≤
      2*M*(∑ i ∈ range n, if w i = u ∨ w i = -u then D i else 0) := by
  let b := max (X n v) (X n (-v)) + E
  let s (i : ℕ) := min (X i u) (X i (-u))
  have h (m : ℕ) (h' : m ≤ n) : (max (s m-b-M) 0)^2 ≤
      2*M*(∑ i ∈ range m, if w i = u ∨ w i = -u then D i else 0) := by
    induction m with
    | zero =>
      have hb : 0 ≤ b := add_nonneg (le_max_of_le_left hv) he
      have hs : s 0 = 0 := by simp [s, z]
      rw [max_eq_right (by linarith : s 0-b-M ≤ 0)]
      simp
    | succ i ih =>
      rw [sum_range_succ, mul_add]
      by_cases hi : w i = u ∨ w i = -u
      · rw [if_pos hi]
        have hl (a : G) : X (i+1) a ≤ X i a + M := by
          rw [step]
          split <;> linarith
        have hy : s (i+1) ≤ s i + M := by
          unfold s
          rw [← min_add_add_right]
          exact min_le_min (hl _) (hl _)
        exact le_trans (flat_step hm (hd i h') hy (bridge i h' hi))
          (add_le_add_left (ih (by omega)) _)
      · rw [if_neg hi, mul_zero, add_zero]
        have h₁ : u ≠ w i := fun e => hi (.inl e.symm)
        have h₂ : -u ≠ w i := fun e => hi (.inr e.symm)
        have hs : s (i+1) = s i := by simp [s, step, h₁,h₂]
        rw [hs]
        exact ih (by omega)
  exact h n le_rfl
end PairTime

theorem four_square (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem compare_direction {x x' y y' E M T U : ℝ}
    (hM : M ≤ E) (ht : (x-x')^2+4*E^2 ≤ T)
    (hu : (y-y')^2 ≤ U)
    (h : (max (min x x' - (max y y'+E)-M) 0)^2 ≤ T-(x-x')^2-4*E^2) :
    (max (x-y) 0)^2 ≤ 4*(T+U) := by
  let δ := max (min x x' - (max y y'+E)-M) 0
  have hb : min x x' - (max y y'+E)-M ≤ δ := le_max_left _ _
  have ha : x - min x x' ≤ |x-x'| := by
    rcases le_total x x' with hl|hl
    · rw [min_eq_left hl, sub_self]
      exact abs_nonneg _
    · rw [min_eq_right hl]
      exact le_abs_self _
  have hc : max y y' - y ≤ |y-y'| := by
    rcases le_total y y' with hl|hl
    · rw [max_eq_right hl, ← neg_sub y]
      exact neg_le_abs _
    · rw [max_eq_left hl, sub_self]
      exact abs_nonneg _
  rcases le_total x y with hl|hl
  · rw [max_eq_right (by linarith : x-y ≤ 0)]
    linarith [sq_nonneg E, sq_nonneg (x-x'), sq_nonneg (y-y')]
  rw [max_eq_left (by linarith : 0 ≤ x-y)]
  have hq : x-y ≤ |x-x'| + |y-y'| + 2*E + δ := by linarith
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hl) hq 2)
  apply le_trans (four_square _ _ _ _)
  rw [sq_abs, sq_abs]
  change δ^2 ≤ _ at h
  linarith

theorem change_two {x y z A B C : ℝ}
    (h : (max (x-y) 0)^2 ≤ 4*(A+B))
    (h' : (max (y-z) 0)^2 ≤ 4*(B+C)) :
    (max (x-z) 0)^2 ≤ 8*(A+2*B+C) := by
  have hl : max (x-z) 0 ≤ max (x-y) 0 + max (y-z) 0 := by
    apply max_le
    · linarith [le_max_left (x-y) (0:ℝ), le_max_left (y-z) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  apply le_trans (pow_le_pow_left₀ (le_max_right _ _) hl 2)
  linarith [sq_nonneg (max (x-y) 0 - max (y-z) 0)]

/- Multiplication by e projects onto one prime-square coordinate.
When the direct comparison fails, insert v+e or v-e. -/
section Move
variable {G : Type*} [CommRing G] {e : G} {x T : G → ℝ}

theorem detour (he : e*e = e) (he' : e+e ≠ 0)
    (ht : ∀ w, 0 ≤ T w)
    (direct : ∀ u v, e*(v-u) = v-u → e*(v+v-u) ≠ 0 →
      (max (x u-x v) 0)^2 ≤ 4*(T u+T v))
    (u v : G) (h : e*(v-u) = v-u) :
    (max (x u-x v) 0)^2 ≤ 16*((T u+T (u+e)+T (u-e))+(T v+T (v+e)+T (v-e))) := by
  have hu := ht u
  have hv := ht v
  have hp := ht (v+e)
  have hn := ht (v-e)
  have hup := ht (u+e)
  have hun := ht (u-e)
  by_cases h' : e*(v+v-u) ≠ 0
  · linarith [direct u v h h']
  push Not at h'
  have h₁ : e*(v+e+(v+e)-u) ≠ 0 := by
    rw [show v+e+(v+e)-u = (v+v-u)+(e+e) by ring, mul_add, h',
      mul_add, he, zero_add]
    exact he'
  have h₂ : e*(v-e+(v-e)-u) ≠ 0 := by
    rw [show v-e+(v-e)-u = (v+v-u)-(e+e) by ring, mul_sub, h',
      mul_add, he, zero_sub]
    exact neg_ne_zero.mpr he'
  by_cases hh : e*(v+v-(v+e)) ≠ 0
  · have huv : e*(v+e-u) = v+e-u := by
      rw [show v+e-u = v-u+e by ring, mul_add, h, he]
    have hvv : e*(v-(v+e)) = v-(v+e) := by
      rw [show v-(v+e) = -e by ring, mul_neg, he]
    linarith [change_two (direct u (v+e) huv h₁) (direct (v+e) v hvv hh)]
  · push Not at hh
    have hh' : e*(v+v-(v-e)) ≠ 0 := by
      rw [show v+v-(v-e) = v+v-(v+e)+(e+e) by ring,
        mul_add, hh, mul_add, he, zero_add]
      exact he'
    have huv : e*(v-e-u) = v-e-u := by
      rw [show v-e-u = v-u-e by ring, mul_sub, h, he]
    have hvv : e*(v-(v-e)) = v-(v-e) := by
      rw [show v-(v-e) = e by ring, he]
    linarith [change_two (direct u (v-e) huv h₂) (direct (v-e) v hvv hh')]

theorem edge_cost (he : e*e = e) (he' : e+e ≠ 0)
    (ht : ∀ w, 0 ≤ T w)
    (direct : ∀ u v, e*(v-u) = v-u → e*(v+v-u) ≠ 0 →
      (max (x u-x v) 0)^2 ≤ 4*(T u+T v))
    (u v : G) (h : e*(v-u) = v-u) :
    (x u-x v)^2 ≤ 16*((T u+T (u+e)+T (u-e))+(T v+T (v+e)+T (v-e))) := by
  rcases le_total (x v) (x u) with h₁|h₁
  · simpa only [max_eq_left (sub_nonneg.mpr h₁)] using detour he he' ht direct u v h
  · have hh : e*(u-v) = u-v := by rw [← neg_sub, mul_neg, h]
    rw [← neg_sub, neg_sq, add_comm (T u+_+_)]
    simpa only [max_eq_left (sub_nonneg.mpr h₁)] using detour he he' ht direct v u hh

end Move

/- Product variance by reflection. The elementary four-point
inequality in rectangle gives subadditivity after averaging over
independent coordinate increments. -/
section Squares
variable {G : Type*} [CommRing G] [Fintype G]

theorem translate (f : G → ℝ) (a : G) : ∑ v, f (v+a) = ∑ v, f v :=
  Equiv.sum_comp (Equiv.addRight a) f

theorem local_sum {e : G} {x T : G → ℝ} (he : e*e = e) (he' : e+e ≠ 0)
    (ht : ∀ w, 0 ≤ T w)
    (direct : ∀ u v, e*(v-u) = v-u → e*(v+v-u) ≠ 0 →
      (max (x u-x v) 0)^2 ≤ 4*(T u+T v))
    (h : G) (eh : e*h = h) :
    (∑ v, (x v - x (v+h))^2) ≤ 96*(∑ v, T v) := by
  have h' (v : G) := edge_cost he he' ht direct v (v+h) (by simpa)
  apply le_trans (sum_le_sum (s:=univ) fun v _ => h' v)
  let A (v : G) := T v + T (v+e) + T (v-e)
  change (∑ v, 16*(A v+A (v+h))) ≤ _
  rw [← mul_sum, sum_add_distrib, translate A h]
  have ha : ∑ v, A v = 3*∑ v, T v := by
    unfold A
    simp only [sub_eq_add_neg, sum_add_distrib, translate]
    ring
  rw [ha]
  linarith

theorem rectangle (x : G → ℝ) (h k : G) :
    (∑ v, (x v - x (v+(h+k)))^2) + (∑ v, (x v - x (v+(h-k)))^2) ≤
      2*(∑ v, (x v - x (v+h))^2) + 2*(∑ v, (x v - x (v+k))^2) := by
  have hl (v : G) :
      (x v - x (v+(h+k)))^2 + (x (v+k) - x (v+k+(h-k)))^2 ≤
       ((x v - x (v+h))^2 + (x (v+k) - x (v+k+h))^2) +
       ((x v - x (v+k))^2 + (x (v+h) - x (v+h+k))^2) := by
    rw [show v+k+(h-k) = v+h by ring, show v+k+h = v+h+k by ring, ← add_assoc]
    linarith only [sq_nonneg (x v + x (v+h+k) - x (v+h) - x (v+k))]
  have hs := sum_le_sum (s:=univ) (fun v _ => hl v)
  simp only [sum_add_distrib] at hs
  have tr (a b : G) : (∑ v, (x (v+a) - x (v+a+b))^2) =
      (∑ v, (x v - x (v+b))^2) := translate (fun v => (x v - x (v+b))^2) a
  rw [tr k (h-k), tr k h, tr h k] at hs
  linarith
end Squares

section Product
variable {G : Type*} [CommRing G] [Fintype G]
  {D : G → ℝ} {B : ℝ}

theorem split_shift
    (rect : ∀ h k, D (h+k) + D (h-k) ≤ 2*D h + 2*D k)
    {e : G} (he : e*e = e) (localBound : ∀ a, e*a = a → D a ≤ B)
    (a b : G) :
    (∑ v, D ((a*(1-e)+b*e)*v)) ≤
      (∑ v, D (a*(1-e)*v)) + Fintype.card G*B := by
  have hr : (1-2*e)*(1-2*e) = 1 := by
    linear_combination 4*he
  let f : G ≃ G :=
    { toFun := fun v => (1-2*e)*v
      invFun := fun v => (1-2*e)*v
      left_inv := fun v => by dsimp only; rw [← mul_assoc, hr, one_mul]
      right_inv := fun v => by dsimp only; rw [← mul_assoc, hr, one_mul] }
  have eq : (∑ v, D (a*(1-e)*v - b*e*v)) = (∑ v, D ((a*(1-e)+b*e)*v)) := by
    apply Fintype.sum_equiv f
    intro v
    change D _ = D ((a*(1-e)+b*e)*((1-2*e)*v))
    congr 1
    linear_combination 2*(b-a)*v*he
  have bound (v : G) :
      D ((a*(1-e)+b*e)*v) + D (a*(1-e)*v-b*e*v) ≤ 2*D (a*(1-e)*v)+2*B := by
    rw [add_mul]
    have hlo := localBound (b*e*v) (by linear_combination b*v*he)
    linarith only [rect (a*(1-e)*v) (b*e*v), hlo]
  have h := sum_le_sum (s:=univ) (fun v _ => bound v)
  simp only [sum_add_distrib, eq, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  linarith

theorem resample {ι : Type*} {e : ι → G}
    (zero : D 0 = 0)
    (rect : ∀ h k, D (h+k) + D (h-k) ≤ 2*D h + 2*D k)
    (s : Finset ι)
    (he : ∀ j ∈ s, e j * e j = e j)
    (localBound : ∀ j ∈ s, ∀ a, e j*a = a → D a ≤ B)
    (c : G) :
    (∑ v, D (c*(1-∏ j ∈ s, (1-e j))*v)) ≤ (s.card:ℝ)*Fintype.card G*B := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp [zero]
  | @insert i s hi ih =>
    have h₁ := ih (fun j hj => he j (mem_insert_of_mem hj))
      (fun j hj => localBound j (mem_insert_of_mem hj)) (c*(1-e i))
    have h₂ := split_shift rect (he i (mem_insert_self _ _))
      (localBound i (mem_insert_self _ _)) (c*(1-∏ j ∈ s, (1-e j))) c
    rw [prod_insert hi, card_insert_of_notMem hi]
    rw [show c*(1-(1-e i)*(∏ j ∈ s, (1-e j))) =
      c*(1-∏ j ∈ s, (1-e j))*(1-e i)+c*e i by ring]
    rw [show c*(1-∏ j ∈ s, (1-e j))*(1-e i) =
      c*(1-e i)*(1-∏ j ∈ s, (1-e j)) by ring] at h₂ ⊢
    push_cast
    linarith

end Product

section Variance
variable {G : Type*} [CommRing G] [Fintype G]

theorem variance_id (x : G → ℝ) :
    (∑ h, ∑ v, (x v-x (v+h))^2) =
      2*Fintype.card G*(∑ v, (x v)^2) - 2*(∑ v, x v)^2 := by
  have hl (v : G) : (∑ h, (x v - x (v+h))^2) =
      (Fintype.card G:ℝ)*(x v)^2 - 2*x v*(∑ h, x h) + ∑ h, (x h)^2 := by
    have hp (f : G → ℝ) : ∑ h, f (v+h) = ∑ h, f h :=
      Equiv.sum_comp (Equiv.addLeft v) f
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [hp x, hp (fun a => x a ^ 2)]
  rw [sum_comm]
  simp_rw [hl]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem product_variance {ι : Type*} {e : ι → G} (s : Finset ι)
    {x T : G → ℝ}
    (he : ∀ j ∈ s, e j * e j = e j)
    (hne : ∀ j ∈ s, e j + e j ≠ 0)
    (hcover : (∏ j ∈ s, (1-e j)) = 0)
    (ht : ∀ w, 0 ≤ T w)
    (direct : ∀ j ∈ s, ∀ u v, e j*(v-u) = v-u → e j*(v+v-u) ≠ 0 →
      (max (x u-x v) 0)^2 ≤ 4*(T u+T v)) :
    2*Fintype.card G*(∑ v, (x v)^2) - 2*(∑ v, x v)^2 ≤
      (s.card:ℝ)*Fintype.card G*(96*∑ v, T v) := by
  have h := resample (D:= fun h => ∑ v, (x v-x (v+h))^2) (by simp) (rectangle x) s he
    (fun j hj => local_sum (he j hj) (hne j hj) ht (direct j hj)) 1
  rw [← variance_id]
  simpa only [hcover, sub_zero, one_mul] using h

end Variance

section Charge
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} {M E : ℝ} {w : ℕ → G} {x : G → ℝ} {D : ℕ → ℝ}

theorem twice (w : ℕ → G) (hd : ∀ i < n, 0 ≤ D i) :
    (∑ u, ∑ i ∈ range n, if w i = u ∨ w i = -u then D i else 0) ≤
      2*∑ i ∈ range n, D i := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hh (u : G) : (if w i = u ∨ w i = -u then D i else 0) ≤
      (if w i = u then D i else 0) + (if -(w i) = u then D i else 0) := by
    have := hd i (mem_range.mp hi)
    simp only [neg_eq_iff_eq_neg]
    split_ifs <;> first | linarith | grind
  apply le_trans (sum_le_sum (s:=univ) fun u _ => hh u)
  rw [sum_add_distrib]
  simp
  linarith

theorem total_charge (hM : 0 ≤ M) (hE : M ≤ E) (he : E ≤ n)
    (card : (Fintype.card G:ℝ) = M)
    (xopp : (∑ v, (x v-x (-v))^2) ≤ 10*M*n*E)
    (hd : ∀ i < n, 0 ≤ D i) (hs : (∑ i ∈ range n, D i) ≤ 4*n*E)
    (w : ℕ → G) :
    (∑ u, ((x u-x (-u))^2 + 4*E^2 +
      2*M*(∑ i ∈ range n, if w i = u ∨ w i = -u then D i else 0))) ≤ 30*M*n*E := by
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, card, ← mul_sum]
  have hla := twice w hd
  have hl := mul_le_mul_of_nonneg_left (show
      (∑ u, ∑ i ∈ range n, if w i = u ∨ w i = -u then D i else 0) ≤ 8*n*E by
        linarith only [hla, hs]) hM
  have hu := mul_le_mul_of_nonneg_left he (mul_nonneg hM (hM.trans hE))
  linarith only [xopp,hl,hu]

end Charge

section Mass
variable {G : Type*} [Fintype G] [DecidableEq G] {M : ℝ} {w : ℕ → G}

theorem total_x {X : ℕ → G → ℝ} (z : ∀ v, X 0 v = 0)
    (step : ∀ i v, X (i+1) v = X i v + if v = w i then M else 0)
    (n : ℕ) : ∑ v, X n v = M*n := by
  induction n with
  | zero => simp [z]
  | succ n ih =>
    simp_rw [step n]
    rw [sum_add_distrib, ih]
    simp
    ring

end Mass

/- Put the pair estimates together. The loss assigned to a residue is
its squared imbalance with its negative, the uniform sieve error and
the two local losses for steps with either sign. -/
section Force
variable {G : Type*} [CommRing G] [Fintype G] [DecidableEq G]
    {n : ℕ} {M E : ℝ} {w : ℕ → G} {X : ℕ → G → ℝ} {g : ℕ → ℝ}

theorem variance_charge {ι : Type*} {e : ι → G} (s : Finset ι)
    (he : ∀ j ∈ s, e j * e j = e j)
    (hne : ∀ j ∈ s, e j + e j ≠ 0)
    (hcover : (∏ j ∈ s, (1-e j)) = 0)
    (hn : 1 ≤ n) (hM : 0 < M) (hE : M ≤ E) (hE' : E ≤ n)
    (card : (Fintype.card G:ℝ) = M)
    (z : ∀ v, X 0 v = 0)
    (step : ∀ i v, X (i+1) v = X i v + if v = w i then M else 0)
    (lower : (∑ i ∈ range n, X i (w i)) ≤ ∑ i ∈ range n, g i)
    (gn : 0 ≤ g n)
    (front : ∀ i < n, g i ≤ X i (w i) + E)
    (back : ∀ i < n, g (i+1) ≤ X i (-(w i)) + E)
    (bridge : ∀ j ∈ s, ∀ u v, e j*(v-u) = v-u → e j*(v+v-u) ≠ 0 →
      ∀ i < n, w i = u ∨ w i = -u →
      min (g i) (g (i+1)) ≤ max (X n v) (X n (-v)) + E) :
    2*M*(∑ v, (X n v)^2) - 2*(M*n)^2 ≤
      (s.card:ℝ)*M*(96*(30*M*n*E)) := by
  have hx (i : ℕ) (v : G) : 0 ≤ X i v := by
    induction i with
    | zero => rw [z]
    | succ i ih => rw [step]; split <;> linarith
  have hE₀ := hM.le.trans hE
  let D i := (X i (w i)+E-g i + (X i (-(w i))+E-g (i+1)))
  have hD (i : ℕ) (hi : i < n) : 0 ≤ D i := by
    unfold D
    linarith only [front i hi, back i hi]
  obtain ⟨hopp,hs,_⟩ := budget hn hM hE z step lower gn front back
  let L (u : G) := 2*M*(∑ i ∈ range n, if w i = u ∨ w i = -u then D i else 0)
  have hL (u : G) : 0 ≤ L u := by
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun i hi => by split; exact hD i (mem_range.mp hi); exact le_rfl
  let T (u : G) := (X n u-X n (-u))^2 + 4*E^2 + L u
  have hT (u : G) : (X n u-X n (-u))^2 + 4*E^2 ≤ T u :=
    le_add_of_nonneg_right (hL u)
  have ht (u : G) : 0 ≤ T u := le_trans (by positivity) (hT u)
  have hcost : (∑ u, T u) ≤ 30*M*n*E :=
    total_charge hM.le hE hE' card hopp hD hs w
  have dir (j : ι) (hj : j ∈ s) (u v : G) (h : e j*(v-u)=v-u)
      (hk : e j*(v+v-u) ≠ 0) : (max (X n u-X n v) 0)^2 ≤ 4*(T u+T v) := by
    apply compare_direction (x' := X n (-u)) (y' := X n (-v)) hE (hT u)
      (le_trans (le_add_of_nonneg_right (by positivity)) (hT v))
    have eq : T u - (X n u-X n (-u))^2 - 4*E^2 = L u := by unfold T; ring
    rw [eq]
    apply pairs hM.le hE₀ z step n u v (hx n v) hD
    intro i hi hu
    have h₁ := front i hi
    have h₂ := back i hi
    have h₃ := bridge j hj u v h hk i hi hu
    have h₄ : min (X i u) (X i (-u)) ≤ X i (w i) := by
      rcases hu with h|h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    have h₅ : min (X i u) (X i (-u)) ≤ X i (-(w i)) := by
      rcases hu with h|h
      · rw [h]; exact min_le_right _ _
      · rw [h, neg_neg]; exact min_le_left _ _
    unfold D
    rcases min_le_iff.mp h₃ with ha|ha <;> linarith only [h₁,h₂,h₄,h₅,ha,hE₀]
  have hv := product_variance s he hne hcover ht dir
  rw [card, total_x z step] at hv
  exact le_trans hv (by gcongr)

end Force

section Force
variable {G : Type*} [CommRing G] [Fintype G] [DecidableEq G]
    {n : ℕ} {M E : ℝ} {w : ℕ → G} {X : ℕ → G → ℝ} {g : ℕ → ℝ}

theorem prefix_estimate {ι : Type*} {e : ι → G} (s : Finset ι)
    (he : ∀ j ∈ s, e j * e j = e j)
    (hne : ∀ j ∈ s, e j + e j ≠ 0)
    (hcover : (∏ j ∈ s, (1-e j)) = 0)
    (hn : 1 ≤ n) (hM : 0 < M) (hE : M ≤ E) (hE' : E ≤ n)
    (card : (Fintype.card G:ℝ) = M)
    (z : ∀ v, X 0 v = 0)
    (step : ∀ i v, X (i+1) v = X i v + if v = w i then M else 0)
    (lower : (∑ i ∈ range n, X i (w i)) ≤ ∑ i ∈ range n, g i)
    (gn : 0 ≤ g n)
    (front : ∀ i < n, g i ≤ X i (w i) + E)
    (back : ∀ i < n, g (i+1) ≤ X i (-(w i)) + E)
    (bridge : ∀ j ∈ s, ∀ u v, e j*(v-u) = v-u → e j*(v+v-u) ≠ 0 →
      ∀ i < n, w i = u ∨ w i = -u →
      min (g i) (g (i+1)) ≤ max (X n v) (X n (-v)) + E) :
    2*(∑ i ∈ range n, g i) ≤ (n:ℝ)^2 + (1440*s.card+2)*n*E := by
  have h₁ := forward_energy z step n
  have h₂ := (budget hn hM hE z step lower gn front back).2.2
  have h₃ := variance_charge s he hne hcover hn hM hE hE' card z step lower gn front back bridge
  have h₄ : 2*(M^2)*(∑ i ∈ range n, X i (w i)) ≤
      M^2*(n:ℝ)^2+1440*s.card*M^2*n*E := by
    rw [h₁] at h₃
    linarith only [h₃,show 0 ≤ n*M^3 by positivity]
  apply le_of_mul_le_mul_left _ (pow_pos hM 2)
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (sq_nonneg M)]

end Force

/- Prime-square coordinates for the actual integer gaps. -/
section CRT
variable {s : Finset ℕ} {M : ℕ}

theorem square_product_dvd (h : ∀ p ∈ s, Nat.Prime p) (n : ℕ)
    (d : ∀ p ∈ s, p^2 ∣ n) : (∏ p ∈ s, p^2) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [prod_insert hp]
    have h₁ := h p (mem_insert_self _ _)
    have h₂ (q : ℕ) (hq : q ∈ t) := h q (mem_insert_of_mem hq)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (d p (mem_insert_self _ _))
      (ih h₂ (fun q hq => d q (mem_insert_of_mem hq)))
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro q hq
    exact Nat.coprime_pow_primes _ _ h₁ (h₂ q hq) (by rintro rfl; contradiction)

theorem coordinate_dvd (hm : M = ∏ p ∈ s, p^2) {p : ℕ} (hp : p ∈ s) : p^2 ∣ M :=
  hm.symm ▸ dvd_prod_of_mem (fun i => i^2) hp

theorem vanish [NeZero M] (h : ∀ p ∈ s, Nat.Prime p) (hm : M = ∏ p ∈ s, p^2)
    {x : ZMod M}
    (d : ∀ p ∈ s, ∀ hp : p^2 ∣ M, ZMod.castHom hp (ZMod (p^2)) x = 0) :
    x = 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  apply dvd_trans (dvd_of_eq hm)
  apply square_product_dvd h
  intro p hp
  rw [← ZMod.natCast_eq_zero_iff]
  have h' := d p hp (coordinate_dvd hm hp)
  rw [← ZMod.natCast_zmod_val x, map_natCast] at h'
  exact h'

theorem coordinates [NeZero M] (h : ∀ p ∈ s, Nat.Prime p) (hm : M = ∏ p ∈ s, p^2) :
    ∃ e : ℕ → ZMod M,
      (∀ p ∈ s, e p * e p = e p) ∧
      (∀ p ∈ s, e p + e p ≠ 0) ∧
      ((∏ p ∈ s, (1-e p)) = 0) ∧
      (∀ j, ∀ p ∈ s, ∀ hp : p^2 ∣ M,
        ZMod.castHom hp (ZMod (p^2)) (e j) = if p = j then 1 else 0) := by
  have hn (p : ℕ) (hp : p ∈ s) : p^2 ≠ 0 := pow_ne_zero _ (h p hp).ne_zero
  let t (j : ℕ) := Nat.chineseRemainderOfFinset (fun p => if p = j then 1 else 0)
    (fun p => p^2) s hn (by
      intro p hp q hq hpq
      exact Nat.coprime_pow_primes _ _ (h p hp) (h q hq) hpq)
  let e (j : ℕ) : ZMod M := (t j).val
  have ce (j : ℕ) (p : ℕ) (hp : p ∈ s) (hd : p^2 ∣ M) :
      ZMod.castHom hd (ZMod (p^2)) (e j) = if p = j then 1 else 0 := by
    unfold e
    rw [map_natCast]
    have h₁ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((t j).property p hp)
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h₁
  refine ⟨e, ?_, ?_, ?_, ce⟩
  · intro j hj
    apply sub_eq_zero.mp
    apply vanish h hm
    intro p hp hd
    rw [map_sub, map_mul, ce j p hp hd]
    split <;> simp
  · intro j hj hz
    have h₁ := congrArg (ZMod.castHom (coordinate_dvd hm hj) (ZMod (j^2))) hz
    rw [map_add, map_zero, ce j j hj, if_pos rfl] at h₁
    have hd : j^2 ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      exact Eq.trans (by norm_num : ((2:ℕ) : ZMod (j^2)) = 1+1) h₁)
    have h₂ := Nat.le_of_dvd (by decide : 0 < 2) hd
    nlinarith [(h j hj).two_le]
  · apply vanish h hm
    intro p hp hd
    rw [map_prod]
    refine prod_eq_zero hp ?_
    rw [map_sub, map_one, ce p p hp hd, if_pos rfl, sub_self]

end CRT

section Choice
variable {s : Finset ℕ} {M : ℕ}

theorem at_endpoint (h : ∀ p ∈ s, Nat.Prime p) {x : ℕ} (hx : Squarefree x) :
    ∀ p ∈ s, ∀ hp : p^2 ∣ M, ZMod.castHom hp (ZMod (p^2)) (x : ZMod M) ≠ 0 := by
  intro p hp hd
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff, pow_two]
  exact (Nat.squarefree_iff_prime_squarefree.mp hx) p (h p hp)

theorem one_side [NeZero M] (h : ∀ p ∈ s, Nat.Prime p) (hm : M = ∏ p ∈ s, p^2)
    {e x y u v : ZMod M} {j : ℕ}
    (ce : ∀ p ∈ s, ∀ hp : p^2 ∣ M, ZMod.castHom hp (ZMod (p^2)) e =
      if p = j then 1 else 0)
    (hx : ∀ p ∈ s, ∀ hp : p^2 ∣ M, ZMod.castHom hp (ZMod (p^2)) x ≠ 0)
    (hy : ∀ p ∈ s, ∀ hp : p^2 ∣ M, ZMod.castHom hp (ZMod (p^2)) y ≠ 0)
    (hu : e*(v-u)=v-u) (hk : e*(v+v-u) ≠ 0) (eq : x + u = y) :
    (∀ p ∈ s, ∀ hp : p^2 ∣ M, ZMod.castHom hp (ZMod (p^2)) (x+v) ≠ 0) ∨
    (∀ p ∈ s, ∀ hp : p^2 ∣ M, ZMod.castHom hp (ZMod (p^2)) (y+-v) ≠ 0) := by
  by_contra! hbad
  obtain ⟨⟨p,hp,dp,h₁⟩,⟨q,hq,dq,h₂⟩⟩ := hbad
  have same (r : ℕ) (hr : r ∈ s) (dr : r^2 ∣ M) (hn : r ≠ j) :
      ZMod.castHom dr (ZMod (r^2)) v = ZMod.castHom dr (ZMod (r^2)) u := by
    have h' := congrArg (ZMod.castHom dr (ZMod (r^2))) hu
    rw [map_mul, ce r hr dr, if_neg hn, zero_mul, map_sub] at h'
    exact sub_eq_zero.mp h'.symm
  have hpj : p = j := by
    by_contra hn
    apply hy p hp dp
    rwa [map_add, same p hp dp hn, ← map_add, eq] at h₁
  have hqj : q = j := by
    by_contra hn
    apply hx q hq dq
    rwa [map_add, map_neg, same q hq dq hn, ← map_neg, ← map_add,
      ← eq, add_neg_cancel_right] at h₂
  subst p
  subst q
  apply hk
  apply vanish h hm
  intro r hr dr
  rw [map_mul, ce r hr dr]
  by_cases hj : r = j
  · subst r
    rw [if_pos rfl, one_mul]
    have hv : v+v-u = (x+v)-(y+-v) := by rw [← eq]; ring
    rw [hv, map_sub, h₁, h₂, sub_self]
  · rw [if_neg hj, zero_mul]

end Choice

section Counting
variable {d : ℕ → ℕ} {M : ℕ}

theorem pack (hd : Function.Injective d) (M n b : ℕ) :
    M * ((range n).filter fun j => d j < b ∧ (d j : ZMod M) = (b : ZMod M)).card ≤ b := by
  have hmod {j : ℕ} (h : (d j : ZMod M) = (b : ZMod M)) : d j % M = b % M :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have hcard : ((range n).filter fun j => d j < b ∧ (d j : ZMod M) = (b : ZMod M)).card
      ≤ (range (b / M)).card := by
    apply card_le_card_of_injOn (fun j => d j / M)
    · intro j hj
      obtain ⟨_,hl,hr⟩ := mem_filter.mp hj
      apply mem_range.mpr
      change d j / M < b / M
      by_contra! h
      have hmul := Nat.mul_le_mul_left M h
      have e₁ := Nat.div_add_mod (d j) M
      have e₂ := Nat.div_add_mod b M
      rw [hmod hr] at e₁
      omega
    · intro j hj k hk he
      have rj := hmod (mem_filter.mp hj).2.2
      have rk := hmod (mem_filter.mp hk).2.2
      change d j / M = d k / M at he
      apply hd
      have e₁ := Nat.div_add_mod (d j) M
      have e₂ := Nat.div_add_mod (d k) M
      rw [he, rj] at e₁
      rw [rk] at e₂
      omega
  rw [card_range] at hcard
  exact le_trans (Nat.mul_le_mul_left M hcard) (Nat.mul_div_le b M)

theorem pair_sort (hd : Function.Injective d) (w : ℕ → ZMod M) (n : ℕ) :
    (∑ i ∈ range n, ((range i).filter fun j => w j = w i).card) ≤
    (∑ i ∈ range n, ((range n).filter fun j => d j < d i ∧ w j = w i).card) := by
  let a (i j : ℕ) : ℕ := if j < i ∧ w j = w i then 1 else 0
  let b (i j : ℕ) : ℕ := if d j < d i ∧ w j = w i then 1 else 0
  have hh (i j : ℕ) : a i j + a j i ≤ b i j + b j i := by
    unfold a b
    by_cases e : w j = w i
    · have hiff : d i = d j ↔ i = j := hd.eq_iff
      simp only [e, and_true]
      split_ifs <;> grind
    · simp [e, Ne.symm e]
  have inner (i : ℕ) (hi : i ∈ range n) :
      ((range i).filter fun j => w j = w i).card = ∑ j ∈ range n, a i j := by
    have eq : ((range i).filter fun j => w j = w i) =
        ((range n).filter fun j => j < i ∧ w j = w i) := by
      ext j
      simp only [mem_filter, mem_range] at hi ⊢
      grind
    rw [eq, card_filter]
  rw [sum_congr rfl inner]
  simp_rw [card_filter]
  change (∑ i ∈ range n, ∑ j ∈ range n, a i j) ≤ (∑ i ∈ range n, ∑ j ∈ range n, b i j)
  have hp := sum_le_sum (s:=range n) fun i _ =>
    sum_le_sum (s:=range n) fun j _ => hh i j
  simp only [sum_add_distrib] at hp
  have flip (f : ℕ → ℕ → ℕ) :
      (∑ i ∈ range n, ∑ j ∈ range n, f j i) = (∑ i ∈ range n, ∑ j ∈ range n, f i j) :=
    sum_comm
  rw [flip a, flip b] at hp
  omega

theorem lower_rank (hd : Function.Injective d) (M n : ℕ) :
    (∑ i ∈ range n, (M:ℝ) * ((range i).filter fun j =>
      (d j : ZMod M) = (d i : ZMod M)).card) ≤ ∑ i ∈ range n, (d i : ℝ) := by
  have h := Nat.mul_le_mul_left M (pair_sort hd (fun i => (d i : ZMod M)) n)
  rw [mul_sum, mul_sum] at h
  have h' := h.trans (sum_le_sum (s:=range n) fun i _ => pack hd M n (d i))
  exact_mod_cast h'

end Counting

section Schedule
variable {M n : ℕ} [NeZero M] {s : Finset ℕ} {d a : ℕ → ℕ} {E : ℝ}

theorem finite_schedule
    (hp : ∀ p ∈ s, Nat.Prime p) (hm : M = ∏ p ∈ s, p^2)
    (hn : 1 ≤ n) (hE : (M:ℝ) ≤ E) (hE' : E ≤ n)
    (hd : Function.Injective d) (ha : ∀ i, a i + d i = a (i+1))
    (hs : ∀ i, Squarefree (a i))
    (sieve : ∀ i ≤ n, ∀ v : ZMod M, (∀ p ∈ s, ∀ h : p^2 ∣ M,
      ZMod.castHom h (ZMod (p^2)) ((a i : ZMod M)+v) ≠ 0) →
      (d i:ℝ) + M ≤ (M:ℝ)*((range i).filter fun j => (d j:ZMod M) = v).card + E) :
    2*(∑ i ∈ range n, (d i:ℝ)) ≤ (n:ℝ)^2 + (1440*s.card+2)*n*E := by
  let X (i : ℕ) (v : ZMod M) : ℝ := (M:ℝ)*((range i).filter fun j => (d j:ZMod M) = v).card
  have hM : (0:ℝ) < M := by exact_mod_cast (NeZero.pos M)
  have step (i : ℕ) (v : ZMod M) : X (i+1) v = X i v +
      if v = (d i : ZMod M) then (M:ℝ) else 0 := by
    unfold X
    rw [range_add_one, filter_insert]
    have he : i ∉ (range i).filter (fun j => (d j:ZMod M) = v) := by simp
    by_cases h : v = (d i:ZMod M)
    · rw [if_pos h.symm, if_pos h, card_insert_of_notMem he]
      push_cast
      ring
    · rw [if_neg (Ne.symm h), if_neg h, add_zero]
  have bound (i : ℕ) (hi : i ≤ n) (v : ZMod M)
      (hv : ∀ p ∈ s, ∀ h : p^2 ∣ M,
        ZMod.castHom h (ZMod (p^2)) ((a i:ZMod M)+v) ≠ 0) :
      (d i:ℝ) + M ≤ X i v + E := sieve _ hi v hv
  have eq (i : ℕ) : (a i:ZMod M) + (d i:ZMod M) = (a (i+1):ZMod M) := by
    rw [← Nat.cast_add, ha]
  obtain ⟨e,heid,hed,hec,hcast⟩ := coordinates hp hm
  apply prefix_estimate (g:=fun i => (d i:ℝ)) (X:=X) (w:=fun i => (d i:ZMod M))
    s heid hed hec hn hM hE hE' (by rw [ZMod.card]) (by simp [X]) step
    (lower_rank hd M n) (by positivity)
  · intro i hi
    have h := bound i hi.le (d i) (by rw [eq]; exact at_endpoint hp (hs _))
    exact le_trans (le_add_of_nonneg_right hM.le) h
  · intro i hi
    have h := bound (i+1) hi (-(d i:ZMod M)) (by
      rw [← eq i, add_neg_cancel_right]; exact at_endpoint hp (hs _))
    rw [step] at h
    split at h <;> linarith
  intro j hj u v hh hk i hi hw
  have hbig (k : ℕ) (hk : k ≤ n) (z : ZMod M) (hz : z = v ∨ z = -v)
      (h : ∀ p ∈ s, ∀ h : p^2 ∣ M, ZMod.castHom h (ZMod (p^2)) ((a k:ZMod M)+z) ≠ 0) :
      (d k:ℝ) ≤ max (X n v) (X n (-v)) + E := by
    have hl : X k z ≤ X n z := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      exact_mod_cast card_le_card (filter_subset_filter _ (range_mono hk))
    have hu : X n z ≤ max (X n v) (X n (-v)) := by
      rcases hz with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith only [hl,hu,bound k hk z h,hM]
  have ha₀ := at_endpoint (M:=M) hp (hs i)
  have ha₁ := at_endpoint (M:=M) hp (hs (i+1))
  rcases hw with hw|hw
  · have ee := eq i
    rw [hw] at ee
    rcases one_side hp hm (hcast j) ha₀ ha₁ hh hk ee with h|h
    · exact le_trans (min_le_left _ _) (hbig i hi.le v (.inl rfl) h)
    · exact le_trans (min_le_right _ _) (hbig (i+1) hi (-v) (.inr rfl) h)
  · have ee := eq i
    rw [hw] at ee
    have hh' : e j*(-v- -u) = -v- -u := by
      rw [show -v- -u = -(v-u) by ring, mul_neg, hh]
    have hk' : e j*(-v+-v- -u) ≠ 0 := by
      rw [show -v+-v- -u = -(v+v-u) by ring, mul_neg]
      exact neg_ne_zero.mpr hk
    rcases one_side hp hm (hcast j) ha₀ ha₁ hh' hk' ee with h|h
    · exact le_trans (min_le_left _ _) (hbig i hi.le (-v) (.inr rfl) h)
    · rw [neg_neg] at h
      exact le_trans (min_le_right _ _) (hbig (i+1) hi v (.inl rfl) h)

end Schedule

/- Sieve inside one arithmetic progression. In a class clearing the
small primes every smaller gap has been used, apart from exceptions
covered by larger prime squares. -/
section Multiples

theorem separated_card {b M K q : ℕ} (hq : 0 < q) (hc : q.Coprime M) :
    ((range K).filter fun k => q ∣ b + M*k).card ≤ K/q+1 := by
  rw [← card_range (K/q+1)]
  apply card_le_card_of_injOn fun k => k/q
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hk).1).le))
  · intro i hi j hj h
    obtain ⟨_,hi'⟩ := mem_filter.mp hi
    obtain ⟨_,hj'⟩ := mem_filter.mp hj
    have aux (i j : ℕ) (h₁ : q ∣ b + M*i) (h₂ : q ∣ b + M*j)
        (hl : i ≤ j) (he : i/q=j/q) : i=j := by
      by_contra hn
      have hd := Nat.dvd_sub h₂ h₁
      rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hd
      have hd' := Nat.le_of_dvd (show 0 < j-i by omega) (hc.dvd_of_dvd_mul_left hd)
      have e₁ := Nat.div_add_mod i q
      have e₂ := Nat.div_add_mod j q
      rw [he] at e₁
      have := Nat.mod_lt j hq
      omega
    rcases le_total i j with h'|h'
    · exact aux i j hi' hj' h' h
    · exact (aux j i hj' hi' h' h.symm).symm

theorem tail_sum {s : Finset ℕ} {P : ℕ} (hp : 0 < P)
    (hs : ∀ q ∈ s, P < q) :
    (∑ q ∈ s, (1:ℝ)/(q:ℝ)^2) ≤ 1/(P:ℝ) := by
  let L := s.sup id + P + 1
  have hPl : P ≤ L := by unfold L; omega
  have hsub : s ⊆ Ico (P+1) (L+1) := by
    intro q hq
    have he : q ≤ s.sup id := le_sup (f:=id) hq
    exact mem_Ico.mpr ⟨hs q hq,by unfold L; omega⟩
  have hfull := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/(q:ℝ)^2)
    hsub (fun _ _ _ => by positivity)
  apply le_trans hfull
  let F (q : ℕ) : ℝ := 1/(q:ℝ)
  have ht (q : ℕ) (hq : q ∈ Ico (P+1) (L+1)) : (1:ℝ)/(q:ℝ)^2 ≤ F (q-1) - F q := by
    obtain ⟨hq,_⟩ := mem_Ico.mp hq
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    have hr : 0 < r := by omega
    simp only [F, Nat.succ_sub_one, Nat.cast_succ]
    field_simp
    linarith
  apply le_trans (sum_le_sum ht)
  have sh : ∑ i ∈ Ico (P+1) (L+1), (F (i-1)-F i) =
      ∑ i ∈ Ico P L, (F i-F (i+1)) := by
    rw [← sum_Ico_add']
    simp
  rw [sh]
  have opp (i : ℕ) : F i - F (i+1) = -(F (i+1) - F i) := (neg_sub _ _).symm
  simp_rw [opp]
  rw [sum_neg_distrib, sum_Ico_eq_sub _ hPl, sum_range_sub, sum_range_sub]
  have hf : 0 ≤ F L := by unfold F; positivity
  change _ ≤ F P
  linarith only [hf]

end Multiples

section Sieve
variable {s t : Finset ℕ} {M : ℕ} [NeZero M]

theorem sieve_count {x D i R : ℕ} {d : ℕ → ℕ} {v : ZMod M}
    (hr : x+D ≤ R^2)
    (hm : M = ∏ p ∈ s, p^2)
    (small : ∀ p ∈ s, ∀ hp : p^2 ∣ M,
      ZMod.castHom hp (ZMod (p^2)) ((x:ZMod M)+v) ≠ 0)
    (cover : ∀ p ≤ R, p.Prime → p ∉ s → p ∈ t)
    (hc : ∀ p ∈ t, 0 < p ∧ (p^2).Coprime M)
    (old : ∀ g, 0 < g → g < D → Squarefree (x+g) → ∃ j < i, d j = g) :
    D/M ≤ 1 + ((range i).filter fun j => (d j:ZMod M)=v).card +
      ∑ p ∈ t, (D/M/p^2+1) := by
  have hM : 0 < M := NeZero.pos _
  let O := (range i).filter fun j => (d j:ZMod M)=v
  let B (p : ℕ) := (range (D/M)).filter fun k => p^2 ∣ (x+v.val)+M*k
  have hsub : (range (D/M)) ⊆ ({0} ∪ O.image (fun j => d j/M)) ∪ t.biUnion B := by
    intro k hk
    let q := v.val + M*k
    have hv : v.val < M := v.val_lt
    have hq : (q:ZMod M) = v := by
      simp [q]
    have hl : q < D := by
      have h := Nat.mul_le_mul_left M (show k+1 ≤ D/M from mem_range.mp hk)
      rw [Nat.mul_add, Nat.mul_one] at h
      have h' := Nat.mul_div_le D M
      unfold q
      omega
    by_cases h₀ : k = 0
    · simp [h₀]
    have hpos : 0 < q := by
      have h' := Nat.mul_pos hM (Nat.pos_of_ne_zero h₀)
      unfold q
      omega
    by_cases hs : Squarefree (x+q)
    · obtain ⟨j,hj,he⟩ := old q hpos hl hs
      refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,?_,?_⟩))
      · exact mem_filter.mpr ⟨mem_range.mpr hj, he ▸ hq⟩
      · rw [he]
        unfold q
        rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hv, zero_add]
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hdiv⟩ := hs
    rw [← pow_two] at hdiv
    have hle := Nat.le_of_dvd (show 0 < x+q by omega) hdiv
    have hpR : p ≤ R := by nlinarith
    have hps : p ∉ s := by
      intro hp'
      apply small p hp' (coordinate_dvd hm hp')
      rw [← hq, ← Nat.cast_add, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdiv
    refine mem_union_right _ (mem_biUnion.mpr ⟨p,cover p hpR hp hps,?_⟩)
    refine mem_filter.mpr ⟨hk,?_⟩
    rw [add_assoc]
    exact hdiv
  have h₁ := card_le_card hsub
  rw [card_range] at h₁
  apply le_trans h₁
  apply le_trans (card_union_le _ _)
  refine Nat.add_le_add ?_ ?_
  · apply le_trans (card_union_le _ _)
    rw [card_singleton]
    exact Nat.add_le_add_left card_image_le _
  · apply le_trans card_biUnion_le
    apply sum_le_sum
    intro p hp
    exact separated_card (pow_pos (hc p hp).1 2) (hc p hp).2
end Sieve

section Sift

theorem sift_real {M D A : ℕ} {t : Finset ℕ} {z : ℝ} (hm : 0 < M)
    (hp : ∀ p ∈ t, 0 < p)
    (hs : D/M ≤ 1+A+∑ p ∈ t, (D/M/p^2+1))
    (hz : (∑ p ∈ t, (1:ℝ)/(p:ℝ)^2) ≤ z) :
    (D:ℝ) + M ≤ (M:ℝ)*A + ((D:ℝ)*z + (M:ℝ)*(3+t.card)) := by
  have h₁ : ((∑ p ∈ t, (D/M/p^2+1) : ℕ):ℝ) ≤
      ((D/M:ℕ):ℝ)*z+t.card := by
    have hq (p : ℕ) (h : p ∈ t) : ((D/M/p^2+1:ℕ):ℝ) ≤
        ((D/M:ℕ):ℝ)*(1/(p:ℝ)^2)+1 := by
      rw [Nat.cast_add, Nat.cast_one]
      apply add_le_add_left
      rw [← mul_div_assoc, mul_one]
      have h₃ : (0:ℝ) < p := by exact_mod_cast hp p h
      apply (le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)).mpr
      exact_mod_cast Nat.div_mul_le_self (D/M) (p^2)
    rw [Nat.cast_sum]
    apply le_trans (sum_le_sum hq)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hz (by positivity)) _
  have hz₀ : 0 ≤ z := le_trans (sum_nonneg fun i _ => by positivity) hz
  have h₂ : ((D/M:ℕ):ℝ) ≤
      1+(A:ℝ)+((∑ p ∈ t, (D/M/p^2+1):ℕ):ℝ) := by exact_mod_cast hs
  have h₃ : ((M:ℝ)*((D/M:ℕ):ℝ)) ≤ D := by exact_mod_cast Nat.mul_div_le D M
  have h₄ : (D:ℝ) ≤ M*((D/M:ℕ):ℝ)+M := by
    exact_mod_cast (show D ≤ M*(D/M)+M by
      have := Nat.div_add_mod D M
      have := Nat.mod_lt D hm
      omega)
  have hb : ((D/M:ℕ):ℝ) ≤ 1+A+(((D/M:ℕ):ℝ)*z+t.card) := by linarith only [h₁,h₂]
  linarith only [h₄, mul_le_mul_of_nonneg_right h₃ hz₀,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (M:ℝ) by positivity)]

theorem coarse_sum {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (1:ℝ)/(p:ℝ)^2) ≤ 3/4 := by
  have h₁ := tail_sum (s:=s.erase 2) (P:=2) (by decide) (by
    intro p hp
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    have := (h p hm).two_le
    omega)
  by_cases hs : 2 ∈ s
  · rw [← add_sum_erase s _ hs]
    norm_num at h₁ ⊢
    linarith
  · rw [erase_eq_of_notMem hs] at h₁
    norm_num at h₁ ⊢
    linarith

end Sift

theorem enumerate {a : ℕ → ℕ} (ha : IsGreedy a) :
    ∃ d : ℕ → ℕ, Function.Injective d ∧ (∀ i, 0 < d i) ∧
    (∀ i, a (i+1) + d i = a (i+1+1)) ∧
    (∀ i, Squarefree (a (i+1))) ∧
    (∀ i g, 0 < g → g < d i → Squarefree (a (i+1)+g) → ∃ j < i, d j = g) := by
  let d (i : ℕ) := a (i+1+1) - a (i+1)
  have ht (i : ℕ) := (ha.2 (i+1) (by omega)).1
  have hh (i : ℕ) : a (i+1) < a (i+1+1) := (ht i).1
  have hu (j i : ℕ) (hji : j < i) : d j ∈ usedDiffs a (i+1) := by
    apply mem_image.mpr
    exact ⟨j+1+1,mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hne (j i : ℕ) (hji : j < i) : d j ≠ d i := by
    intro he
    have h := hu j i hji
    rw [he] at h
    exact (ht i).2.2 h
  refine ⟨d,?_,fun i => Nat.sub_pos_of_lt (hh i),
    fun i => Nat.add_sub_of_le (hh i).le,?_,?_⟩
  · intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hne i j h he)
    · exact h
    · exact False.elim (hne j i h he.symm)
  · rintro (_|i)
    · rw [zero_add, ha.1]
      exact Nat.prime_two.squarefree
    · exact (ht i).2.1
  · intro i g hg hlt hsf
    have hold : g ∈ usedDiffs a (i+1) := by
      by_contra h
      have hc : eligible a (i+1) (a (i+1)+g) :=
        ⟨by omega, hsf,by rw [Nat.add_sub_cancel_left]; exact h⟩
      have hm := (ha.2 (i+1) (by omega)).2 _ hc
      unfold d at hlt
      omega
    obtain ⟨k,hk,he⟩ := mem_image.mp hold
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    refine ⟨k-2,by omega,?_⟩
    change a k-a (k-1) = g at he
    unfold d
    rwa [show k-2+1+1=k by omega,show k-2+1=k-1 by omega]

section Growth

theorem trial_bound {x i : ℕ} {d : ℕ → ℕ}
    (hx : x ≤ 2+50*i*(i+1))
    (old : ∀ g, 0 < g → g < d i → Squarefree (x+g) → ∃ j < i, d j = g) :
    d i ≤ 100*(i+1) := by
  by_contra! h
  let R := 11*(i+1)
  have hr : x+100*(i+1) ≤ R^2 := by unfold R; nlinarith
  have hs := sieve_count (s:=∅) (t:=R.primesLE) (M:=1) (i:=i) (d:=d) (v:=0) hr
    (by simp) (by simp)
    (by intro p hp hp' _; exact Nat.mem_primesLE.mpr ⟨hp,hp'⟩)
    (by intro p hp; exact ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.coprime_one_right _⟩)
    (fun g hg hl => old g hg (hl.trans h))
  have pf (p : ℕ) (hp : p ∈ R.primesLE) := Nat.prime_of_mem_primesLE hp
  have hi := sift_real (D:=100*(i+1)) (M:=1) (t:=R.primesLE) (by decide)
    (fun p hp => (pf p hp).pos) hs (coarse_sum pf)
  have ho : (((range i).filter fun j => (d j:ZMod 1) = 0).card:ℝ) ≤ i := by
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range i)
  have hc : (R.primesLE.card:ℝ) ≤ R+1 := by
    exact_mod_cast (card_filter_le (range (R+1)) Nat.Prime).trans_eq (card_range (R+1))
  unfold R at hc
  push_cast at hc hi
  linarith

theorem growth {a d : ℕ → ℕ} (h₀ : a 0 = 2)
    (ha : ∀ i, a i+d i = a (i+1))
    (old : ∀ i g, 0 < g → g < d i → Squarefree (a i+g) → ∃ j < i, d j = g)
    (i : ℕ) : a i ≤ 100*(i+1)^2 ∧ d i ≤ 100*(i+1) := by
  have hx (k : ℕ) : a k ≤ 2+50*k*(k+1) := by
    induction k with
    | zero => rw [h₀]
    | succ k ih =>
      have ht := trial_bound ih (old k)
      rw [← ha k]
      nlinarith
  exact ⟨by nlinarith [hx i], trial_bound (hx i) (old i)⟩

end Growth

section Uniform
variable {d a : ℕ → ℕ} {P M n : ℕ} [NeZero M]

theorem uniform_sieve
    (hp : 0 < P) (hm : M = ∏ p ∈ P.primesLE, p^2) (hn : 1 ≤ n)
    (h₀ : a 0 = 2) (ha : ∀ i, a i+d i = a (i+1))
    (old : ∀ i g, 0 < g → g < d i → Squarefree (a i+g) → ∃ j < i, d j = g)
    (i : ℕ) (hi : i ≤ n) (v : ZMod M)
    (hv : ∀ p ∈ P.primesLE, ∀ h : p^2 ∣ M,
      ZMod.castHom h (ZMod (p^2)) ((a i:ZMod M)+v) ≠ 0) :
    (d i:ℝ) + M ≤ (M:ℝ)*((range i).filter fun j => (d j:ZMod M)=v).card +
      ((200*n:ℝ)*(1/(P:ℝ)) + M*(3+((30*n).primesLE.card:ℝ))) := by
  have hg := growth h₀ ha old i
  have hd : d i ≤ 200*n := by omega
  have hr : a i + d i ≤ (30*n)^2 := by
    have := growth h₀ ha old (i+1)
    rw [ha]
    have hh : i+1+1 ≤ 3*n := by omega
    have hq := Nat.pow_le_pow_left hh 2
    nlinarith [this.1]
  let t := (30*n).primesLE \ P.primesLE
  have hc (p : ℕ) (h : p ∈ t) : 0 < p ∧ (p^2).Coprime M := by
    obtain ⟨hr,hp'⟩ := mem_sdiff.mp h
    have hprim := Nat.prime_of_mem_primesLE hr
    refine ⟨hprim.pos,?_⟩
    rw [hm]
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro q hq
    exact Nat.coprime_pow_primes _ _ hprim (Nat.prime_of_mem_primesLE hq)
      (by rintro rfl; contradiction)
  have hz : (∑ p ∈ t, (1:ℝ)/(p:ℝ)^2) ≤ 1/(P:ℝ) := by
    refine tail_sum hp ?_
    intro p h
    obtain ⟨hr,hp'⟩ := mem_sdiff.mp h
    exact lt_of_not_ge fun hl =>
      hp' (Nat.mem_primesLE.mpr ⟨hl,Nat.prime_of_mem_primesLE hr⟩)
  have hcount := sieve_count hr hm hv (t:=t) (i:=i) (d:=d)
    (fun p hl hp' hn' => mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hl,hp'⟩,hn'⟩)
    hc (old i)
  apply le_trans (sift_real (NeZero.pos _) (fun p hu => (hc p hu).1) hcount hz)
  have h₁ : (d i:ℝ) ≤ 200*n := by exact_mod_cast hd
  have h₂ : t.card ≤ (30*n).primesLE.card := card_le_card sdiff_subset
  gcongr

theorem prefix_squarefree {a : ℕ → ℕ} (hg : IsGreedy a)
    (hp : 0 < P) (hm : M = ∏ p ∈ P.primesLE, p^2) (hn : 1 ≤ n)
    {E : ℝ}
    (hE : (200*n:ℝ)*(1/(P:ℝ)) + M*(3+((30*n).primesLE.card:ℝ)) ≤ E)
    (hE' : E ≤ n) :
    2*((a (n+1):ℝ)-2) ≤ (n:ℝ)^2 + (1440*P.primesLE.card+2)*n*E := by
  obtain ⟨d,hd,_,he,hs,ho⟩ := enumerate hg
  have hM : (M:ℝ) ≤ E := by
    have h₀ : 0 ≤ (200*n:ℝ)*(1/(P:ℝ)) := by positivity
    have h₁ : (M:ℝ) ≤ M*(3+((30*n).primesLE.card:ℝ)) :=
      le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (30*n).primesLE.card])
    linarith
  have eq : (∑ i ∈ range n, (d i:ℝ)) = (a (n+1):ℝ)-2 := by
    have hh (i : ℕ) : (d i:ℝ) = (a (i+1+1):ℝ) - (a (i+1):ℝ) := by
      have hf : (a (i+1):ℝ) + d i = a (i+1+1) := by exact_mod_cast he i
      linarith
    simp_rw [hh]
    rw [sum_range_sub (fun i => (a (i+1):ℝ)),zero_add,hg.1]
    norm_num
  rw [← eq]
  apply finite_schedule (a:=fun i => a (i+1))
    (fun _ h => Nat.prime_of_mem_primesLE h) hm hn hM hE' hd he hs
  intro i hi v hv
  exact le_trans (uniform_sieve (a:=fun i => a (i+1)) hp hm hn hg.1 he ho i hi v hv)
    (add_le_add_right hE _)

end Uniform

/- Send the length to infinity after fixing the cutoff. -/
open Filter

theorem few_primes {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K*(3+n.primesLE.card) ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)),
    ht.eventually (eventually_ge_atTop (6*K)),
    hlog.eventually (eventually_ge_atTop (2*K*(Real.log 4 + 1))),
    hlog.eventually (eventually_gt_atTop 0)] with n hn hl hg hh
  rw [Nat.floor_natCast] at hn
  rw [Nat.primesLE_card_eq_primeCounting]
  have h : K * ((Real.log 4+1)*(n:ℝ)/Real.log n) ≤ (n:ℝ)/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hh).mpr
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) n)]
  linarith only [hl, h, mul_le_mul_of_nonneg_left hn hK.le]

theorem cutoff_of_error {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, 300 ≤ P ∧ (1440*(P.primesLE.card:ℝ)+2)*300 ≤ ε*P := by
  have h := few_primes (K:=432000/ε) (by positivity)
  obtain ⟨P,hp,hh⟩ := ((eventually_ge_atTop 300).and h).exists
  refine ⟨P, hp, ?_⟩
  rw [div_mul_eq_mul_div] at hh
  have hi := (div_le_iff₀ hε).mp hh
  linarith only [hi]

theorem upper_quadratic {a : ℕ → ℕ} (ha : IsGreedy a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2*((a (n+1):ℝ)-2) ≤ (n:ℝ)^2 + ε*n^2 := by
  obtain ⟨P,hp,hcost⟩ := cutoff_of_error hε
  let M := ∏ p ∈ P.primesLE, p^2
  have hM : 0 < M := prod_pos (fun p h => pow_pos (Nat.prime_of_mem_primesLE h).pos 2)
  let _ : NeZero M := ⟨hM.ne'⟩
  have hp₀ : 0 < P := by omega
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp₀
  have ht : Tendsto (fun n : ℕ => 30*n) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by omega) tendsto_id
  filter_upwards [eventually_ge_atTop 1, ht.eventually (few_primes (K:=(M:ℝ)*P)
    (by positivity))] with n hn hpi
  let E := (300:ℝ)*n/P
  have hel : (200*n:ℝ)*(1/(P:ℝ)) + M*(3+((30*n).primesLE.card:ℝ)) ≤ E := by
    unfold E
    rw [le_div_iff₀ hP]
    rw [add_mul, mul_assoc (200*(n:ℝ)), one_div, inv_mul_cancel₀ hP.ne', mul_one]
    push_cast at hpi
    linarith only [hpi, (Nat.cast_nonneg (α:=ℝ) n)]
  have heu : E ≤ n := by
    apply (div_le_iff₀ hP).mpr
    have h' : (300:ℝ) ≤ P := by exact_mod_cast hp
    linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) n)]
  apply le_trans (prefix_squarefree ha hp₀ (M:=M) rfl hn hel heu)
  apply add_le_add_right
  unfold E
  rw [← mul_div_assoc, div_le_iff₀ hP]
  linarith only [mul_le_mul_of_nonneg_right hcost (sq_nonneg (n:ℝ))]

/- Missing H differences through n costs at least H squared in the
sum of the first n differences. This is sharp for arbitrary lists. -/
theorem cheaper {s t : Finset ℕ} {b : ℕ} (ht : s.card=t.card)
    (hl : ∀ x ∈ s \ t, x ≤ b) (hr : ∀ x ∈ t \ s, b ≤ x) :
    (∑ x ∈ s, x) ≤ ∑ x ∈ t, x := by
  have h₁ := sum_le_sum (s:=s \ t) hl
  have h₂ := sum_le_sum (s:=t \ s) hr
  rw [sum_const, card_sdiff_comm ht] at h₁
  rw [sum_const] at h₂
  rw [← sum_inter_add_sum_sdiff s t (fun x => x), ← sum_inter_add_sum_sdiff t s (fun x => x), inter_comm t]
  exact Nat.add_le_add_left (h₁.trans h₂) _

theorem block_sum (n h : ℕ) :
    (∑ i ∈ Icc (n+1) (n+h), i) = n*h + ∑ i ∈ Icc 1 h, i := by
  induction h with
  | zero =>
    rw [add_zero, Icc_eq_empty_of_lt (by omega : n<n+1), Icc_eq_empty_of_lt (by decide : 0<1)]
    simp
  | succ h ih =>
    have e (n : ℕ) : Icc (n+1) (n+h.succ) = insert (n+h.succ) (Icc (n+1) (n+h)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have f : Icc 1 h.succ = insert h.succ (Icc 1 h) := by simpa using e 0
    rw [e n, f, sum_insert (by simp), sum_insert (by simp), ih, Nat.mul_succ]
    omega

theorem interval_sum (n : ℕ) :
    2*(∑ i ∈ Icc 1 n, i) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Icc 1 n.succ = insert n.succ (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
    linarith

theorem missed_area {s : Finset ℕ} {n : ℕ} (hc : s.card=n)
    (hp : ∀ x ∈ s, 0 < x) :
    n*(n+1) + 2*(Icc 1 n \ s).card^2 ≤ 2*∑ x ∈ s, x := by
  let A := Icc 1 n
  let L := A \ s
  let U := s \ A
  let H := L.card
  have ha : A.card = n := by simp [A]
  have hu : U.card = H := card_sdiff_comm (hc.trans ha.symm)
  have hH : H ≤ n := by
    rw [← ha]
    exact card_le_card sdiff_subset
  have high : (∑ x ∈ Icc (n+1) (n+H), x) ≤ ∑ x ∈ U, x := by
    apply cheaper (b:=n+H)
    · rw [hu, Nat.card_Icc]; omega
    · exact fun x hx => (mem_Icc.mp (mem_sdiff.mp hx).1).2
    · intro x hx
      obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hs,hn'⟩ := mem_sdiff.mp hh
      have := hp x hs
      simp only [A,mem_Icc] at hn hn'
      omega
  have low : (∑ x ∈ L, x) ≤ ∑ x ∈ Icc (n-H+1) ((n-H)+H), x := by
    apply cheaper (b:=n-H)
    · rw [Nat.card_Icc]
      change H = _
      omega
    · intro x hx
      obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
      have h := (mem_sdiff.mp hh).1
      simp only [A,mem_Icc] at h hn
      omega
    · exact fun x hx => le_of_lt (mem_Icc.mp (mem_sdiff.mp hx).1).1
  rw [block_sum] at high low
  have h₁ := sum_inter_add_sum_sdiff A s id
  have h₂ := sum_inter_add_sum_sdiff s A id
  rw [inter_comm s A] at h₂
  have eq : (n-H)*H + H^2 = n*H := by rw [sq, ← add_mul, Nat.sub_add_cancel hH]
  have ht : 2*(∑ x ∈ A, id x) = n*(n+1) := interval_sum _
  change n*(n+1)+2*H^2 ≤ _
  change (∑ x ∈ A ∩ s, id x)+(∑ x ∈ L, x) = _ at h₁
  change (∑ x ∈ A ∩ s, id x)+(∑ x ∈ U, x) = ∑ x ∈ s, x at h₂
  omega

section Inventory
variable {a d : ℕ → ℕ}

theorem used_eq (h : ∀ i, a (i+1)+d i = a (i+1+1)) (n : ℕ) :
    usedDiffs a (n+1) = (range n).image d := by
  ext x
  simp only [usedDiffs, mem_image, mem_Icc, mem_range]
  constructor
  · rintro ⟨k,⟨hl,hr⟩,rfl⟩
    refine ⟨k-2,by omega,?_⟩
    have he := h (k-2)
    rw [show k-2+1+1=k by omega, show k-2+1=k-1 by omega] at he
    omega
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k+1+1,⟨by omega, by omega⟩,by
      rw [Nat.add_sub_cancel,h k |>.symm,Nat.add_sub_cancel_left]⟩

theorem inventory (hg : IsGreedy a) (n : ℕ) :
    (usedDiffs a (n+1)).card = n ∧
    2+(∑ x ∈ usedDiffs a (n+1), x) = a (n+1) ∧
    (∀ x ∈ usedDiffs a (n+1), 0 < x) := by
  obtain ⟨d,hd,pos,he,_⟩ := enumerate hg
  rw [used_eq he, card_image_iff.mpr hd.injOn, card_range, sum_image hd.injOn]
  refine ⟨rfl,?_,?_⟩
  · induction n with
    | zero => simp [hg.1]
    | succ n ih => rw [sum_range_succ, ← add_assoc, ih, he]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pos i

theorem height_lower (hg : IsGreedy a) (n : ℕ) :
    (n:ℝ)^2 + n + 2*((Icc 1 n \ usedDiffs a (n+1)).card:ℝ)^2 ≤
      2*((a (n+1):ℝ)-2) := by
  obtain ⟨hc,hs,hp⟩ := inventory hg n
  have h := missed_area hc hp
  have ht : (n:ℝ)*(n+1)+2*((Icc 1 n \ usedDiffs a (n+1)).card:ℝ)^2 ≤
      2*((∑ x ∈ usedDiffs a (n+1), x:ℕ):ℝ) := by exact_mod_cast h
  have he : 2 + ((∑ x ∈ usedDiffs a (n+1), x:ℕ):ℝ) = a (n+1) := by exact_mod_cast hs
  linarith only [he,ht]

end Inventory

section Asymptotic
open Filter
open scoped Topology

variable {a : ℕ → ℕ}

theorem triangular_limit (hg : IsGreedy a) :
    Tendsto (fun n : ℕ => (a (n+1):ℝ)/(n:ℝ)^2) atTop (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [upper_quadratic hg hε, ht.eventually (eventually_gt_atTop (4/ε)),
    ht.eventually (eventually_ge_atTop 1)] with n hn h₁ h₂
  have hn₀ : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one h₂
  have hl := height_lower hg n
  have h₃ : 4 < (n:ℝ)^2 * ε := by
    apply lt_of_lt_of_le ((div_lt_iff₀ hε).mp h₁)
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h₂ (by decide : 2 ≠ 0)) hε.le
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
    linarith only [hl, hn₀, h₃, sq_nonneg ((Icc 1 n \ usedDiffs a (n+1)).card:ℝ)]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
    linarith only [hn,h₃]

theorem undilated (hg : IsGreedy a) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (Icc 1 n \ usedDiffs a (n+1)).card ≤ n := by
  by_cases hk : K = 0
  · simp [hk]
  have hK : (0:ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hk
  filter_upwards [upper_quadratic hg (by positivity : 0 < 1/(K:ℝ)^2)] with n hn
  let m := (Icc 1 n \ usedDiffs a (n+1)).card
  have h : (m:ℝ)^2 ≤ (1/(K:ℝ)^2) * (n:ℝ)^2 := by
    unfold m
    linarith only [height_lower hg n, hn, sq_nonneg ((Icc 1 n \ usedDiffs a (n+1)).card:ℝ),
      Nat.cast_nonneg (α:=ℝ) n]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
  have h' : (K:ℝ)*m ≤ (n:ℝ) := by
    by_contra! hh
    have he := pow_lt_pow_left₀ hh (Nat.cast_nonneg (α:=ℝ) n) (by decide : (2:ℕ) ≠ 0)
    linarith
  exact_mod_cast h'

theorem fraction_missing (hg : IsGreedy a) :
    Tendsto (fun n : ℕ => ((Icc 1 n \ usedDiffs a (n+1)).card:ℝ)/n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hk⟩ := exists_nat_gt (1/ε)
  have hK : (0:ℝ) < K := lt_trans (by positivity) hk
  filter_upwards [undilated hg K, eventually_ge_atTop 1] with n hn h₀
  have hN : (0:ℝ) < n := by exact_mod_cast h₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ ((div_lt_iff₀ hK).mpr (by
    linarith only [(div_lt_iff₀ hε).mp hk]) : 1/(K:ℝ) < ε)
  rw [div_le_div_iff₀ hN hK, one_mul, mul_comm]
  exact_mod_cast hn
end Asymptotic

/- A first passage above n forces all squarefree opportunities in
the excess interval to have appeared earlier. -/
section Largest
variable {a : ℕ → ℕ} {n : ℕ}

theorem upper_every_gap (hg : IsGreedy a) (hn : 1 ≤ n)
    (b : ℕ) (hb : b ∈ usedDiffs a (n+1)) :
    b ≤ n + 4*((Icc 1 n \ usedDiffs a (n+1)).card + 3 + (30*n).primesLE.card) := by
  by_cases hl : b ≤ n
  · omega
  let U := usedDiffs a (n+1) \ Icc 1 n
  have hc : U.card = (Icc 1 n \ usedDiffs a (n+1)).card :=
    card_sdiff_comm ((inventory hg n).1.trans (show (Icc 1 n).card = n by simp).symm)
  obtain ⟨d,hd,hpos,ha,hs,old⟩ := enumerate hg
  rw [used_eq ha] at hb
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hb
  have hin := mem_range.mp hi
  have h₀ : (fun i : ℕ => a (i+1)) 0 = 2 := hg.1
  have hgr := growth (a:=fun i => a (i+1)) h₀ ha old (i+1)
  have hr : a (i+1)+n+(b-n) ≤ (30*n)^2 := by
    have hne : a (i+1)+n+(b-n) = a (i+1+1) := by
      rw [← ha i, hi']
      omega
    rw [hne]
    have hh : i+1+1 ≤ 3*n := by omega
    have hq := Nat.pow_le_pow_left hh 2
    nlinarith [hgr.1]
  let f (j : ℕ) := if h : j < U.card then
    ((U.equivFin.symm ⟨j,h⟩).val-n) else 0
  have hused (k : ℕ) (hk : 0 < k) (hlt : k < b-n) (hsf : Squarefree (a (i+1)+n+k)) :
      ∃ j < U.card, f j = k := by
    rw [add_assoc] at hsf
    obtain ⟨l,hli,he⟩ := old i (n+k) (by omega) (by omega) hsf
    have hmem : n+k ∈ U := by
      apply Finset.mem_sdiff.mpr
      rw [used_eq ha]
      exact ⟨mem_image.mpr ⟨l,mem_range.mpr (by omega),he⟩,by simp; omega⟩
    let u : U := ⟨n+k,hmem⟩
    refine ⟨(U.equivFin u).val,(U.equivFin u).isLt,?_⟩
    simp [f,u]
  have hct := sieve_count (D:=b-n) (s:=∅) (t:=(30*n).primesLE) (M:=1)
    (v:=0) hr (by simp) (by simp)
    (by intro p hp hp' _; exact Nat.mem_primesLE.mpr ⟨hp,hp'⟩)
    (by intro p hp; exact ⟨(Nat.prime_of_mem_primesLE hp).pos,Nat.coprime_one_right _⟩)
    hused
  have pf (p : ℕ) (hp : p ∈ (30*n).primesLE) := Nat.prime_of_mem_primesLE hp
  have ht := sift_real (D:=b-n) (M:=1) (t:=(30*n).primesLE) (by decide)
    (fun p hp => (pf p hp).pos) hct (coarse_sum pf)
  have ho : (((range U.card).filter fun j => (f j:ZMod 1) = 0).card:ℝ) ≤ U.card := by
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range U.card)
  rw [← hc]
  have hk : (b:ℝ) ≤ n+4*((U.card:ℝ)+3+(30*n).primesLE.card) := by
    rw [Nat.cast_sub (by omega : n ≤ b)] at ht
    push_cast at ht
    linarith
  exact_mod_cast hk

theorem max_bounds (hg : IsGreedy a) (hn : 1 ≤ n) :
    n ≤ (usedDiffs a (n+1)).sup id ∧
    (usedDiffs a (n+1)).sup id ≤
      n+4*((Icc 1 n \ usedDiffs a (n+1)).card+3+(30*n).primesLE.card) := by
  refine ⟨?_,Finset.sup_le (upper_every_gap hg hn)⟩
  have h := inventory hg n
  have hsub : usedDiffs a (n+1) ⊆ Icc 1 ((usedDiffs a (n+1)).sup id) :=
    fun b hb => mem_Icc.mpr ⟨h.2.2 b hb, le_sup (f:=id) hb⟩
  simpa only [h.1,Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub
end Largest

section Boundary
open Filter
open scoped Topology

variable {a : ℕ → ℕ}

theorem front_rate (hg : IsGreedy a) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K*(usedDiffs a (n+1)).sup id ≤ (K+1)*n := by
  by_cases hk : K=0
  · simp [hk]
  have hK : (0:ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hk
  have ht : Tendsto (fun n : ℕ => 30*n) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by omega) tendsto_id
  filter_upwards [eventually_ge_atTop 1, ht.eventually (few_primes (K:=240*K)
    (by positivity)), undilated hg (8*K)] with n hn h₁ h₂
  have hp : 240*K*(3+(30*n).primesLE.card) ≤ 30*n := by exact_mod_cast h₁
  have h₃ := Nat.mul_le_mul_left K (max_bounds hg hn).2
  linarith only [h₂,h₃,hp]

theorem front_limit (hg : IsGreedy a) :
    Tendsto (fun n : ℕ => (((usedDiffs a (n+1)).sup id:ℕ):ℝ)/n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hk⟩ := exists_nat_gt (1/ε)
  have hK : (0:ℝ) < K := lt_trans (by positivity) hk
  filter_upwards [front_rate hg K, eventually_ge_atTop 1] with n hu hn
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hlu : (n:ℝ) ≤ ((usedDiffs a (n+1)).sup id:ℕ) := by exact_mod_cast (max_bounds hg hn).1
  have hhi : (K:ℝ)*((usedDiffs a (n+1)).sup id:ℕ) ≤ ((K:ℝ)+1)*n := by exact_mod_cast hu
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((one_le_div hN).mpr hlu))]
  apply lt_of_le_of_lt _ ((div_lt_iff₀ hK).mpr (by
    linarith only [(div_lt_iff₀ hε).mp hk]) : 1/(K:ℝ)<ε)
  rw [sub_le_iff_le_add, div_le_iff₀ hN]
  field_simp
  linarith
end Boundary

/- As observed in the previous reductions, a prime beyond all finitely
many forbidden targets guarantees a next term. Stabilize finite tables. -/
theorem next_exists (a : ℕ → ℕ) (i : ℕ) :
    {m | eligible a i m}.Nonempty := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (a i + (usedDiffs a i).sup id + 1)
  refine ⟨p,by omega,pr.squarefree,?_⟩
  intro h
  have hh : p - a i ≤ (usedDiffs a i).sup id := Finset.le_sup (f:=id) h
  omega

theorem construct : ∃ a : ℕ → ℕ, IsGreedy a := by
  classical
  let table : ℕ → ℕ → ℕ := Nat.rec (fun _ => 2) (fun n b =>
    Function.update b (n+2) (sInf {m | eligible b (n+1) m}))
  let a (i : ℕ) := table (i-1) i
  have eq (n : ℕ) : table (n+1) = Function.update (table n) (n+2)
      (sInf {m | eligible (table n) (n+1) m}) := rfl
  have stable (n i : ℕ) (hi : i ≤ n+1) : table n i = a i := by
    induction n with
    | zero =>
      unfold a
      rw [show i-1=0 by omega]
    | succ n ih =>
      by_cases h : i = n+2
      · subst i
        unfold a
        rw [show n+2-1=n+1 by omega]
      rw [eq, Function.update_of_ne h]
      exact ih (by omega)
  have e (n : ℕ) : usedDiffs (table n) (n+1) = usedDiffs a (n+1) := by
    unfold usedDiffs
    apply image_congr
    intro k hk
    have h := (mem_Icc.mp hk).2
    dsimp only
    rw [stable n k h, stable n (k-1) (by omega)]
  refine ⟨a,rfl,?_⟩
  rintro (_|n) hi
  · omega
  have recu : a (n+1+1) = sInf {m | eligible a (n+1) m} := by
    rw [← stable (n+1) (n+1+1) le_rfl, eq, Function.update_self]
    simp only [eligible, e n, stable n (n+1) le_rfl]
  rw [recu]
  exact ⟨Nat.sInf_mem (next_exists a (n+1)),fun _ h => Nat.sInf_le h⟩

/- The remaining obstruction for a positive shift r. If it were
never used, every larger gap in its class would inherit a prime
square outside the chosen cutoff. -/
theorem obstruction {a : ℕ → ℕ} (ha : IsGreedy a) {r P M i : ℕ} (hr : 0 < r)
    (hm : M = ∏ p ∈ P.primesLE, p^2)
    (missing : ∀ k ≥ 2, a k-a (k-1) ≠ r)
    (hi : 1 ≤ i) (hb : r < a (i+1)-a i)
    (hc : (a (i+1)-a i) % M = r % M) :
    ∃ p : ℕ, Nat.Prime p ∧ P < p ∧ p^2 ∣ a i+r := by
  have hnot : ¬ Squarefree (a i+r) := by
    intro hsf
    have fresh : r ∉ usedDiffs a i := by
      intro h'
      obtain ⟨k,hk,he⟩ := mem_image.mp h'
      exact missing k (mem_Icc.mp hk).1 he
    have hit : eligible a i (a i+r) :=
      ⟨by omega,hsf,by rw [Nat.add_sub_cancel_left]; exact fresh⟩
    have hl := (ha.2 i hi).2 _ hit
    omega
  rw [Nat.squarefree_iff_prime_squarefree] at hnot
  push Not at hnot
  obtain ⟨p,hp,hdiv⟩ := hnot
  rw [← pow_two] at hdiv
  refine ⟨p,hp,?_,hdiv⟩
  by_contra! hle
  have hd := coordinate_dvd hm (Nat.mem_primesLE.mpr ⟨hle,hp⟩)
  have eq : a (i+1)-a i ≡ r [MOD M] := hc
  have eq' := (eq.of_dvd hd).add_left (a i)
  have hinc := (ha.2 i hi).1.1
  rw [Nat.add_sub_of_le hinc.le] at eq'
  have hp' := Nat.modEq_zero_iff_dvd.mp (eq'.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  rw [pow_two] at hp'
  exact (Nat.squarefree_iff_prime_squarefree.mp (ha.2 i hi).1.2.1) p hp hp'

open scoped Classical

theorem cover_missing {a : ℕ → ℕ} (ha : IsGreedy a) {r P M : ℕ} (hr : 0 < r)
    (hm : M = ∏ p ∈ P.primesLE, p^2) (hM : 0 < M)
    (missing : ∀ k ≥ 2, a k-a (k-1) ≠ r) (n Q : ℕ) :
    (n-r)/M ≤ (Icc 1 n \ usedDiffs a (n+1)).card +
      (∑ p ∈ Q.primesLE \ P.primesLE,
        ((Icc 1 n).filter fun i =>
          (a (i+1)-a i) % M = r % M ∧ p^2 ∣ a i+r).card)
      + ((Icc 1 n).filter fun i =>
        ∃ p : ℕ, Nat.Prime p ∧ Q < p ∧ p^2 ∣ a i+r).card := by
  let t := Q.primesLE \ P.primesLE
  let g (i : ℕ) := a (i+1)-a i
  let small (p : ℕ) := (Icc 1 n).filter fun i => g i % M = r % M ∧ p^2 ∣ a i+r
  let big := (Icc 1 n).filter fun i => ∃ p : ℕ, Nat.Prime p ∧ Q < p ∧ p^2 ∣ a i+r
  let R := (Icc 1 n \ usedDiffs a (n+1))
  let J := Icc 1 ((n-r)/M)
  let f (k : ℕ) := r+M*k
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)
  have hsub : J.image f ⊆ (R ∪ (t.biUnion small).image g) ∪ big.image g := by
    intro d h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp hk
    have hlt : r < f k := Nat.lt_add_of_pos_right (Nat.mul_pos hM hk₀)
    have hle : f k ≤ n := by
      have hl : M*k ≤ n-r := le_trans (Nat.mul_le_mul_left _ hk₁) (Nat.mul_div_le _ _)
      have ht : 0 < M*k := Nat.mul_pos hM hk₀
      unfold f
      omega
    by_cases hu : f k ∈ usedDiffs a (n+1)
    · obtain ⟨l,hl,he⟩ := mem_image.mp hu
      obtain ⟨hl₀,hl₁⟩ := mem_Icc.mp hl
      let i := l-1
      have hi : i ∈ Icc 1 n := mem_Icc.mpr (by unfold i; omega)
      have hd : g i = f k := by
        unfold g i
        rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
        exact he
      rw [← hd] at hlt
      have hc : g i % M = r % M := by simp [hd, f]
      obtain ⟨p,hp,hP,hdiv⟩ := obstruction ha hr hm missing (mem_Icc.mp hi).1 hlt hc
      rcases le_or_gt p Q with hQ|hQ
      · apply mem_union_left
        apply mem_union_right
        refine mem_image.mpr ⟨i,?_,hd⟩
        have ht : p ∈ t := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hQ,hp⟩,
          fun h => not_le.mpr hP (Nat.le_of_mem_primesLE h)⟩
        exact mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨hi,hc,hdiv⟩⟩
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,p,hp,hQ,hdiv⟩,hd⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,hu⟩))
  have h₁ := card_le_card hsub
  rw [card_image_iff.mpr inj.injOn, show J.card = (n-r)/M by simp [J]] at h₁
  apply le_trans h₁
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add _ card_image_le
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add_left (card_image_le.trans card_biUnion_le) _

theorem prime_tail {t : Finset ℕ} {P : ℕ} (hP : 2 ≤ P)
    (h : ∀ p ∈ t, Nat.Prime p ∧ P < p) :
    (∑ p ∈ t, (2:ℝ)/(p:ℝ)^2) ≤ 1/(P:ℝ) := by
  induction t using Finset.strongInductionOn generalizing P with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · let p := t.min' ht
      have hp : p ∈ t := min'_mem t ht
      obtain ⟨hprime,hpP⟩ := h p hp
      have hp₀ : 2 < p := by omega
      have hgap (q : ℕ) (hq : q ∈ t.erase p) : Nat.Prime q ∧ p+1 < q := by
        obtain ⟨hn,hm⟩ := mem_erase.mp hq
        have hl : p ≤ q := min'_le t q hm
        obtain ⟨hpr,hle⟩ := h q hm
        have h₁ := hprime.odd_of_ne_two (by omega)
        have h₂ := hpr.odd_of_ne_two (by omega)
        obtain ⟨u,hu⟩ := h₁
        obtain ⟨v,hv⟩ := h₂
        exact ⟨hpr,by omega⟩
      have ht' := ih (t.erase p) (erase_ssubset hp) (P:=p+1) (by omega) hgap
      rw [← add_sum_erase t _ hp]
      apply le_trans (add_le_add_right ht' _)
      have ha : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
      have hb : (P:ℝ)+1 ≤ p := by exact_mod_cast hpP
      have hc : (0:ℝ) < p := by linarith
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      have h₁ := mul_le_mul_of_nonneg_right hb (sq_nonneg (p:ℝ))
      have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (p:ℝ)+1 by positivity)
      linarith only [h₁, h₂]
    · rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]
      positivity

open Filter
open scoped Classical

/-- For a fixed shift, select a primorial square M. In the gap class
of the shift, bound the frequency of each remaining prime square.
The starting time may depend on the prime. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ r : ℕ, 0 < r →
    ∃ P : ℕ, 2 ≤ P ∧
      let M := ∏ q ∈ P.primesLE, q^2
      ∀ p : ℕ, Nat.Prime p → P < p →
        ∀ᶠ n : ℕ in atTop,
          M*p^2*((Icc 1 n).filter fun i =>
            (a (i+1)-a i) % M = r % M ∧ p^2 ∣ a i+r).card ≤ P*n

/-- The upper prime cutoff is chosen before the arbitrarily late
observation times. Here there is no restriction on the gap. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ r : ℕ, 0 < r →
    ∀ K : ℕ, ∃ Q : ℕ, ∀ b : ℕ, ∃ n ≥ b,
      K*((Icc 1 n).filter fun i =>
        ∃ p : ℕ, Nat.Prime p ∧ Q < p ∧ p^2 ∣ a i+r).card ≤ n

theorem fixed_sum {P M n : ℕ} (hp : 2 ≤ P)
    {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p ∧ P < p)
    (A : ℕ → ℕ)
    (h : ∀ p ∈ t, M*p^2*A p ≤ P*n) :
    2*M*(∑ p ∈ t, A p) ≤ n := by
  have htail := prime_tail hp ht
  have h₁ (p : ℕ) (hu : p ∈ t) :
      (2:ℝ)*M*A p ≤ (P:ℝ)*n*(2/(p:ℝ)^2) := by
    have hl : (M:ℝ)*(p:ℝ)^2*A p ≤ (P:ℝ)*n := by exact_mod_cast h p hu
    have hq : (0:ℝ) < p := by exact_mod_cast (ht p hu).1.pos
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<(p:ℝ)^2)]
    linarith only [hl]
  have h₂ := sum_le_sum h₁
  rw [← mul_sum, ← mul_sum] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  have hP : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have e : (P:ℝ)*n*(1/(P:ℝ)) = n := by field_simp
  rw [e] at h₃
  exact_mod_cast h₃

open Filter
open scoped Classical

theorem compare_sizes {H S B r M n : ℕ} (hM : 0 < M) (hn : 4*(r+M) < n)
    (hl : (n-r)/M ≤ H+S+B)
    (hH : 8*M*H ≤ n) (hS : 2*M*S ≤ n) (hB : 8*M*B ≤ n) : False := by
  have h₁ := Nat.mul_le_mul_left M hl
  have h₂ : n-r < M*((n-r)/M)+M := by
    have := Nat.div_add_mod (n-r) M
    have := Nat.mod_lt (n-r) hM
    omega
  have h₃ : n-r + r = n := Nat.sub_add_cancel (by omega)
  linarith only [h₁,h₂,h₃,hn,hH,hS,hB]

theorem combine (h₁ : H1) (h₂ : H2) (a : ℕ → ℕ) (ha : IsGreedy a)
    (r : ℕ) (hr : 0 < r) :
    ∃ k : ℕ, 2 ≤ k ∧ a k-a (k-1) = r := by
  by_contra! missing
  obtain ⟨P,hp,hfixed⟩ := h₁ a ha r hr
  let M := ∏ p ∈ P.primesLE, p^2
  have hM : 0 < M := prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos 2)
  obtain ⟨Q,hescape⟩ := h₂ a ha r hr (8*M)
  let t := Q.primesLE \ P.primesLE
  let A (p n : ℕ) := ((Icc 1 n).filter fun i =>
    (a (i+1)-a i) % M = r % M ∧ p^2 ∣ a i+r).card
  have hi (p : ℕ) (h : p ∈ t) : Nat.Prime p ∧ P < p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    have h₃ := Nat.prime_of_mem_primesLE h₁
    exact ⟨h₃,lt_of_not_ge fun h' => h₂ (Nat.mem_primesLE.mpr ⟨h',h₃⟩)⟩
  have hf : ∀ᶠ n : ℕ in atTop, ∀ p ∈ t, M*p^2*A p n ≤ P*n := by
    exact (eventually_all_finset t).mpr fun p h => hfixed p (hi p h).1 (hi p h).2
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((hf.and (undilated ha (8*M))).and (eventually_gt_atTop (4*(r+M))))
  obtain ⟨n,hn,hB⟩ := hescape b
  obtain ⟨⟨hN,hH⟩,hgt⟩ := hb n hn
  have hS := fixed_sum (P:=P) (M:=M) (n:=n) (t:=t) (by omega)
    hi (fun p => A p n) hN
  exact compare_sizes hM hgt (cover_missing ha hr rfl hM missing n Q) hH hS hB

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084760.main := by
  intro fixed escaping
  obtain ⟨a,ha⟩ := construct
  exact ⟨a,ha,combine fixed escaping a ha⟩

end OMA.R_oeis_a084760_R2
