import OMAStatements.S_oeis_a381850

-- Reduction oeis-a381850.R1 of A381850: Primes p preceded and followed by primes whose difference is less than 2*log(p).
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a381850_R1

open Filter Finset
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3301b4aad2e73f38eda1e35db40dc238aaca991f/reductions/oeis-a383652.R1.lean#L126-L142 (via LTS Wiki)
private theorem nth_density (S : ℕ → Prop) [DecidablePred S] {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun x : ℕ => (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n : ℝ) / Nat.primeCounting (Nat.nth S (n - 1))) atTop (𝓝 d) := by
  have hInf : {p | S p}.Infinite := by
    intro hfin
    have hup := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (hfin.toFinset.card : ℝ)).comp
      Nat.tendsto_primeCounting
    have hu (x : ℕ) : (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x ≤
        (hfin.toFinset.card : ℝ) / Nat.primeCounting x :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfin (x + 1)) (Nat.cast_nonneg _)
    exact (not_le_of_gt hd) (le_of_tendsto_of_tendsto' h hup hu)
  have ha : Tendsto (fun n : ℕ => Nat.nth S (n - 1)) atTop atTop :=
    (Nat.nth_strictMono hInf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  refine (h.comp ha).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  dsimp only [Function.comp_apply]
  rw [Nat.count_nth_succ_of_infinite hInf, Nat.sub_add_cancel hn]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3301b4aad2e73f38eda1e35db40dc238aaca991f/proofs/Arxiv.2607.05349.hasFiniteConcentration_of_hasMicroscopicWeighting.lean#L43-L48 (via LTS Wiki)
private theorem exp_slope_right (d : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (-t * d) - 1) / t)
      (𝓝[>] 0) (𝓝 (-d)) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t * d)) (-d) 0 := by
    simpa [Pi.neg_apply, id] using ((hasDerivAt_id (0 : ℝ)).neg.mul_const d).exp
  simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using h.tendsto_slope_zero_right

private lemma exp_step (d : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) * (Real.exp (d / m) - 1)) atTop (𝓝 d) := by
  have him : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (exp_slope_right (-d)).comp him

/- Bracket the diagonal tail by staircases of mesh 2/m. F is a joint
survival function. G adds the constraint that the two coordinates
sum to at least two, while keeping the first lower threshold. -/
set_option maxHeartbeats 1200000 in
private lemma staircase (F : ℝ → ℝ → ℕ → ℝ) (G : ℝ → ℕ → ℝ)
    (limit : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Tendsto (F x y) atTop (𝓝 (Real.exp (-(x+y)))))
    (edge : G 2 = F 2 0)
    (strip : ∀ x h : ℝ, 0 ≤ h → ∀ n,
      F x (2-x) n - F (x+h) (2-x) n ≤ G x n - G (x+h) n ∧
      G x n - G (x+h) n ≤ F x (2-x-h) n - F (x+h) (2-x-h) n) :
    Tendsto (G 0) atTop (𝓝 (3 * Real.exp (-2))) := by
  let E := Real.exp (-2)
  let L := fun m : ℕ => E - E * (m * (Real.exp ((-2 : ℝ) / m) - 1))
  let U := fun m : ℕ => E + E * (m * (Real.exp (2 / (m : ℝ)) - 1))
  have limL : Tendsto L atTop (𝓝 (3 * E)) := by
    rw [show 3*E = E - E*(-2) by ring]
    exact tendsto_const_nhds.sub ((exp_step (-2)).const_mul E)
  have limU : Tendsto U atTop (𝓝 (3 * E)) := by
    rw [show 3*E = E + E*2 by ring]
    exact tendsto_const_nhds.add ((exp_step 2).const_mul E)
  have approx (m : ℕ) (hm : 0 < m) :
      ∃ l u : ℕ → ℝ, Tendsto l atTop (𝓝 (L m)) ∧ Tendsto u atTop (𝓝 (U m)) ∧
        ∀ n, l n ≤ G 0 n ∧ G 0 n ≤ u n := by
    let h := 2 / (m : ℝ)
    have hh : 0 ≤ h := by unfold h; positivity
    have hmh : (m : ℝ)*h = 2 := by
      unfold h
      field_simp
    let D := fun (s : ℝ) (i n : ℕ) =>
      F (i*h) (2-i*h-s) n - F (i*h+h) (2-i*h-s) n
    let B := fun (s : ℝ) (n : ℕ) => G 2 n + ∑ i ∈ range m, D s i n
    have bLim (s : ℝ) (hs : s ≤ h) :
        Tendsto (B s) atTop
          (𝓝 (E + m * (Real.exp (-2+s) - Real.exp (-2+s-h)))) := by
      have aux (i : ℕ) (hi : i ∈ range m) :
          Tendsto (D s i) atTop (𝓝 (Real.exp (-2+s) - Real.exp (-2+s-h))) := by
        have hi' : (i : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (mem_range.mp hi)
        have hex := mul_le_mul_of_nonneg_right hi' hh
        have hx : 0 ≤ (i : ℝ)*h := by positivity
        have hy : 0 ≤ 2-i*h-s := by nlinarith
        have hd := (limit _ _ hx hy).sub (limit _ _ (add_nonneg hx hh) hy)
        rw [show -((i : ℝ)*h+(2-i*h-s)) = -2+s by ring,
          show -((i : ℝ)*h+h+(2-i*h-s)) = -2+s-h by ring] at hd
        exact hd
      have hsum := tendsto_finsetSum (range m) aux
      rw [sum_const, card_range, nsmul_eq_mul] at hsum
      have h2 : Tendsto (G 2) atTop (𝓝 E) := by
        rw [edge]
        simpa only [add_zero, E] using limit 2 0 (by norm_num) le_rfl
      exact h2.add hsum
    refine ⟨B 0, B h, ?_, ?_, ?_⟩
    · have hl := bLim 0 hh
      rw [add_zero, sub_eq_add_neg (-2 : ℝ) h, Real.exp_add] at hl
      have he : -h = (-2 : ℝ)/m := by unfold h; ring
      rw [he] at hl
      unfold L E
      unfold E at hl
      convert hl using 2
      ring
    · have hu := bLim h le_rfl
      rw [add_sub_cancel_right, Real.exp_add] at hu
      unfold U E
      unfold E h at hu
      convert hu using 2
      ring
    · intro n
      let g := fun i : ℕ => G (i*h) n
      have tel : (∑ i ∈ range m, (g i - g (i+1))) = G 0 n - G 2 n := by
        rw [sum_range_sub']
        simp only [g, Nat.cast_zero, zero_mul, hmh]
      have st (i : ℕ) : D 0 i n ≤ g i - g (i+1) ∧ g i - g (i+1) ≤ D h i n := by
        simpa only [D, g, Nat.cast_add, Nat.cast_one, add_mul, one_mul, sub_zero] using
          strip (i*h) h hh n
      have l := sum_le_sum (s := range m) (fun i _ => (st i).1)
      have u := sum_le_sum (s := range m) (fun i _ => (st i).2)
      unfold B
      constructor <;> linarith only [tel, l, u]
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨m, hma, hm⟩ := ((limL.eventually_const_lt ha).and (eventually_gt_atTop 0)).exists
    obtain ⟨l,u,hl,_,h⟩ := approx m hm
    filter_upwards [hl.eventually_const_lt hma] with n hn
    exact hn.trans_le (h n).1
  · intro a ha
    obtain ⟨m, hma, hm⟩ := ((limU.eventually_lt_const ha).and (eventually_gt_atTop 0)).exists
    obtain ⟨l,u,_,hu,h⟩ := approx m hm
    filter_upwards [hu.eventually_lt_const hma] with n hn
    exact lt_of_le_of_lt (h n).2 hn

private lemma step_bounds (a b x h : ℝ) (hh : 0 ≤ h) :
    let f := fun s t : ℝ => if s ≤ a ∧ t ≤ b then (1 : ℝ) else 0
    let g := fun s : ℝ => if s ≤ a ∧ 2 ≤ a+b then (1 : ℝ) else 0
    f x (2-x) - f (x+h) (2-x) ≤ g x - g (x+h) ∧
    g x - g (x+h) ≤ f x (2-x-h) - f (x+h) (2-x-h) := by
  intro f g
  by_cases h₁ : x ≤ a
  · by_cases h₂ : x+h ≤ a
    · simp [f,g,h₁,h₂]
    simp only [f,g,h₁,h₂,true_and,false_and,ite_false,sub_zero]
    split_ifs <;> constructor <;> linarith
  · have h₂ : ¬ x+h ≤ a := by linarith
    simp [f,g,h₁,h₂]

open OMA.S_oeis_a381850

/- The previous gap at 2 is assigned the value 2. This convention
puts 2 on the excluded side of the strict cutoff, exactly as in P. -/

/-- The normalized preceding gap has an exponential tail. -/
def H1 : Prop :=
  let u := fun p : ℕ => if 1 ≤ Nat.count Nat.Prime p then
    ((p : ℝ) - Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) / Real.log p else 2
  let A := fun (f : ℕ → ℝ) (n : ℕ) =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, f p) / (Nat.primeCounting n : ℝ)
  ∀ x : ℝ, 0 ≤ x →
    Tendsto (A (fun p => if x ≤ u p then 1 else 0)) atTop (𝓝 (Real.exp (-x)))

/-- Among primes selected by a lower bound on the preceding gap,
the next normalized gap has the expected survival frequency, with
error measured relative to all primes. No diagonal event occurs here. -/
def H2 : Prop :=
  let u := fun p : ℕ => if 1 ≤ Nat.count Nat.Prime p then
    ((p : ℝ) - Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) / Real.log p else 2
  let v := fun p : ℕ =>
    ((Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) : ℝ) - p) / Real.log p
  let A := fun (f : ℕ → ℝ) (n : ℕ) =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, f p) / (Nat.primeCounting n : ℝ)
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    Tendsto (fun n =>
      A (fun p => if x ≤ u p ∧ y ≤ v p then 1 else 0) n -
      Real.exp (-y) * A (fun p => if x ≤ u p then 1 else 0) n) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381850.main := by
  classical
  intro h₁ h₂
  let u := fun p : ℕ => if 1 ≤ Nat.count Nat.Prime p then
    ((p : ℝ) - Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) / Real.log p else 2
  let v := fun p : ℕ =>
    ((Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) : ℝ) - p) / Real.log p
  let A := fun (f : ℕ → ℝ) (n : ℕ) =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, f p) / (Nat.primeCounting n : ℝ)
  let F := fun x y : ℝ => A (fun p => if x ≤ u p ∧ y ≤ v p then 1 else 0)
  let G := fun x : ℝ => A (fun p => if x ≤ u p ∧ 2 ≤ u p+v p then 1 else 0)
  have geom (p : ℕ) (hp : p.Prime) :
      0 ≤ u p ∧ 0 ≤ v p ∧ (P p ↔ u p+v p < 2) := by
    have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hpre : Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) ≤ p := by
      simpa only [Nat.nth_count hp] using
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
          (Nat.sub_le (Nat.count Nat.Prime p) 1)
    have hnxt : p ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
      simpa only [Nat.nth_count hp] using
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
          (Nat.le_succ (Nat.count Nat.Prime p))
    have hv : 0 ≤ v p :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hnxt)) hlog.le
    unfold u
    by_cases h : 1 ≤ Nat.count Nat.Prime p
    · rw [if_pos h]
      refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast hpre)) hlog.le, hv, ?_⟩
      simp only [P, hp, h, true_and, v, ← add_div, div_lt_iff₀ hlog]
      constructor <;> intro hd <;> linarith
    · rw [if_neg h]
      refine ⟨by norm_num, hv, ?_⟩
      simp only [P, h, false_and, and_false, false_iff, not_lt]
      linarith
  have lim (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Tendsto (F x y) atTop (𝓝 (Real.exp (-(x+y)))) := by
    have hl := (h₂ x y hx hy).add ((h₁ x hx).const_mul (Real.exp (-y)))
    rw [zero_add, ← Real.exp_add, show -y + -x = -(x+y) by ring] at hl
    apply hl.congr'
    filter_upwards with n
    exact sub_add_cancel _ _
  have edge : G 2 = F 2 0 := by
    funext n
    unfold F G A
    congr 1
    apply sum_congr rfl
    intro p hp
    have hv := (geom p (mem_filter.mp hp).2).2.1
    by_cases h : 2 ≤ u p
    · simp [hv,h,show 2 ≤ u p+v p by linarith]
    · simp [h]
  have strip (x h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
      F x (2-x) n - F (x+h) (2-x) n ≤ G x n - G (x+h) n ∧
      G x n - G (x+h) n ≤ F x (2-x-h) n - F (x+h) (2-x-h) n := by
    unfold F G A
    simp only [← sub_div, ← sum_sub_distrib]
    constructor
    · exact div_le_div_of_nonneg_right
        (sum_le_sum fun p _ => (step_bounds (u p) (v p) x h hh).1) (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right
        (sum_le_sum fun p _ => (step_bounds (u p) (v p) x h hh).2) (Nat.cast_nonneg _)
  have tail := staircase F G lim edge strip
  have part (n : ℕ) :
      (Nat.count P (n+1) : ℝ) +
        (∑ p ∈ (range (n+1)).filter Nat.Prime,
          if 0 ≤ u p ∧ 2 ≤ u p+v p then (1 : ℝ) else 0) = Nat.primeCounting n := by
    let S := (range (n+1)).filter Nat.Prime
    have eq : (range (n+1)).filter P = S.filter P := by
      ext p
      simp only [S, mem_filter]
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    rw [Nat.count_eq_card_filter_range, eq, natCast_card_filter, ← sum_add_distrib]
    have hc : (Nat.primeCounting n : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by
      simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, S]
    rw [hc]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hu,_,he⟩ := geom p (mem_filter.mp hp).2
    rcases lt_or_ge (u p+v p) 2 with h|h
    · rw [if_pos (he.mpr h), if_neg (fun h' => h.not_ge h'.2), add_zero]
    · rw [if_neg (fun h' => h.not_gt (he.mp h')), if_pos ⟨hu,h⟩, zero_add]
  have hd : 0 < 1 - 3 / Real.exp 1 ^ 2 := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < Real.exp 1 ^ 2)).mpr
    nlinarith [Real.add_one_le_exp 1]
  apply nth_density P hd
  have hE : 3 * Real.exp (-2) = 3 / Real.exp 1 ^ 2 := by
    rw [Real.exp_neg, show (2 : ℝ) = 1+1 by norm_num, Real.exp_add, sq, div_eq_mul_inv]
  rw [← hE]
  apply (tendsto_const_nhds.sub tail).congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with n hn
  have hn' : (Nat.primeCounting n : ℝ) ≠ 0 := by exact_mod_cast (show Nat.primeCounting n ≠ 0 by omega)
  dsimp only [G,A]
  rw [sub_eq_iff_eq_add, ← add_div, part, div_self hn']

end OMA.R_oeis_a381850_R1
