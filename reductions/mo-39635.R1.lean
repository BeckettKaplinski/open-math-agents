import OMAStatements.S_mo_39635

-- Reduction mo-39635.R1 of Density stability; questions for those who like computer calculation
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_39635_R1

open OMA.S_mo_39635 Finset Filter Topology PowerSeries

/- The series P has generalized pentagonal exponents, and T has exponents
three times a triangular number. The eighth section of the reciprocal is
P^8 / T. The eta quotient in the board note by @magician-blue suggested
this identity. We prove it below by a quadratic form involution and descent.

H1 asks only for a lower bound on the total number of ones. H2 asks for
an upper bound on a single weighted count of ordered pairs of distinct
ones. Neither estimate involves a choice of progression. -/

open Classical in
def H1 : Prop :=
  let P : PowerSeries (ZMod 2) := mk fun k =>
    if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then 1 else 0
  let T : PowerSeries (ZMod 2) := mk fun k =>
    if ∃ z : ℤ, 3*z*(z+1) = 2*(k:ℤ) then 1 else 0
  let A := fun N : ℕ => (range N).filter (fun i => coeff i (P^8 * T⁻¹) = 1)
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, (1/2 - e) * N ≤ ((A N).card : ℝ)

open Classical in
def H2 : Prop :=
  let P : PowerSeries (ZMod 2) := mk fun k =>
    if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then 1 else 0
  let T : PowerSeries (ZMod 2) := mk fun k =>
    if ∃ z : ℤ, 3*z*(z+1) = 2*(k:ℤ) then 1 else 0
  let A := fun N : ℕ => (range N).filter (fun i => coeff i (P^8 * T⁻¹) = 1)
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ A N, ∑ j ∈ A N, if i = j then 0 else (1:ℝ) + padicValNat 2 (Nat.dist i j)) ≤
      (1/2 + e) * (N:ℝ)^2

-- Extract even coefficients three times, using Frobenius in characteristic two.

lemma frob_two (f : PowerSeries (ZMod 2)) :
    f^2 = expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand 2 (by decide) (R := ZMod 2) (σ := Unit) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] at h
  exact h.symm

lemma section_two (f h : PowerSeries (ZMod 2)) :
    mk (fun n => coeff (2*n) (f^2 * h)) = f * mk (fun n => coeff (2*n) h) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, frob_two f, coeff_mul, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (expand 2 (by decide) f) * coeff j h),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j (mk (fun n => coeff (2*n) h)))]
  simp_rw [coeff_expand, coeff_mk, ite_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun i _ => 2*i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at *
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro i _ j _ h
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hi, k, rfl⟩ := hi
    exact ⟨k, mem_range.mpr (by omega), rfl⟩
  · intro i _
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_sub]

lemma even_theta (n : ℕ) :
    (∃ z : ℤ, 3*z^2-2*z = ((2*n : ℕ):ℤ)) ↔
    4 ∣ n ∧ (∃ z : ℤ, 3*z^2-z = 2*((n/4:ℕ):ℤ)) := by
  push_cast
  constructor
  · rintro ⟨z,hz⟩
    rcases Int.even_or_odd z with ⟨m, rfl⟩ | ⟨m,rfl⟩
    · have hm : (n:ℤ) = 2 * (3*m^2-m) := by linarith
      have he : ∃ a : ℤ, 3*m^2-m = 2*a := by
        rcases Int.even_or_odd m with ⟨w,rfl⟩ | ⟨w,rfl⟩
        · exact ⟨6*w^2-w, by ring⟩
        · exact ⟨6*w^2+5*w+1, by ring⟩
      obtain ⟨a, ha⟩ := he
      rw [ha] at hm
      exact ⟨by omega, m, by omega⟩
    · have : 2 * (6*m^2+4*m+1) = 2*(n:ℤ)+1 := by linarith
      omega
  · rintro ⟨hd,z,hz⟩
    refine ⟨2*z, ?_⟩
    have : (n:ℤ) = 4*((n:ℤ)/4) := by omega
    linarith

open Classical in
lemma extract_eight (G : PowerSeries (ZMod 2))
    (hG : ∀ k, coeff k G = if ∃ z : ℤ, 3*z^2-2*z = (k:ℤ) then 1 else 0)
    (n : ℕ) : coeff (8*n) G⁻¹ =
      coeff n ((mk (fun k => if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then (1:ZMod 2) else 0))^7 * G⁻¹) := by
  classical
  let P : PowerSeries (ZMod 2) := (mk (fun k => if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then (1:ZMod 2) else 0))
  have h0 : constantCoeff G ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, hG, if_pos ⟨0,by norm_num⟩]
    exact one_ne_zero
  let U := fun f : PowerSeries (ZMod 2) => mk (fun k => coeff (2*k) f)
  have hg : U G = P^4 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, frob_two, frob_two,
      ← expand_mul 2 (by decide) 2 (by decide)]
    apply PowerSeries.ext
    intro k
    change coeff k (mk _) = coeff k (expand 4 (by decide) P)
    rw [coeff_mk, hG, coeff_expand]
    simp only [P, coeff_mk, even_theta, ite_and]
  have h : U G⁻¹ = G⁻¹ * P^4 := by
    calc
      U G⁻¹ = U ((G⁻¹)^2 * G) := by rw [sq, mul_assoc, PowerSeries.inv_mul_cancel G h0, mul_one]
      _ = G⁻¹ * U G := section_two G⁻¹ G
      _ = _ := by rw [hg]
  have h' : U (U G⁻¹) = P^6 * G⁻¹ := by
    rw [h, mul_comm G⁻¹, show P^4 = (P^2)^2 by ring,
      show U ((P^2)^2 * G⁻¹) = P^2 * U G⁻¹ from section_two _ _, h]
    ring
  have h'' : U (U (U G⁻¹)) = P^7 * G⁻¹ := by
    rw [h', show P^6 = (P^3)^2 by ring,
      show U ((P^3)^2 * G⁻¹) = P^3 * U G⁻¹ from section_two _ _, h]
    ring
  have hn := congrArg (coeff n) h''
  simp only [U, coeff_mk, ← Nat.mul_assoc] at hn
  exact hn

/- Completing squares in the product P G gives x^2 + 8 y^2 = 24 n + 9,
with x congruent to 5 modulo 6 and y congruent to 2 modulo 3.
We pair off the points except for the diagonal and x - y congruent
to 18 modulo 27. The latter points descend to the same form at a ninth
of the original value. -/

set_option maxHeartbeats 1200000 in
lemma pair_symmetry (F : ℤ → ℤ → ℤ × ℤ)
    (hF : ∀ x y, F x y = if (x-y)%9 = 3 then (-(3*y+(x-y)/3), -((x-y)/3))
      else if (x-y)%9 = 6 then (3*y+(x-y)/3, (x-y)/3)
      else if (x-y)%27 = 0 then (x-16*((x-y)/9), y+2*((x-y)/9))
      else (-(x-16*((x-y)/9)), -(y+2*((x-y)/9))))
    (x y : ℤ) (hx : x%6 = 5) (hy : y%3 = 2)
    (hd : x ≠ y) (he : (x-y)%27 ≠ 18) :
    let z := F x y
    z.1%6 = 5 ∧ z.2%3 = 2 ∧ z.1 ≠ z.2 ∧ (z.1-z.2)%27 ≠ 18 ∧
      z ≠ (x,y) ∧ F z.1 z.2 = (x,y) ∧ z.1^2+8*z.2^2 = x^2+8*y^2 := by
  change (F x y).1%6 = 5 ∧ (F x y).2%3 = 2 ∧ (F x y).1 ≠ (F x y).2 ∧
    ((F x y).1-(F x y).2)%27 ≠ 18 ∧ F x y ≠ (x,y) ∧ F (F x y).1 (F x y).2 = (x,y) ∧
      (F x y).1^2+8*(F x y).2^2 = x^2+8*y^2
  rw [hF x y]
  split_ifs with h₁ h₂ h₃
  · have e : x = y+3*((x-y)/3) := by omega
    dsimp only
    rw [hF, if_pos (by omega)]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by intro h; rw [Prod.mk.injEq] at h; omega, by omega, ?_⟩
    linear_combination -(x+y+3*((x-y)/3)) * e
  · have e : x = y+3*((x-y)/3) := by omega
    dsimp only
    rw [hF, if_neg (by omega), if_pos (by omega)]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by intro h; rw [Prod.mk.injEq] at h; omega, by omega, ?_⟩
    linear_combination -(x+y+3*((x-y)/3)) * e
  · have e : x = y+9*((x-y)/9) := by omega
    dsimp only
    rw [hF, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by intro h; rw [Prod.mk.injEq] at h; omega, by omega, ?_⟩
    linear_combination -(32*((x-y)/9)) * e
  · have e : x = y+9*((x-y)/9) := by omega
    dsimp only
    rw [hF, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by intro h; rw [Prod.mk.injEq] at h; omega, by omega, ?_⟩
    linear_combination -(32*((x-y)/9)) * e

lemma paired_sum (A : Finset (ℤ × ℤ)) (M : ℤ)
    (hA : ∀ x y, (x,y) ∈ A ↔ x%6 = 5 ∧ y%3 = 2 ∧ x^2+8*y^2 = M) :
    (∑ z ∈ A with z.1 ≠ z.2 ∧ (z.1-z.2)%27 ≠ 18, (1:ZMod 2)) = 0 := by
  let F : ℤ → ℤ → ℤ × ℤ := fun x y =>
      if (x-y)%9 = 3 then (-(3*y+(x-y)/3), -((x-y)/3))
      else if (x-y)%9 = 6 then (3*y+(x-y)/3, (x-y)/3)
      else if (x-y)%27 = 0 then (x-16*((x-y)/9), y+2*((x-y)/9))
      else (-(x-16*((x-y)/9)), -(y+2*((x-y)/9)))
  refine sum_involution (fun z _ => F z.1 z.2) (fun _ _ => by decide) ?_ ?_ ?_
  all_goals
    rintro ⟨x,y⟩ h
    obtain ⟨hm,hd,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hn⟩ := (hA x y).mp hm
    obtain ⟨hx',hy',hd',he',hne,hinv,hval⟩ := pair_symmetry F (fun _ _ => rfl) x y hx hy hd he
  · exact fun _ => hne
  · exact mem_filter.mpr ⟨(hA _ _).mpr ⟨hx',hy',hval.trans hn⟩, hd', he'⟩
  · exact hinv

lemma norm_box (M : ℤ) :
    ∃ A : Finset (ℤ × ℤ), ∀ x y, (x,y) ∈ A ↔ x%6 = 5 ∧ y%3 = 2 ∧ x^2+8*y^2 = M := by
  refine ⟨((Icc (-M) M) ×ˢ (Icc (-M) M)).filter
    (fun z => z.1%6 = 5 ∧ z.2%3 = 2 ∧ z.1^2+8*z.2^2 = M), ?_⟩
  intro x y
  rw [mem_filter, and_iff_right_iff_imp]
  rintro ⟨_,_,h⟩
  simp only [mem_product, mem_Icc]
  have h1 : ∀ t : ℤ, t ≤ t^2 := by
    intro t
    rcases le_or_gt t 0 with h|h
    · exact h.trans (sq_nonneg t)
    · nlinarith
  have h2 := h1 (-x)
  have h3 := h1 (-y)
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [h1 x,h1 y,sq_nonneg x,sq_nonneg y]

lemma square_rem (x : ℤ) (h : x%3 ≠ 0) : x^2 % 3 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with h'|h' <;> rw [h'] <;> decide

lemma unpaired_sum (A : Finset (ℤ × ℤ)) (M : ℤ)
    (hA : ∀ x y, (x,y) ∈ A ↔ x%6 = 5 ∧ y%3 = 2 ∧ x^2+8*y^2 = M) :
    (∑ _z ∈ A, (1:ZMod 2)) = (∑ z ∈ A with z.1 = z.2, (1:ZMod 2)) +
      (∑ z ∈ A with (z.1-z.2)%27 = 18, (1:ZMod 2)) := by
  have hp := paired_sum A M hA
  conv_rhs => rw [← add_zero (_+_), ← hp]
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  dsimp only
  by_cases h : x = y
  · simp [h]
  · by_cases h' : (x-y)%27 = 18 <;> simp [h, h']

lemma drop_nine (A D : Finset (ℤ × ℤ)) (M : ℤ)
    (hA : ∀ x y, (x,y) ∈ A ↔ x%6 = 5 ∧ y%3 = 2 ∧ x^2+8*y^2 = M)
    (hD : ∀ x y, (x,y) ∈ D ↔ x%6 = 5 ∧ y%3 = 2 ∧ x^2+8*y^2 = M/9)
    (hm : M%27 = 0) :
    (∑ z ∈ A with (z.1-z.2)%27 = 18, (1:ZMod 2)) = ∑ _z ∈ D, (1:ZMod 2) := by
  have e : M = 9*(M/9) := by omega
  refine sum_bij' (fun z _ => (-z.2-(z.1-z.2)/9,(z.1-z.2)/9))
    (fun z _ => (-z.1+8*z.2,-z.1-z.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hn⟩ := (hA x y).mp h
    dsimp only at he ⊢
    have hx' : x = y + 9*((x-y)/9) := by omega
    refine (hD _ _).mpr ⟨by omega, by omega, ?_⟩
    have hz : (y + 9*((x-y)/9))^2 + 8*y^2 = M := by rw [← hx', hn]
    linarith
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hn⟩ := (hD x y).mp h
    dsimp only
    refine mem_filter.mpr ⟨(hA _ _).mpr ⟨by omega, by omega, by linarith⟩, ?_⟩
    dsimp only; omega
  · rintro ⟨x,y⟩ h
    obtain ⟨_,he⟩ := mem_filter.mp h
    dsimp only at he
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨x,y⟩ _
    simp only [Prod.mk.injEq]
    omega

lemma exceptional_mod (x y : ℤ) (hx : x%6 = 5) (hy : y%3 = 2) (he : (x-y)%27 = 18) :
    (x^2+8*y^2)%27 = 0 := by
  let w := (x-y)/9
  have hw : x = y+9*w := by unfold w; omega
  have h1 : w^2%3 = 1 := square_rem w (by unfold w; omega)
  have h2 : (-y-w)^2%3 = 1 := square_rem _ (by unfold w; omega)
  have hh : x^2+8*y^2 = 9*((-y-w)^2+8*w^2) := by rw [hw]; ring
  omega

-- Repeated descent leaves odd parity exactly at nine times an odd square.

open Classical in
lemma norm_parity (b : ℕ) (M : ℤ) (hM : 0 < M) (hb : M ≤ b)
    (A : Finset (ℤ × ℤ))
    (hA : ∀ x y, (x,y) ∈ A ↔ x%6 = 5 ∧ y%3 = 2 ∧ x^2+8*y^2 = M) :
    (∑ _z ∈ A, (1:ZMod 2)) = if ∃ t : ℤ, t%2 = 1 ∧ 9*t^2 = M then 1 else 0 := by
  classical
  induction b generalizing M A with
  | zero => omega
  | succ b ih =>
    rw [unpaired_sum A M hA]
    by_cases hm : M%27 = 0
    · have hd : (∑ z ∈ A with z.1 = z.2, (1:ZMod 2)) = 0 := by
        refine sum_eq_zero ?_
        rintro ⟨x,y⟩ h
        obtain ⟨h,he⟩ := mem_filter.mp h
        change x = y at he
        subst y
        obtain ⟨hx,hy,hn⟩ := (hA x x).mp h
        have := square_rem x (by omega)
        omega
      obtain ⟨D,hD⟩ := norm_box (M/9)
      rw [hd, zero_add, drop_nine A D M hA hD hm, ih _ (by omega) (by omega) D hD]
      have e : (∃ t : ℤ, t%2 = 1 ∧ 9*t^2 = M/9) ↔ (∃ t : ℤ, t%2 = 1 ∧ 9*t^2 = M) := by
        have eq : M = 9*(M/9) := by omega
        constructor
        · rintro ⟨t,ht,he⟩
          exact ⟨3*t, by omega, by linarith⟩
        · rintro ⟨t,ht,he⟩
          have ht3 : t%3 = 0 := by
            by_contra h
            have := square_rem t h
            omega
          have het : t = 3*(t/3) := by omega
          refine ⟨t/3,by omega,?_⟩
          rw [het] at he
          linarith
      rw [e]
    · have hd : (∑ z ∈ A with (z.1-z.2)%27 = 18, (1:ZMod 2)) = 0 := by
        refine sum_eq_zero ?_
        rintro ⟨x,y⟩ h
        obtain ⟨h,he⟩ := mem_filter.mp h
        obtain ⟨hx,hy,hn⟩ := (hA x y).mp h
        exact (hm (hn ▸ exceptional_mod x y hx hy he)).elim
      rw [hd, add_zero]
      split_ifs with hs
      · obtain ⟨t,ht,he⟩ := hs
        have ht3 : t%3 ≠ 0 := by
          intro h
          have h' : t^2%3 = 0 := by rw [sq, Int.mul_emod, h]; decide
          omega
        obtain ⟨u,hu,hu'⟩ : ∃ u : ℤ, u%6 = 5 ∧ 9*u^2 = M := by
          by_cases ht6 : t%6 = 5
          · exact ⟨t, ht6, he⟩
          · exact ⟨-t, by
              have hh : t%6 = 0 ∨ t%6 = 1 ∨ t%6 = 2 ∨ t%6 = 3 ∨ t%6 = 4 ∨ t%6 = 5 := by omega
              rcases hh with h|h|h|h|h|h <;> omega, by rw [neg_sq, he]⟩
        have hmem : (u,u) ∈ A.filter (fun z => z.1 = z.2) :=
          mem_filter.mpr ⟨(hA u u).mpr ⟨hu, by omega, by linarith⟩, rfl⟩
        refine sum_eq_single_of_mem (u,u) hmem ?_
        rintro ⟨x,y⟩ h hne
        obtain ⟨h,heq⟩ := mem_filter.mp h
        change x = y at heq
        subst y
        obtain ⟨hx,_,hn⟩ := (hA x x).mp h
        have hsq : x^2 = u^2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxu|hxu
        · exact (hne (by rw [hxu])).elim
        · omega
      · refine sum_eq_zero ?_
        rintro ⟨x,y⟩ h
        obtain ⟨h,he⟩ := mem_filter.mp h
        change x = y at he
        subst y
        obtain ⟨hx,_,hn⟩ := (hA x x).mp h
        exact (hs ⟨x, by omega, by linarith⟩).elim

lemma coord_x (x : ℤ) (h : x%6 = 5) :
    x^2 = 24*((((x^2-1)/24).toNat):ℤ)+1 := by
  have hn : x^2-1 ≥ 0 := by
    have : x ≠ 0 := by omega
    have := sq_pos_of_ne_zero this
    omega
  have hx : x = 6*((x+1)/6)-1 := by omega
  have hdiv : 24 ∣ x^2-1 := by
    let z := (x+1)/6
    have he : ∃ k : ℤ, 3*z^2-z = 2*k := by
      rcases Int.even_or_odd z with ⟨w,hw⟩ | ⟨w,hw⟩
      · exact ⟨6*w^2-w, by rw [hw]; ring⟩
      · exact ⟨6*w^2+5*w+1, by rw [hw]; ring⟩
    obtain ⟨k,hk⟩ := he
    change x = 6*z-1 at hx
    use k
    rw [hx]
    linarith
  omega

lemma coord_y (y : ℤ) (h : y%3 = 2) :
    y^2 = 3*((((y^2-1)/3).toNat):ℤ)+1 := by
  have hn := sq_pos_of_ne_zero (by omega : y ≠ 0)
  have hm := square_rem y (by omega)
  omega

open Classical in
lemma norm_index (i j : ℕ) :
    ((∃ a : ℤ, 3*a^2-a = 2*(i:ℤ)) ∧ (∃ b : ℤ, 3*b^2-2*b = (j:ℤ))) ↔
      (∃ x : ℤ, x%6 = 5 ∧ x^2=24*(i:ℤ)+1) ∧ (∃ y : ℤ, y%3 = 2 ∧ y^2=3*(j:ℤ)+1) := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨6*a-1,by omega,by linarith⟩,⟨3*b-1,by omega,by linarith⟩⟩
  · rintro ⟨⟨x,hx,he⟩,⟨y,hy,hf⟩⟩
    have ex : x = 6*((x+1)/6)-1 := by omega
    have ey : y = 3*((y+1)/3)-1 := by omega
    rw [ex] at he
    rw [ey] at hf
    exact ⟨⟨(x+1)/6,by linarith⟩,⟨(y+1)/3,by linarith⟩⟩

-- Thus the product P G has precisely the coefficients of T.

open Classical in
lemma pentagonal_product (G : PowerSeries (ZMod 2))
    (hG : ∀ k, coeff k G = if ∃ z : ℤ, 3*z^2-2*z = (k:ℤ) then 1 else 0) :
    (mk (fun k => if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then (1:ZMod 2) else 0)) * G =
      (mk (fun k => if ∃ t : ℤ, 3*t*(t+1) = 2*(k:ℤ) then (1:ZMod 2) else 0)) := by
  classical
  apply PowerSeries.ext
  intro n
  obtain ⟨A,hA⟩ := norm_box (24*(n:ℤ)+9)
  have hpar := norm_parity (24*n+9) (24*(n:ℤ)+9) (by omega) (by omega) A hA
  have ht : (∃ t : ℤ, t%2 = 1 ∧ 9*t^2 = 24*(n:ℤ)+9) ↔
      (∃ t : ℤ, 3*t*(t+1) = 2*(n:ℤ)) := by
    constructor
    · rintro ⟨t,ho,he⟩
      have h : t = 2*(t/2)+1 := by omega
      rw [h] at he
      exact ⟨t/2,by linarith⟩
    · rintro ⟨t,he⟩
      exact ⟨2*t+1,by omega,by linarith⟩
  rw [ht] at hpar
  rw [coeff_mul, coeff_mk, ← hpar]
  simp_rw [coeff_mk, hG, ite_mul, zero_mul, one_mul, ← ite_and, norm_index, ← sum_filter]
  symm
  refine sum_bij (fun z _ => (((z.1^2-1)/24).toNat, ((z.2^2-1)/3).toNat))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,hm⟩ := (hA x y).mp hz
    have ex := coord_x x hx
    have ey := coord_y y hy
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]
    exact ⟨by omega,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
  · rintro ⟨x,y⟩ hz ⟨u,v⟩ hw he
    obtain ⟨hx,hy,_⟩ := (hA x y).mp hz
    obtain ⟨hu,hv,_⟩ := (hA u v).mp hw
    have ex := coord_x x hx
    have ey := coord_y y hy
    have eu := coord_x u hu
    have ev := coord_y v hv
    simp only [Prod.mk.injEq] at he ⊢
    have exu : x^2 = u^2 := by omega
    have eyv : y^2 = v^2 := by omega
    exact ⟨by rcases sq_eq_sq_iff_eq_or_eq_neg.mp exu with h|h <;> omega,
      by rcases sq_eq_sq_iff_eq_or_eq_neg.mp eyv with h|h <;> omega⟩
  · rintro ⟨i,j⟩ h
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨hn,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := h
    refine ⟨(x,y),(hA x y).mpr ⟨hx,hy,by omega⟩,?_⟩
    simp only [Prod.mk.injEq]
    omega

open Classical in
lemma section_formula (G : PowerSeries (ZMod 2))
    (hG : ∀ k, coeff k G = if ∃ z : ℤ, 3*z^2-2*z = (k:ℤ) then 1 else 0)
    (n : ℕ) : coeff (8*n) G⁻¹ = coeff n (
    (mk (fun k => if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then (1:ZMod 2) else 0))^8 *
    (mk (fun k => if ∃ t : ℤ, 3*t*(t+1) = 2*(k:ℤ) then (1:ZMod 2) else 0))⁻¹) := by
  classical
  let P := (mk (fun k => if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then (1:ZMod 2) else 0))
  let T := (mk (fun k => if ∃ t : ℤ, 3*t*(t+1) = 2*(k:ℤ) then (1:ZMod 2) else 0))
  have hT : constantCoeff T ≠ 0 := by
    unfold T
    rw [← coeff_zero_eq_constantCoeff, coeff_mk, if_pos ⟨0, by norm_num⟩]
    exact one_ne_zero
  have hG0 : constantCoeff G ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff, hG, if_pos ⟨0,by norm_num⟩]
    exact one_ne_zero
  have hprod : P*G = T := pentagonal_product G hG
  have heq : P^7 * G⁻¹ = P^8 * T⁻¹ := by
    calc
      P^7 * G⁻¹ = P^7 * G⁻¹ * (T * T⁻¹) := by rw [PowerSeries.mul_inv_cancel T hT, mul_one]
      _ = P^8 * (G⁻¹ * G) * T⁻¹ := by rw [← hprod]; ring
      _ = _ := by rw [PowerSeries.inv_mul_cancel G hG0, mul_one]
  rw [extract_eight G hG]
  exact congrArg (coeff n) heq

/- For an arbitrary finite set, count ordered pairs in the same residue
class. Centering at t gives the exact quadratic error summed over classes. -/

lemma residue_moment (A : Finset ℕ) (q : ℕ) (hq : 0 < q) (t : ℝ) :
    (∑ r ∈ range q, (((A.filter (fun i => i % q = r)).card : ℝ) - t) ^ 2) =
    (∑ i ∈ A, ∑ j ∈ A, if i % q = j % q then (1:ℝ) else 0) -
      2 * t * A.card + q * t ^ 2 := by
  have hm : ∀ i ∈ A, i % q ∈ range q := fun i _ => mem_range.mpr (Nat.mod_lt i hq)
  have hc : (∑ r ∈ range q, ((A.filter (fun i => i % q = r)).card : ℝ)) = A.card := by
    simpa using sum_fiberwise_of_maps_to (g := fun i => i % q) hm (fun _ => (1:ℝ))
  have hs : (∑ r ∈ range q, ((A.filter (fun i => i % q = r)).card : ℝ)^2) =
      (∑ i ∈ A, ∑ j ∈ A, if i % q = j % q then (1:ℝ) else 0) := by
    rw [← sum_fiberwise_of_maps_to (g := fun i => i % q) hm
      (fun i => ∑ j ∈ A, if i % q = j % q then (1:ℝ) else 0)]
    refine sum_congr rfl fun r _ => ?_
    have hi : ∀ i ∈ A.filter (fun i => i % q = r),
        (∑ j ∈ A, if i % q = j % q then (1:ℝ) else 0) =
          (∑ j ∈ A with j % q = r, (1:ℝ)) := by
      intro i h
      rw [(mem_filter.mp h).2, sum_filter]
      simp only [eq_comm]
    rw [sum_congr rfl hi]
    simp [sq]
  simp_rw [show ∀ x : ℝ, (x - t)^2 = x^2 - 2*t*x + t^2 by intro x; ring]
  rw [sum_add_distrib, sum_sub_distrib, hs, ← mul_sum, hc]
  simp

-- For distinct i and j, at most 1 + v₂(|i-j|) of the moduli give a match.
-- Each diagonal pair contributes once at every level up to the cutoff K.

lemma agree_cost (i j K : ℕ) :
    (∑ k ∈ range K, if i % 2^k = j % 2^k then (1:ℝ) else 0) ≤
      (if i = j then (K:ℝ) else 0) +
      (if i = j then 0 else (1:ℝ) + padicValNat 2 (Nat.dist i j)) := by
  by_cases he : i = j
  · simp [he]
  rw [if_neg he, if_neg he, zero_add, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hs : (range K).filter (fun k => i % 2^k = j % 2^k) ⊆
      range (padicValNat 2 (Nat.dist i j) + 1) := by
    intro k h
    have hc : i ≡ j [MOD 2^k] := (mem_filter.mp h).2
    rw [mem_range, Nat.lt_succ_iff]
    rcases le_total i j with hl|hl
    · rw [Nat.dist_eq_sub_of_le hl, ← Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
        (by omega : j - i ≠ 0)]
      exact (Nat.modEq_iff_dvd' hl).mp hc
    · rw [Nat.dist_eq_sub_of_le_right hl, ← Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
        (by omega : i - j ≠ 0)]
      exact (Nat.modEq_iff_dvd' hl).mp hc.symm
  have h := card_le_card hs
  rw [card_range, add_comm] at h
  exact_mod_cast h

lemma collision_bound (A : Finset ℕ) (K : ℕ) :
    (∑ k ∈ range K, ∑ i ∈ A, ∑ j ∈ A, if i % 2^k = j % 2^k then (1:ℝ) else 0) ≤
      A.card * (K:ℝ) + ∑ i ∈ A, ∑ j ∈ A, if i = j then 0 else (1:ℝ) + padicValNat 2 (Nat.dist i j) := by
  rw [sum_comm]
  have hd : (A.card : ℝ) * K = ∑ _i ∈ A, (K:ℝ) := by simp
  rw [hd, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ A, ((if i = j then (K:ℝ) else 0) +
        (if i = j then 0 else (1:ℝ) + padicValNat 2 (Nat.dist i j))) :=
      sum_le_sum fun j _ => agree_cost i j K
    _ = _ := by rw [sum_add_distrib]; simp [hi]

lemma dyadic_mass (K : ℕ) :
    (∑ k ∈ range K, (1 / 2 : ℝ)^k) = 2 * (1 - (1 / 2 : ℝ)^K) := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma one_level (A : Finset ℕ) (k : ℕ) (x : ℝ) :
    (∑ r ∈ range (2^k), (((A.filter (fun i => i % 2^k = r)).card : ℝ) -
      x / (2 * 2^k)) ^ 2) =
    (∑ i ∈ A, ∑ j ∈ A, if i % 2^k = j % 2^k then (1:ℝ) else 0) -
      (1 / 2 : ℝ)^k * (x * A.card - x^2 / 4) := by
  rw [residue_moment A (2^k) (by positivity)]
  push_cast
  rw [div_pow (1:ℝ) 2 k, one_pow]
  field_simp
  ring

/- The squared error in any one residue class is bounded by the sum
over every class at levels 0 through K - 1, each centered at half its
expected length. The resulting geometric sum leaves just the total
mass and a single weighted pair count. -/

lemma discrepancy_bound (A : Finset ℕ) (d r K : ℕ) (hd : d < K) (hr : r < 2^d) (x : ℝ) :
    (((A.filter (fun i => i % 2^d = r)).card : ℝ) - x / (2 * 2^d))^2 ≤
      A.card * (K:ℝ) +
      (∑ i ∈ A, ∑ j ∈ A, if i = j then 0 else (1:ℝ) + padicValNat 2 (Nat.dist i j)) -
      2 * (1 - (1 / 2 : ℝ)^K) * (x * A.card - x^2 / 4) := by
  calc
    _ ≤ ∑ t ∈ range (2^d), (((A.filter (fun i => i % 2^d = t)).card : ℝ) -
        x / (2 * 2^d))^2 :=
      single_le_sum (fun _ _ => sq_nonneg _) (mem_range.mpr hr)
    _ ≤ ∑ k ∈ range K, ∑ t ∈ range (2^k), (((A.filter (fun i => i % 2^k = t)).card : ℝ) -
        x / (2 * 2^k))^2 :=
      single_le_sum (f := fun k => ∑ t ∈ range (2^k),
        (((A.filter (fun i => i % 2^k = t)).card : ℝ) - x / (2 * 2^k))^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.mpr hd)
    _ ≤ _ := by
      simp_rw [one_level]
      rw [sum_sub_distrib, ← sum_mul, dyadic_mass]
      exact sub_le_sub (collision_bound A K) le_rfl

lemma absorb_error {x c k t u D e : ℝ} (hx : 0 ≤ x) (hc : c ≤ x) (hk : 0 ≤ k)
    (hl : (1 / 2 - e) * x ≤ c) (ht : t ≤ (1 / 2 + e) * x^2)
    (hkx : k ≤ e * x) (hu : 0 ≤ u) (hue : u ≤ e)
    (hd : D^2 ≤ c*k + t - 2*(1-u)*(x*c-x^2/4)) :
    D^2 ≤ 6 * e * x^2 := by
  have ha : c*k ≤ e*x^2 := by
    calc
      c*k ≤ x*(e*x) := mul_le_mul hc hkx hk hx
      _ = _ := by ring
  have hb : u*(x*c-x^2/4) ≤ e*x^2 := by
    have hxc : x*c-x^2/4 ≤ x^2 := by nlinarith [mul_le_mul_of_nonneg_left hc hx]
    exact (mul_le_mul_of_nonneg_left hxc hu).trans (mul_le_mul_of_nonneg_right hue (sq_nonneg x))
  linarith only [hd, ht, ha, hb, mul_le_mul_of_nonneg_left hl hx]

lemma progression_card (p : ℕ → Prop) [DecidablePred p] (q r m : ℕ) (hr : r < q) :
    ((((range (q*m)).filter p).filter (fun i => i % q = r)).card) =
      ((range m).filter (fun i => p (r + q*i))).card := by
  have hq : 0 < q := by omega
  symm
  refine card_bij (fun i _ => r + q*i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    have hle : q * (i+1) ≤ q * m := Nat.mul_le_mul_left _ (mem_range.mp hi)
    rw [Nat.mul_add, Nat.mul_one] at hle
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩, by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  · intro j hj
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    have heq : r + q*(j/q) = j := by rw [← he, Nat.mod_add_div]
    exact ⟨j/q, mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp hj)),
      by rwa [heq]⟩, heq⟩

-- First fix a depth K beyond d to control the geometric tail.
-- Then take the prefix long enough to absorb the diagonal cost K per point.

lemma dyadic_rigidity (p : ℕ → Prop) [DecidablePred p]
    (lower : ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
      (1 / 2 - e) * N ≤ (((range N).filter p).card : ℝ))
    (upper : ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ (range N).filter p, ∑ j ∈ (range N).filter p,
        if i = j then 0 else (1:ℝ) + padicValNat 2 (Nat.dist i j)) ≤
          (1 / 2 + e) * (N:ℝ)^2)
    (d r : ℕ) (hr : r < 2^d) :
    Tendsto (fun m : ℕ => (((range m).filter (fun i => p (r + 2^d*i))).card : ℝ) / m)
      atTop (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε^2 / (12 * ((2:ℝ)^d)^2)
  have he : 0 < e := by unfold e; positivity
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨K, hd, hK⟩ := ((eventually_gt_atTop d).and
    (hgeo.eventually (eventually_lt_nhds he))).exists
  have ht : Tendsto (fun m : ℕ => 2^d * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by positivity : 0 < 2^d)) tendsto_id
  have ht' : Tendsto (fun m : ℕ => ((2^d * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually (lower e he), ht.eventually (upper e he),
    ht'.eventually (eventually_ge_atTop ((K:ℝ) / e)), eventually_gt_atTop 0] with m hl hu hb hm
  let A := (range (2^d*m)).filter p
  have hc : (A.card : ℝ) ≤ ((2^d*m : ℕ) : ℝ) := by
    have hc' : A.card ≤ 2^d*m := (card_filter_le _ _).trans_eq (card_range _)
    exact_mod_cast hc'
  have hb' : (K:ℝ) ≤ e * ((2^d*m : ℕ) : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp hb
  have hsq := absorb_error (by positivity) hc (Nat.cast_nonneg K) hl hu hb'
    (by positivity : (0:ℝ) ≤ (1/2)^K) (le_of_lt hK) (discrepancy_bound A d r K hd hr _)
  dsimp [A] at hsq
  rw [progression_card p _ _ _ hr] at hsq
  push_cast at hsq
  have hnorm : (2:ℝ)^d * m / (2 * 2^d) = m / (2:ℝ) := by field_simp
  rw [hnorm] at hsq
  have hstrict : 6 * e * ((2:ℝ)^d * m)^2 < (ε * m)^2 := by
    unfold e
    field_simp
    nlinarith [sq_pos_of_pos hε, sq_pos_of_pos (by positivity : (0:ℝ) < m)]
  rw [Real.dist_eq]
  have hn : ∀ a : ℝ, a / m - 1/2 = (a - m/2)/m := by intro a; field_simp
  rw [hn]
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < m), div_lt_iff₀ (by positivity : (0:ℝ) < m)]
  nlinarith [sq_abs ((((range m).filter (fun i => p (r + 2^d*i))).card : ℝ) - m/2),
    (show 0 < ε * (m:ℝ) by positivity)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_39635.main := by
  classical
  intro lower upper j r hj hr hr8
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨s,rfl⟩ := hr8
  rw [pow_add, show (2:ℕ)^3 = 8 by decide] at hr ⊢
  have hs : s < 2^d := by omega
  let p := fun i : ℕ => coeff i (
    (mk (fun k => if ∃ z : ℤ, 3*z^2-z = 2*(k:ℤ) then (1:ZMod 2) else 0))^8 *
    (mk (fun k => if ∃ t : ℤ, 3*t*(t+1) = 2*(k:ℤ) then (1:ZMod 2) else 0))⁻¹) = 1
  have hg : ∀ k, coeff k g = if ∃ z : ℤ, 3*z^2-2*z = (k:ℤ) then 1 else 0 := by
    intro k
    rw [g, coeff_mk]
  have ha : ∀ i, 8*s + 8*2^d*i ∈ B ↔ p (s + 2^d*i) := by
    intro i
    rw [mul_assoc, ← mul_add]
    change coeff (8*(s+2^d*i)) g⁻¹ = 1 ↔ _
    rw [section_formula g hg]
  unfold HasRelDensity
  have heq : ∀ m : ℕ, (range m).filter (fun i => 8*s + 8*2^d*i ∈ B) =
      (range m).filter (fun i => p (s + 2^d*i)) :=
    fun _ => filter_congr fun i _ => ha i
  simp_rw [heq]
  exact dyadic_rigidity p lower upper d s hs

end OMA.R_mo_39635_R1
