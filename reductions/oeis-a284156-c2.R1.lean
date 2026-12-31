import OMAStatements.S_oeis_a284156_c2

-- Reduction oeis-a284156-c2.R1 of A284156: 4-untouchable numbers.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a284156_c2_R1

open OMA.S_oeis_a284156_c2 Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.sigma Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3301b4aad2e73f38eda1e35db40dc238aaca991f/proofs/DescartesNumber.descartes_number_unique.R1.H1.lean#L12-L25 (via LTS Wiki)
lemma odd_sigma_square {n : ℕ} : Odd n → Odd (σ 1 n) → IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    intro hn hσ
    have h (i : ℕ) : Odd (p ^ i) := ((Nat.odd_pow_iff hk.ne').1 hn).pow
    rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd] at hσ
    simp [h, Nat.odd_iff] at hσ
    exact ⟨p ^ (k / 2), by rw [← pow_add]; congr 1; omega⟩
  | coprime a b ha hb hab ihA ihB =>
    intro hn hσ
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hσ
    exact (ihA (Nat.odd_mul.1 hn).1 (Nat.odd_mul.1 hσ).1).mul (ihB (Nat.odd_mul.1 hn).2 (Nat.odd_mul.1 hσ).2)

/-- A shifted Goldbach representation supplies a semiprime preimage. -/
lemma hit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    s (p*q) = p+q+1 := by
  have hh := ((Nat.coprime_primes hp hq).mpr h).sum_divisors_mul
  simp only [Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hq] at hh
  unfold s
  nlinarith

lemma divisor_bound {d n : ℕ} (h : d ∣ n) (ht : d < n) : d ≤ s n :=
  single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_properDivisors.mpr ⟨h,ht⟩)

lemma even_bound {n : ℕ} (hn : Even n) : n ≤ 2 * s n := by
  obtain ⟨k,rfl⟩ := hn
  by_cases h : k = 0
  · simp [h]
  have := divisor_bound (show k ∣ k+k from dvd_add (dvd_refl _) (dvd_refl _)) (by omega)
  omega

/-- Prime roots up to X and all roots up to X^(3/4) suffice. -/
lemma square_bound {a X : ℕ} (hx : 0 < X) (h : s (a*a) ≤ X) :
    a ≤ Nat.sqrt (Nat.sqrt X * X) ∨ a ≤ X ∧ a.Prime := by
  by_cases h1 : a ≤ 1
  · left
    apply Nat.le_sqrt.mpr
    have h2 : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    exact Nat.mul_le_mul (by omega) (by omega)
  have ha : a ≤ X :=
    (divisor_bound (dvd_mul_right a a) (by nlinarith)).trans h
  by_cases hp : a.Prime
  · exact Or.inr ⟨ha,hp⟩
  left
  have hb : a.minFac ≤ Nat.sqrt X :=
    Nat.le_sqrt.mpr (by simpa only [pow_two] using (Nat.minFac_sq_le_self (by omega) hp).trans ha)
  obtain ⟨c,hc⟩ := Nat.minFac_dvd a
  have he : a*a = a.minFac*(c*a) := by rw [← mul_assoc, ← hc]
  have ht : c*a < a*a := by
    have hu := (Nat.minFac_prime (show a ≠ 1 by omega)).two_le
    have hw := Nat.mul_le_mul_right (c*a) hu
    have hv : 0 < a*a := Nat.mul_pos (by omega) (by omega)
    omega
  have hl := (divisor_bound (show c*a ∣ a*a from ⟨a.minFac, by rw [mul_comm (c*a), ← he]⟩) ht).trans h
  exact Nat.le_sqrt.mpr (he ▸ Nat.mul_le_mul hb hl)

/-- A general square-root transfer for sublinear errors. -/
lemma smaller (f : ℕ → ℕ) (hf : Tendsto (fun x : ℕ => (f x : ℝ) / x) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => (Nat.sqrt (f x * x) : ℝ) / x) atTop (𝓝 0) := by
  have hu := hf.sqrt
  rw [Real.sqrt_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun x => by positivity)) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hs : (Nat.sqrt (f x * x) : ℝ) ^ 2 ≤ (f x : ℝ) * x := by
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le (f x * x)
  calc
    _ = Real.sqrt (((Nat.sqrt (f x * x) : ℝ) / x) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by rw [div_pow]; field_simp; simpa only [mul_comm] using hs)

lemma prime_error : Tendsto (fun x : ℕ => (x.primeCounting : ℝ) / x) atTop (𝓝 0) := by
  have hu := tendsto_const_nhds (x := Real.log 4 + 1) |>.div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun x => by positivity)) ?_
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le
      (show (0 : ℝ) < 1 by norm_num))] with x hx h
  rw [Nat.floor_natCast] at h
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  apply (div_le_iff₀ hx').mpr
  simpa only [Function.comp_apply, div_mul_eq_mul_div] using h

lemma root_error :
    Tendsto (fun x : ℕ => ((Nat.sqrt (Nat.sqrt x * x) + 1 : ℕ) : ℝ) / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℕ => (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun x : ℕ => (Nat.sqrt x : ℝ) / x) atTop (𝓝 0) := by
    simpa using smaller (fun _ => 1) (by simpa using h)
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
    (smaller Nat.sqrt hs).add h

lemma even_total :
    Tendsto (fun x : ℕ => ((x/2 + 1 : ℕ) : ℝ) / x) atTop (𝓝 (1/2 : ℝ)) := by
  have h : Tendsto (fun x : ℕ => (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (tendsto_const_nhds (x := (1/2 : ℝ))).add h
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
    have ht : (x : ℝ) ≤ 2 * ((x/2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show x ≤ 2 * (x/2+1) by omega)
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
    have ht : 2 * ((x/2 + 1 : ℕ) : ℝ) ≤ (x : ℝ) + 2 := by exact_mod_cast (show 2 * (x/2+1) ≤ x+2 by omega)
    field_simp
    linarith

open scoped Classical

/-- Almost all odd numbers are one more than a sum of distinct primes. -/
def H1 : Prop := Tendsto (fun X : ℕ =>
    (Set.ncard {m : ℕ | m ≤ X ∧ Odd m ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q + 1 = m} : ℝ) / X) atTop (𝓝 0)

/-- First moment of the number of even preimages of even values. -/
def H2 : Prop := ∃ b : ℝ, Tendsto (fun X : ℕ =>
    let E := (range (2*X+1)).filter (fun n => Even n ∧ Even (s n) ∧ s n ≤ X)
    (E.card : ℝ) / X) atTop (𝓝 b)

/-- Extra witnesses beyond one per occupied even value. -/
def H3 : Prop := ∃ c : ℝ, Tendsto (fun X : ℕ =>
    let E := (range (2*X+1)).filter (fun n => Even n ∧ Even (s n) ∧ s n ≤ X)
    ((E.card - (E.image s).card : ℕ) : ℝ) / X) atTop (𝓝 c)

set_option maxHeartbeats 1200000 in
lemma counts (X : ℕ) (hx : 0 < X) :
    let E := (range (2*X+1)).filter (fun n => Even n ∧ Even (s n) ∧ s n ≤ X)
    let u := Set.ncard {m : ℕ | m ≤ X ∧ IsUntouchable m}
    let g := Set.ncard {m : ℕ | m ≤ X ∧ Odd m ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q + 1 = m}
    X/2 + 1 ≤ u + (E.image s).card + (Nat.sqrt (Nat.sqrt X * X) + 1) + X.primeCounting ∧
    u + (E.image s).card ≤ X/2 + 1 + g := by
  let E := (range (2*X+1)).filter (fun n => Even n ∧ Even (s n) ∧ s n ≤ X)
  let F := (range (X/2+1)).image (fun k => k+k)
  let D := E.image s
  let A := (range (Nat.sqrt (Nat.sqrt X * X) + 1)).image (fun a => s (a*a))
  let P := ((range (X+1)).filter Nat.Prime).image (fun a => s (a*a))
  let U := (range (X+1)).filter IsUntouchable
  let G := (range (X+1)).filter (fun m => Odd m ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q + 1 = m)
  have hu : {m : ℕ | m ≤ X ∧ IsUntouchable m} = (U : Set ℕ) := by
    ext; simp [U]
  have hg : {m : ℕ | m ≤ X ∧ Odd m ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q + 1 = m} = (G : Set ℕ) := by
    ext; simp [G]
  have hf : F.card = X/2 + 1 := by
    have hinj : Function.Injective (fun k : ℕ => k+k) := by intro a b h; change a+a = b+b at h; omega
    unfold F
    rw [card_image_of_injective _ hinj, card_range]
  have hm (m : ℕ) : m ∈ F ↔ m ≤ X ∧ Even m := by
    simp only [F,mem_image,mem_range,Even]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨by omega, k,rfl⟩
    · rintro ⟨h,k,rfl⟩
      exact ⟨k,by omega,rfl⟩
  have hj : Disjoint U D := by
    rw [disjoint_left]
    intro m hmU hmD
    obtain ⟨n,_,h⟩ := mem_image.mp hmD
    exact (mem_filter.mp hmU).2 ⟨n,h⟩
  have hlo : F ⊆ U ∪ D ∪ A ∪ P := by
    intro m h
    obtain ⟨hX,hM⟩ := (hm m).mp h
    simp only [mem_union]
    by_cases hU : IsUntouchable m
    · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hU⟩)))
    unfold IsUntouchable at hU
    obtain ⟨n,rfl⟩ := not_not.mp hU
    rcases Nat.even_or_odd n with hn|hn
    · have hb := even_bound hn
      exact Or.inl (Or.inl (Or.inr (mem_image.mpr
        ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),hn,hM,hX⟩,rfl⟩)))
    · have hs : Odd (σ 1 n) := by
        rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
        exact hM.add_odd hn
      obtain ⟨a,rfl⟩ := odd_sigma_square hn hs
      rcases square_bound hx hX with ha|⟨ha,hp⟩
      · exact Or.inl (Or.inr (mem_image.mpr ⟨a,mem_range.mpr (by omega),rfl⟩))
      · exact Or.inr (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,rfl⟩)
  have hhi : U ∪ D ⊆ F ∪ G := by
    intro m h
    apply mem_union.mpr
    rcases mem_union.mp h with hU|hD
    · obtain ⟨hr,ht⟩ := mem_filter.mp hU
      rcases Nat.even_or_odd m with hE|hO
      · exact Or.inl ((hm m).mpr ⟨Nat.le_of_lt_succ (mem_range.mp hr),hE⟩)
      · right
        refine mem_filter.mpr ⟨hr,hO,?_⟩
        rintro ⟨p,q,hp,hq,hpq,he⟩
        exact ht ⟨p*q,(hit hp hq hpq).trans he⟩
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hD
      obtain ⟨_,_,he,hx'⟩ := mem_filter.mp hn
      exact Or.inl ((hm _).mpr ⟨hx',he⟩)
  have ha : A.card ≤ Nat.sqrt (Nat.sqrt X * X) + 1 := card_image_le.trans_eq (card_range _)
  have hp : P.card ≤ X.primeCounting := card_image_le.trans_eq (Nat.count_eq_card_filter_range Nat.Prime _).symm
  have hl := (card_le_card hlo).trans (card_union_le _ _)
  have hl' := card_union_le (U ∪ D) A
  have hh := (card_le_card hhi).trans (card_union_le _ _)
  rw [card_union_of_disjoint hj] at hl' hh
  rw [hu,hg,Set.ncard_coe_finset,Set.ncard_coe_finset]
  change X/2 + 1 ≤ U.card + D.card + _ + _ ∧ U.card + D.card ≤ X/2 + 1 + G.card
  omega

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a284156_c2.main := by
  rintro hg ⟨b,hb⟩ ⟨c,hc⟩
  refine ⟨1/2-b+c,?_⟩
  let E := fun X : ℕ => (range (2*X+1)).filter (fun n => Even n ∧ Even (s n) ∧ s n ≤ X)
  let U := fun X : ℕ => Set.ncard {m : ℕ | m ≤ X ∧ IsUntouchable m}
  let G := fun X : ℕ => Set.ncard {m : ℕ | m ≤ X ∧ Odd m ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q + 1 = m}
  let F := fun X : ℕ => (X/2+1 : ℕ)
  let R := fun X : ℕ => Nat.sqrt (Nat.sqrt X * X) + 1
  have hf : Tendsto (fun X : ℕ => (F X : ℝ)/X -
      (((E X).image s).card : ℝ)/X) atTop (𝓝 (1/2-b+c)) := by
    apply ((even_total.sub hb).add hc).congr'
    filter_upwards with X
    change (F X : ℝ)/X - ((E X).card : ℝ)/X +
      (((E X).card - ((E X).image s).card : ℕ) : ℝ)/X = _
    rw [Nat.cast_sub card_image_le]
    ring
  unfold H1 at hg
  have hl := (hf.sub root_error).sub prime_error
  have hu := hf.add hg
  rw [sub_zero,sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have h : (F X : ℝ) ≤ (U X : ℝ) + (((E X).image s).card : ℝ) + R X + X.primeCounting := by
      exact_mod_cast (counts X hX).1
    change (F X : ℝ)/X - (((E X).image s).card : ℝ)/X - (R X : ℝ)/X -
      (X.primeCounting : ℝ)/X ≤ (U X : ℝ)/X
    simp only [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have h : (U X : ℝ) + (((E X).image s).card : ℝ) ≤ (F X : ℝ) + G X := by
      exact_mod_cast (counts X hX).2
    change (U X : ℝ)/X ≤ (F X : ℝ)/X - (((E X).image s).card : ℝ)/X + (G X : ℝ)/X
    rw [← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end OMA.R_oeis_a284156_c2_R1
