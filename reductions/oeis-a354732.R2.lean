import OMAStatements.S_oeis_a354732

/-!
# A354732. Single-prime frequencies and the first appearance of a prime

The sequence is due to David James Sycamore. The formal statement is
by Sudharsan Rajendiran. This reduction proves unconditional estimates
and coverage results. Only the final implications use H1 and H2.
Credit: @ksepehr with Codex. The local exclusion argument is inspired
by @mariebks on the desk. The coprime estimates and slowly growing scale
adapt our earlier proof for A254669 (open-math-agents PR 290444).

Proof map:
* primeSieve through tailBound give tightness of the scaled values.
* shifting transfers this to upper bounds on divisibility frequencies.
  supportCoverage proves unconditional occurrence criteria. primeCounts
  contains the two conditional implications.
* densityProducts through evenTail bound how many even values above
  a fresh prime p can have appeared before its introduction.
* firstAppearing rules out a mixed introduction at all late positions.
  See finite_inversions and late_test near the end for the precise results.
All indexing in the proof uses val i = a (i+1).
-/

/- Basic greedy properties. Adapted from the independently checked
one-pair proof by @jh005479-sudo, in particular the first part of
ParallelOnePair.arithmetic_of_windows. The large prime extension
is also in @perturbedmuffin's note on the desk. -/
-- Source: https://github.com/jh005479-sudo/open-math-agents/blob/5d6f06fb2de19df0da61435c835d1964b9af5d26/reductions/oeis-a354732.R1.lean

namespace OMA.R_oeis_a354732_R2

open OMA.S_oeis_a354732 Finset Real
/-- The odd primes need only approach their natural single-prime frequencies
on common prefixes. The prime 2 has a separate positive lower bound. -/
def H1 : Prop :=
  ∀ D A B : ℕ, ∃ N ≥ B, ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ D →
    A*N ≤ A*p*((range N).filter (fun i => p ∣ a (i+1))).card + N

/-- When a term is a prime times the least prime factor of the previous
three terms' product, the prime already divides a previous term. -/
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → a (n+4) = p*(a (n+1)*a (n+2)*a (n+3)).minFac →
    ∃ i < n+3, p ∣ a (i+1)

open scoped Classical

/- The product J controls the coprime count, has a bounded 24th moment, and bounds losses in residue classes. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem primeSieve :
    let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
    (∀ {p : ℕ} (_hp : Nat.Prime p), 0 < 1 - 1 / Real.sqrt p) ∧
    (∀ (m : ℕ), 1 ≤ J m) ∧
    (∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b), J (a*b) ≤ J a * J b) ∧
    (∀ {m : ℕ} (_hm : 0 < m) (T : ℕ), (T:ℝ) ≤ J m ^ 2 * (((Icc 1 T).filter fun v => v.Coprime m).card:ℝ)) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ,
        (∑ v ∈ Icc 1 X, (∏ p ∈ v.primeFactors, (1 - 1 / Real.sqrt p)⁻¹) ^ (24:ℕ)) ≤ C * X) ∧
    (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
        (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
        (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
          ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + m.primeFactors.card) ∧
    (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
        (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
        (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
          ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + 2 * Real.sqrt m) := by
  intro J

  let sieveMass (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / Real.sqrt p)⁻¹
  let avoid (D : Finset ℕ) (T : ℕ) :=
    (Icc 1 T).filter fun v => ∀ p ∈ D, ¬ p ∣ v
  let momentFactor (p : ℕ) : ℝ :=
    ((1 - 1 / Real.sqrt p)⁻¹) ^ (24 : ℕ)
  let momentBound (p : ℕ) : ℝ :=
    (24 * 4^24 : ℝ) * ((p : ℝ) ^ (3/2 : ℝ))⁻¹
  let momentWeight (P : Finset ℕ) (v : ℕ) : ℝ :=
    ∏ p ∈ P, if p ∣ v then momentFactor p else 1

  have sievePositive {p : ℕ} (hp : Nat.Prime p) : 0 < 1 - 1 / Real.sqrt p := by
    have h : 1 < Real.sqrt p := by
      simpa using Real.sqrt_lt_sqrt zero_le_one (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)

  have mass_one {D : Finset ℕ} (h : ∀ p ∈ D, Nat.Prime p) : 1 ≤ sieveMass D :=
    one_le_prod (fun p hp => (one_le_inv₀ (sievePositive (h p hp))).mpr (sub_le_self _ (by positivity)))

  have remove_prime (D : Finset ℕ) (X : ℕ) {p : ℕ} (hp : Nat.Prime p) :
      (avoid D X).card ≤ (avoid (insert p D) X).card + (avoid D (X/p)).card := by
    have hs : avoid D X ⊆ avoid (insert p D) X ∪ (avoid D (X/p)).image (p * ·) := by
      intro v hv
      obtain ⟨hi,hD⟩ := mem_filter.mp hv
      by_cases h : p ∣ v
      · obtain ⟨k,rfl⟩ := h
        obtain ⟨h0,hk⟩ := mem_Icc.mp hi
        refine mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.pos_of_mul_pos_left h0, (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])⟩,
          ?_⟩,rfl⟩)
        exact fun r hr hd => hD r hr (dvd_mul_of_dvd_right hd p)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,by simpa using And.intro h hD⟩)
    exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

  have sieveCount (R D : Finset ℕ) (T C : ℕ) (hr : ∀ p ∈ R, Nat.Prime p)
      (hc : ∀ X ≤ T, (avoid (D ∪ R) X).card ≤ C) :
      ∀ X ≤ T, ((avoid D X).card:ℝ) ≤ sieveMass R * √C * √X := by
    induction R using Finset.induction_on generalizing D with
    | empty =>
      intro X hx
      have h1 : (avoid D X).card ≤ C := by simpa using hc X hx
      have h2 : (avoid D X).card ≤ X := by
        simpa using card_le_card (show avoid D X ⊆ Icc 1 X from filter_subset ..)
      unfold sieveMass; rw [prod_empty,one_mul,← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact_mod_cast Nat.mul_le_mul h1 h2
    | @insert p R hp ih =>
      have h := hr p (mem_insert_self ..)
      have hu : D ∪ insert p R = insert p D ∪ R := by
        ext; simp
      rw [hu] at hc
      have ih' := ih (insert p D) (fun r hr' => hr r (mem_insert_of_mem hr')) hc
      have hm : 0 ≤ sieveMass (insert p R) := zero_le_one.trans (mass_one hr)
      have he : sieveMass R = (1 - 1 / Real.sqrt p) * sieveMass (insert p R) := by
        unfold sieveMass; rw [prod_insert hp,←mul_assoc,mul_inv_cancel₀ (sievePositive h).ne',one_mul]
      intro X
      induction X using Nat.strong_induction_on with
      | h X recX =>
        intro hx
        by_cases h0 : X = 0
        · simp [h0,avoid]
        have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero h0) h.one_lt
        have hdiv : √((X/p:ℕ):ℝ) ≤ √(X:ℝ) / √(p:ℝ) := by
          rw [← Real.sqrt_div (by positivity)]
          exact Real.sqrt_le_sqrt Nat.cast_div_le
        calc
          _ ≤ ((avoid (insert p D) X).card:ℝ) + ((avoid D (X/p)).card:ℝ) := by
            exact_mod_cast remove_prime D X h
          _ ≤ sieveMass R * √C * √X + sieveMass (insert p R) * √C * √((X/p:ℕ):ℝ) :=
            add_le_add (ih' X hx) (recX (X/p) hlt (hlt.le.trans hx))
          _ ≤ sieveMass R * √C * √X + sieveMass (insert p R) * √C * (√(X:ℝ) / √(p:ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv (by positivity))
          _ = _ := by rw [he]; ring

  have J_one (m : ℕ) : 1 ≤ J m :=
    mass_one (D:=m.primeFactors) fun _ => Nat.prime_of_mem_primeFactors

  have J_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : J (a*b) ≤ J a * J b := by
    unfold J
    rw [←prod_union_inter, Nat.primeFactors_mul ha.ne' hb.ne']
    apply le_mul_of_one_le_right
    · rw [← Nat.primeFactors_mul ha.ne' hb.ne']
      exact zero_le_one.trans (J_one _)
    exact mass_one (D:=a.primeFactors ∩ b.primeFactors) fun _ h =>
      Nat.prime_of_mem_primeFactors (mem_inter.mp h).1

  have J_avoid {m : ℕ} (hm : 0 < m) (T : ℕ) :
      (T:ℝ) ≤ J m ^ 2 * (((Icc 1 T).filter fun v => v.Coprime m).card:ℝ) := by
    let C := ((Icc 1 T).filter fun v => v.Coprime m).card
    have hc : ∀ X ≤ T, (avoid (∅ ∪ m.primeFactors) X).card ≤ C := by
      intro X hx
      rw [empty_union]
      apply card_le_card
      intro v hv
      obtain ⟨hi,hD⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨Icc_subset_Icc_right hx hi,?_⟩
      by_contra h
      obtain ⟨p,hp,hd,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact hD p (hp.mem_primeFactors hpm hm.ne') hd
    have hu : (T:ℝ) ≤ J m * √C * √T := by
      have h := sieveCount m.primeFactors ∅ T C
        (fun _ => Nat.prime_of_mem_primeFactors) hc T le_rfl
      simpa [avoid,sieveMass,J] using h
    by_cases ht : T = 0
    · rw [ht,Nat.cast_zero]; positivity
    have hs : √(T:ℝ) ≤ J m * √C := by
      apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)))
      rwa [←sq,Real.sq_sqrt (by positivity)]
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)] at h
    exact h

  have moment_local {p : ℕ} (hp : p.Prime) :
      1 ≤ momentFactor p ∧ (momentFactor p - 1) / p ≤ momentBound p := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    let u := 1 / Real.sqrt p
    let b := 1 - u
    have hr : (4 : ℝ) / 3 ≤ Real.sqrt p :=
      (Real.le_sqrt (by norm_num) hp0.le).mpr (by linarith)
    have hu : u ≤ 3/4 := (div_le_iff₀ (by positivity : 0 < Real.sqrt p)).mpr (by linarith)
    have hu0 : 0 ≤ u := by unfold u; positivity
    have hb : 1/4 ≤ b := by unfold b; linarith
    have hb0 : 0 < b := by linarith
    have hb1 : 1 ≤ b⁻¹ := (one_le_inv₀ hb0).mpr (by unfold b; linarith)
    have hb4 : b⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hb0).mpr (by linarith)
    refine ⟨one_le_pow₀ hb1, ?_⟩
    have hk : 1 - b^24 ≤ 24*u := by
      have h := one_add_mul_le_pow (by linarith : -2 ≤ -u) 24
      norm_num at h
      unfold b
      linarith
    have hmul : momentFactor p - 1 ≤ (24*u)*4^24 := by
      calc
        _ = (1 - b^24) * (b⁻¹)^24 := by
          change (b⁻¹)^24 - 1 = _
          rw [inv_pow, sub_mul, one_mul, mul_inv_cancel₀ (by positivity : b^24 ≠ 0)]
        _ ≤ _ := mul_le_mul hk (pow_le_pow_left₀ (by positivity) hb4 24)
          (by positivity) (by positivity)
    calc
      _ ≤ ((24*u)*4^24) / p := div_le_div_of_nonneg_right hmul hp0.le
      _ = momentBound p := by
        unfold momentBound u
        rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.rpow_add hp0, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

  /- Multiplication by a new prime preserves all the earlier factors. -/

  have moment_multiples (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
      {p : ℕ} (hp : p.Prime) (h : p ∉ P) (X : ℕ) :
      (∑ v ∈ Icc 1 X with p ∣ v, momentWeight P v) =
        ∑ u ∈ Icc 1 (X/p), momentWeight P u := by
    symm
    apply sum_bij (fun u _ => p*u)
    · intro u hu
      obtain ⟨h1,h2⟩ := mem_Icc.mp hu
      rw [Nat.le_div_iff_mul_le hp.pos, Nat.mul_comm] at h2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos h1, h2⟩, dvd_mul_right p u⟩
    · exact fun _ _ _ _ he => Nat.mul_left_cancel hp.pos he
    · intro v hv
      obtain ⟨hv, u, rfl⟩ := mem_filter.mp hv
      obtain ⟨h1, h2⟩ := mem_Icc.mp hv
      have hu : 1 ≤ u := Nat.pos_of_ne_zero (fun he => by simp [he] at h1)
      rw [Nat.mul_comm] at h2
      exact ⟨u, mem_Icc.mpr ⟨hu, (Nat.le_div_iff_mul_le hp.pos).mpr h2⟩, rfl⟩
    · intro u _
      unfold momentWeight
      apply prod_congr rfl
      intro q hq
      have hne : q ≠ p := fun e => h (e ▸ hq)
      simp only [(hP _ hq).dvd_mul, Nat.prime_dvd_prime_iff_eq (hP _ hq) hp, hne, false_or]

  have moment_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (X : ℕ) :
      (∑ v ∈ Icc 1 X, momentWeight P v) ≤
        (∏ p ∈ P, (1 + (momentFactor p - 1) / p)) * (X : ℝ) := by
    induction P using Finset.induction_on generalizing X with
    | empty => simp [momentWeight, Nat.card_Icc]
    | @insert p P h ih =>
      have hp := hP p (mem_insert_self p P)
      have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
      have hf := sub_nonneg.mpr (moment_local hp).1
      let U := ∏ q ∈ P, (1 + (momentFactor q - 1) / q)
      have hU : 0 ≤ U :=
        prod_nonneg fun q hq => add_nonneg zero_le_one
          (div_nonneg (sub_nonneg.mpr (moment_local (hP' q hq)).1) (by positivity))
      have hd : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / p := by
        apply (le_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
        exact_mod_cast Nat.div_mul_le_self X p
      rw [prod_insert h]
      calc
        _ = ∑ v ∈ Icc 1 X, (momentWeight P v +
            if p ∣ v then (momentFactor p - 1) * momentWeight P v else 0) := by
          apply sum_congr rfl
          intro v _
          unfold momentWeight
          rw [prod_insert h]
          split <;> ring
        _ = (∑ v ∈ Icc 1 X, momentWeight P v) +
              (momentFactor p - 1) * ∑ v ∈ Icc 1 (X/p), momentWeight P v := by
          rw [sum_add_distrib, ← sum_filter, ← mul_sum, moment_multiples P hP' hp h]
        _ ≤ U * X + (momentFactor p - 1) * (U * ((X : ℝ) / p)) :=
          add_le_add (ih hP' X) (mul_le_mul_of_nonneg_left
            ((ih hP' (X/p)).trans (mul_le_mul_of_nonneg_left hd hU)) hf)
        _ = (1 + (momentFactor p - 1) / p) * U * X := by ring

  have moment : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ,
      (∑ v ∈ Icc 1 X, (∏ p ∈ v.primeFactors, (1 - 1 / Real.sqrt p)⁻¹) ^ (24:ℕ)) ≤ C * X := by
    have hs : Summable momentBound :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left (24*4^24)
    have h0 : ∀ p : ℕ, 0 ≤ momentBound p := by intro p; unfold momentBound; positivity
    refine ⟨Real.exp (∑' p, momentBound p), Real.one_le_exp_iff.mpr (tsum_nonneg h0), ?_⟩
    intro X
    let P := (Icc 1 X).filter Nat.Prime
    have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
    calc
      _ = ∑ v ∈ Icc 1 X, momentWeight P v := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨hv1,hvX⟩ := mem_Icc.mp hv
        have he : v.primeFactors = P.filter (fun p => p ∣ v) := by
          ext p
          simp only [Nat.mem_primeFactors, P, mem_filter, mem_Icc]
          exact ⟨fun ⟨hp,hd,_⟩ => ⟨⟨⟨hp.pos, (Nat.le_of_dvd hv1 hd).trans hvX⟩, hp⟩, hd⟩,
            fun ⟨⟨_,hp⟩,hd⟩ => ⟨hp,hd, by omega⟩⟩
        rw [← prod_pow, he, prod_filter]
      _ ≤ _ := moment_sum P hP X
      _ ≤ Real.exp (∑ p ∈ P, momentBound p) * X := by
        rw [Real.exp_sum]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply prod_le_prod
        · exact fun p hp => add_nonneg zero_le_one
            (div_nonneg (sub_nonneg.mpr (moment_local (hP p hp)).1) (by positivity))
        · intro p hp
          rw [add_comm]
          exact (add_le_add_left (moment_local (hP p hp)).2 _).trans (Real.add_one_le_exp _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (hs.sum_le_tsum P (fun p _ => h0 p))) (by positivity)

  /- Pair each large prime divisor with its small complementary divisor. -/

  have prime_card_sqrt {m : ℕ} (hm : 1 ≤ m) :
      (m.primeFactors.card : ℝ) ≤ 2 * Real.sqrt m := by
    let V := Icc 1 m.sqrt
    have hs : m.primeFactors ⊆ V ∪ V.image (m / ·) := by
      intro q hq
      obtain ⟨hp, ⟨k, he⟩, _⟩ := Nat.mem_primeFactors.mp hq
      rcases le_total q k with hk | hk
      · exact mem_union_left _ (mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr
          ((Nat.mul_le_mul_left q hk).trans he.ge)⟩)
      · have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
        refine mem_union_right _ (mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk0, Nat.le_sqrt.mpr
          ((Nat.mul_le_mul_right k hk).trans he.ge)⟩, ?_⟩)
        rw [he, Nat.mul_div_cancel _ hk0]
    have hn : m.primeFactors.card ≤ 2 * m.sqrt := by
      have h := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
      simpa [V, Nat.card_Icc, two_mul] using h
    have hr : (m.sqrt : ℝ) ≤ Real.sqrt m := by
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact_mod_cast Nat.le_sqrt.mp (le_refl m.sqrt)
    exact le_trans (by exact_mod_cast hn : (m.primeFactors.card : ℝ) ≤ 2 * (m.sqrt : ℝ))
      (mul_le_mul_of_nonneg_left hr (by norm_num))

  have residue_mass (D : Finset ℕ) (hd : ∀ p ∈ D, Nat.Prime p) :
      1 + (∑ p ∈ D, 1 / Real.sqrt p) ≤ sieveMass D := by
    induction D using Finset.induction_on with
    | empty => simp [sieveMass]
    | @insert p D hp ih =>
      have hb := sievePositive (hd p (mem_insert_self ..))
      have ha : 1 + 1 / Real.sqrt p ≤ (1 - 1 / Real.sqrt p)⁻¹ := by
        rw [← one_div, le_div_iff₀ hb]
        nlinarith [sq_nonneg (1 / Real.sqrt p)]
      have hs : 0 ≤ ∑ q ∈ D, 1 / Real.sqrt q := sum_nonneg (fun _ _ => by positivity)
      unfold sieveMass; rw [sum_insert hp, prod_insert hp]
      refine le_trans ?_ (mul_le_mul ha (ih (fun q hq => hd q (mem_insert_of_mem hq)))
        (by positivity) (inv_nonneg.mpr hb.le))
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / Real.sqrt p) hs]

  have residue_tail {m L : ℕ} (hL : 1 ≤ L)
      (D : Finset ℕ) (hd : ∀ q ∈ D, q ∈ m.primeFactors ∧ L < q) :
      (∑ q ∈ D, 1 / (q : ℝ)) ≤ J m / Real.sqrt L := by
    have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L from hL)
    rw [le_div_iff₀ (Real.sqrt_pos_of_pos hl), sum_mul]
    calc
      _ ≤ ∑ q ∈ D, 1 / Real.sqrt q := by
        apply sum_le_sum
        intro q hq
        have he : (L:ℝ) ≤ q := by exact_mod_cast (hd q hq).2.le
        have hq0 := hl.trans_le he
        calc
          _ ≤ (1 / (q:ℝ)) * Real.sqrt q :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (by positivity)
          _ = 1 / Real.sqrt q := by
            rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hq0.ne'
              (Real.sqrt_pos_of_pos hq0).ne', ← sq, Real.sq_sqrt hq0.le, one_mul]
      _ ≤ ∑ q ∈ m.primeFactors, 1 / Real.sqrt q :=
        sum_le_sum_of_subset_of_nonneg (fun q hq => (hd q hq).1) (fun _ _ _ => by positivity)
      _ ≤ _ := le_trans (le_add_of_nonneg_left zero_le_one)
        (residue_mass m.primeFactors (fun _ => Nat.prime_of_mem_primeFactors))

  /- In a single congruence class, division by the modulus is injective. -/

  have residue_single {X Q r q b : ℕ} (hQ : 1 ≤ Q) (hr : 1 ≤ r)
      (hq : q.Prime) (hqr : Q.Coprime r) (hc : (Q*r).Coprime q)
      (U : Finset ℕ) (hu : ∀ u ∈ U, u ≤ X ∧ u % Q = b ∧ r ∣ u ∧ q ∣ u) :
      (U.card : ℝ) ≤ (X : ℝ) / ((Q : ℝ)*r) * (1 / (q : ℝ)) + 1 := by
    let M := Q*r*q
    have hinj : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → u/M = v/M → u = v := by
      intro u hu' v hv' hl he
      obtain ⟨_, bu, ru, qu⟩ := hu u hu'
      obtain ⟨_, bv, rv, qv⟩ := hu v hv'
      have hQd : Q ∣ v - u := (Nat.modEq_iff_dvd' hl).mp (bu.trans bv.symm)
      have hd : M ∣ v - u := hc.mul_dvd_of_dvd_of_dvd
        (hqr.mul_dvd_of_dvd_of_dvd hQd (Nat.dvd_sub rv ru)) (Nat.dvd_sub qv qu)
      have he' : u % M = v % M := (Nat.modEq_iff_dvd' hl).mpr hd
      have h := Nat.div_add_mod u M
      rwa [he, he', Nat.div_add_mod, eq_comm] at h
    have hn : U.card ≤ X / M + 1 := by
      rw [← card_range (X / M + 1)]
      apply card_le_card_of_injOn (fun u => u/M)
      · exact fun u h => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hu u h).1))
      · intro u hu' v hv' he
        exact (le_total u v).elim (fun h => hinj u hu' v hv' h he)
          (fun h => (hinj v hv' u hu' h he.symm).symm)
    have hm : 0 < M := Nat.mul_pos (Nat.mul_pos hQ hr) hq.pos
    have hdiv : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / M := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
      exact_mod_cast Nat.div_mul_le_self X M
    calc
      _ ≤ ((X / M : ℕ) : ℝ) + 1 := by exact_mod_cast hn
      _ ≤ (X : ℝ) / M + 1 := by gcongr
      _ = _ := by simp [M, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

  have residue_exact {X Q r m b : ℕ} (hQ : 1 ≤ Q) (hr : 1 ≤ r) (hm : 1 ≤ m)
      (hqr : Q.Coprime r) (L : ℕ) (hL : 1 ≤ L) (T : Finset ℕ)
      (hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
        ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q) :
      (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + m.primeFactors.card := by
    let D := m.primeFactors.filter fun q => L < q ∧ (Q*r).Coprime q
    let U := fun q : ℕ => T.filter fun u => q ∣ u
    have hs' : T ⊆ D.biUnion U := by
      intro u hu
      obtain ⟨_,_,_,_,q,hq,hl,hqm,hqu,hc⟩ := hs u hu
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq.mem_primeFactors hqm
        (Nat.ne_of_gt hm), hl, hc⟩, mem_filter.mpr ⟨hu,hqu⟩⟩
    have hd : D ⊆ m.primeFactors := filter_subset .. 
    have htail := residue_tail (m:=m) hL D (fun q hq => ⟨hd hq, (mem_filter.mp hq).2.1⟩)
    have herr : (D.card : ℝ) ≤ m.primeFactors.card := Nat.cast_le.mpr (card_le_card hd)
    calc
      _ ≤ ∑ q ∈ D, ((U q).card : ℝ) := by
        exact_mod_cast (card_le_card hs').trans card_biUnion_le
      _ ≤ ∑ q ∈ D, ((X:ℝ) / ((Q:ℝ)*r) * (1 / (q:ℝ)) + 1) := by
        apply sum_le_sum
        intro q hq
        apply residue_single (b:=b) hQ hr (Nat.prime_of_mem_primeFactors (hd hq))
          hqr (mem_filter.mp hq).2.2
        intro u hu
        obtain ⟨ht, hqu⟩ := mem_filter.mp hu
        obtain ⟨_, hx, hb, hr', _⟩ := hs u ht
        exact ⟨hx, hb, hr', hqu⟩
      _ = (X:ℝ) / ((Q:ℝ)*r) * (∑ q ∈ D, 1 / (q:ℝ)) + D.card := by
        rw [sum_add_distrib, ← mul_sum]
        simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left htail (by positivity)) herr

  have residue_block {X Q r m b : ℕ} (hQ : 1 ≤ Q) (hr : 1 ≤ r) (hm : 1 ≤ m)
      (hqr : Q.Coprime r) (L : ℕ) (hL : 1 ≤ L) (T : Finset ℕ)
      (hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
        ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q) :
      (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + 2 * Real.sqrt m :=
    (residue_exact hQ hr hm hqr L hL T hs).trans (add_le_add le_rfl (prime_card_sqrt hm))

  exact ⟨@sievePositive, @J_one, @J_mul, @J_avoid, @moment, @residue_exact, @residue_block⟩

/- Two dense sets share a prime from a fixed range. A family of unusually frequent primes has small reciprocal sum. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem largeFactors :
    (∀ (K A L : ℕ) (_hK : 1 ≤ K) (_hA : 1 ≤ A), ∃ R N₀ : ℕ, ∀ N ≥ N₀, ∀ S T : Finset ℕ,
          S ⊆ Icc 1 (K*N) → T ⊆ Icc 1 (K*N) → N ≤ A*S.card → N ≤ A*T.card →
          ∃ r : ℕ, r.Prime ∧ L < r ∧ r ≤ R ∧ (∃ v ∈ S, r ∣ v) ∧
            N ≤ 4*A*r*(T.filter fun u => r ∣ u).card) ∧
    (∀ {t N : ℕ} (_ht : 2 ≤ t) (_hn : 1 ≤ N) (D U : Finset ℕ)
        (_hd : ∀ r ∈ D, Nat.Prime r) (_hu : U.card ≤ N)
        (_h : ∀ r ∈ D, t^12*N ≤ 2*r*(U.filter fun v => 1 ≤ v ∧ v ≤ t^18*N ∧ r ∣ v).card), (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4) := by
  let prime_mass (D : Finset ℕ) : ℝ := ∑ p ∈ D, 1 / (p:ℝ)
  let prime_hits (D : Finset ℕ) (v : ℕ) : ℝ := ∑ p ∈ D, if p ∣ v then 1 else 0

  have prime_mass_nonneg (D : Finset ℕ) : 0 ≤ prime_mass D :=
    sum_nonneg (fun _ _ => by positivity)

  have prime_split_mass (D : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
      prime_mass (D.filter P) + prime_mass (D.filter fun p => ¬ P p) = prime_mass D :=
    sum_filter_add_sum_filter_not ..

  have prime_block (L : ℕ) (H : ℝ) :
      ∃ D : Finset ℕ, (∀ p ∈ D, Nat.Prime p ∧ L < p) ∧ H < prime_mass D := by
    by_contra! h
    apply not_summable_one_div_on_primes
    refine summable_of_sum_le (c:=H + prime_mass (Icc 0 L)) ?_ ?_
    · intro i
      simp only [Pi.zero_apply,Set.indicator_apply,Set.mem_ofPred_eq]
      split <;> positivity
    · intro U
      let D := U.filter Nat.Prime
      have he : (∑ i ∈ U, Set.indicator {p : ℕ | p.Prime} (fun n => 1 / (n:ℝ)) i) = prime_mass D := by
        simp [D,prime_mass,sum_filter,Set.indicator_apply]
      rw [he,← prime_split_mass D (fun p => L < p)]
      refine add_le_add (h _ ?_) ?_
      · intro p hp
        exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
      · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        exact fun p hp => mem_Icc.mpr ⟨Nat.zero_le p,le_of_not_gt (mem_filter.mp hp).2⟩

  have prime_incidence (D U : Finset ℕ) :
      (∑ v ∈ U, prime_hits D v) = ∑ p ∈ D, ((U.filter fun v => p ∣ v).card:ℝ) := by
    unfold prime_hits
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter]
    simp

  have prime_count_dvd (M r : ℕ) : ((Icc 1 M).filter fun v => r ∣ v).card = M/r := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    congr 1

  have prime_first {D : Finset ℕ} (hD : ∀ p ∈ D, Nat.Prime p) (M : ℕ) :
      M * prime_mass D ≤ (∑ v ∈ Icc 1 M, prime_hits D v) + D.card := by
    rw [prime_incidence]; unfold prime_mass; rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ D, (((M/p:ℕ):ℝ) + 1) := by
        refine sum_le_sum fun p hp => ?_
        have h := (hD p hp).pos
        rw [mul_one_div,div_le_iff₀ (Nat.cast_pos.mpr h),mul_comm]
        exact_mod_cast (Nat.lt_mul_div_succ M h).le
      _ = _ := by simp [sum_add_distrib,prime_count_dvd]

  have prime_pair (M : ℕ) {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) :
      ((((Icc 1 M).filter fun v => p ∣ v).filter fun v => r ∣ v).card:ℝ) ≤
        (M:ℝ) / p * (1 / (r:ℝ)) + if r = p then (M:ℝ) / p else 0 := by
    by_cases he : r = p
    · rw [if_pos he]
      apply le_add_of_nonneg_of_le (by positivity)
      refine (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans ?_
      rw [prime_count_dvd]
      exact Nat.cast_div_le
    rw [if_neg he,add_zero]
    have hc := (Nat.coprime_primes hp hr).mpr (Ne.symm he)
    calc
      _ ≤ (((Icc 1 M).filter fun v => p*r ∣ v).card:ℝ) := by
        apply Nat.cast_le.mpr
        refine card_le_card fun v hv => ?_
        obtain ⟨hv,hrv⟩ := mem_filter.mp hv
        obtain ⟨hi,hpv⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hi,hc.mul_dvd_of_dvd_of_dvd hpv hrv⟩
      _ ≤ (M:ℝ) / ((p*r:ℕ):ℝ) := by rw [prime_count_dvd]; exact Nat.cast_div_le
      _ = _ := by rw [Nat.cast_mul, mul_one_div, div_div]

  have prime_second {D : Finset ℕ} (hD : ∀ p ∈ D, Nat.Prime p) (M : ℕ) :
      (∑ v ∈ Icc 1 M, (prime_hits D v)^2) ≤ M * prime_mass D * (prime_mass D + 1) := by
    calc
      _ = ∑ p ∈ D, ∑ v ∈ (Icc 1 M).filter (fun v => p ∣ v), prime_hits D v := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun v hv => ?_
        rw [sq]
        simp only [prime_hits,sum_mul,ite_mul,one_mul,zero_mul]
      _ ≤ ∑ p ∈ D, (M:ℝ) / p * (prime_mass D + 1) := by
        refine sum_le_sum fun p hp => ?_
        rw [prime_incidence]
        refine (sum_le_sum fun r hr => prime_pair M (hD p hp) (hD r hr)).trans ?_
        rw [sum_add_distrib,← mul_sum,mul_add,mul_one]
        simp [hp,prime_mass]
      _ = _ := by rw [← sum_mul]; unfold prime_mass; rw [mul_sum]; simp_rw [mul_one_div]

  have prime_variance {D : Finset ℕ} (hD : ∀ p ∈ D, Nat.Prime p) {M : ℕ} (hc : D.card ≤ M) :
      (∑ v ∈ Icc 1 M, (prime_hits D v - prime_mass D)^2) ≤ 3 * M * prime_mass D := by
    have hm := prime_mass_nonneg D
    have hcnt : (Icc 1 M).card = M := by simp
    simp_rw [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,hcnt]
    linarith only [prime_second hD M, mul_le_mul_of_nonneg_right (prime_first hD M) hm,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) hm]

  have prime_light {D : Finset ℕ} {N A K : ℕ} (hn : 0 < N) (hD : ∀ p ∈ D, Nat.Prime p)
      (hc : D.card ≤ K*N) {U : Finset ℕ} (hu : U ⊆ Icc 1 (K*N)) (hu' : N ≤ A*U.card)
      (hs : ∀ p ∈ D, 4*A*p*(U.filter fun v => p ∣ v).card ≤ N) :
      prime_mass D ≤ 6 * (A:ℝ) * K := by
    have hm := prime_mass_nonneg D
    have hi : 4 * (A:ℝ) * (∑ v ∈ U, prime_hits D v) ≤ N * prime_mass D := by
      rw [prime_incidence,mul_sum]; unfold prime_mass; rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [mul_one_div,le_div_iff₀ (Nat.cast_pos.mpr (hD p hp).pos),mul_right_comm]
      exact_mod_cast hs p hp
    have hU : (N:ℝ) ≤ (A:ℝ)*U.card := by exact_mod_cast hu'
    have hlow : N * prime_mass D ^ 2 ≤ 2 * (A:ℝ) * ∑ v ∈ U, (prime_hits D v - prime_mass D)^2 := by
      simp_rw [sub_sq]
      rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
      have hsq : 0 ≤ ∑ v ∈ U, prime_hits D v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [mul_le_mul_of_nonneg_right hU (sq_nonneg (prime_mass D)),
        mul_le_mul_of_nonneg_right hi hm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) A) hsq]
    have hh : (∑ v ∈ U, (prime_hits D v - prime_mass D)^2) ≤ 3 * ((K*N:ℕ):ℝ) * prime_mass D :=
      (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans (prime_variance hD hc)
    rw [Nat.cast_mul] at hh
    rcases hm.eq_or_lt with he|hpos
    · rw [←he]; positivity
    apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ) * prime_mass D by positivity)
    linarith only [hlow,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) A)]

  have bridge (K A L : ℕ) (hK : 1 ≤ K) (hA : 1 ≤ A) :
      ∃ R N₀ : ℕ, ∀ N ≥ N₀, ∀ S T : Finset ℕ,
        S ⊆ Icc 1 (K*N) → T ⊆ Icc 1 (K*N) → N ≤ A*S.card → N ≤ A*T.card →
        ∃ r : ℕ, r.Prime ∧ L < r ∧ r ≤ R ∧ (∃ v ∈ S, r ∣ v) ∧
          N ≤ 4*A*r*(T.filter fun u => r ∣ u).card := by
    obtain ⟨D,hD,hm⟩ := prime_block L (12 * (A:ℝ) * K)
    refine ⟨D.sup id,D.card+A,?_⟩
    intro N hn S T hs ht hs' ht'
    have hN : 0 < N := hA.trans ((Nat.le_add_left A D.card).trans hn)
    have hc : D.card ≤ K*N := (show D.card ≤ N by omega).trans (Nat.le_mul_of_pos_left _ hK)
    let P (p : ℕ) := ∃ v ∈ S, p ∣ v
    by_contra h
    have h1 : prime_mass (D.filter P) ≤ 6 * (A:ℝ) * K := by
      apply prime_light hN (fun p hp => (hD p (mem_filter.mp hp).1).1)
        ((card_le_card (filter_subset ..)).trans hc) ht ht'
      intro p hp
      obtain ⟨hp,hh⟩ := mem_filter.mp hp
      exact le_of_not_ge fun hge => h ⟨p,(hD p hp).1,(hD p hp).2,le_sup (f:=id) hp,hh,hge⟩
    have h2 : prime_mass (D.filter fun p => ¬ P p) ≤ 6 * (A:ℝ) * K := by
      apply prime_light hN (fun p hp => (hD p (mem_filter.mp hp).1).1)
        ((card_le_card (filter_subset ..)).trans hc) hs hs'
      intro p hp
      have he : (S.filter fun v => p ∣ v) = ∅ := by
        exact eq_empty_of_forall_notMem fun v hv =>
          (mem_filter.mp hp).2 ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
      simp [he]
    linarith only [hm,prime_split_mass D P,h1,h2]

  -- Keep the diagonal incidences on V, extending only distinct pairs to [1,X].

  have restricted_second {X : ℕ} {D V : Finset ℕ}
      (hd : ∀ r ∈ D, Nat.Prime r) (hv : V ⊆ Icc 1 X) :
      (∑ v ∈ V, (prime_hits D v)^2) ≤ X * prime_mass D ^ 2 + ∑ v ∈ V, prime_hits D v := by
    have bound {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) :
        (((V.filter fun v => p ∣ v).filter fun v => r ∣ v).card:ℝ) ≤
          (X:ℝ)/p * (1/(r:ℝ)) + if r = p then ((V.filter fun v => p ∣ v).card:ℝ) else 0 := by
      by_cases he : r = p
      · rw [if_pos he]
        exact le_add_of_nonneg_of_le (by positivity)
          (Nat.cast_le.mpr (card_le_card (filter_subset ..)))
      have h := prime_pair X hp hr
      rw [if_neg he] at h ⊢
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
      intro v hh
      obtain ⟨hh,hrv⟩ := mem_filter.mp hh
      obtain ⟨hh,hpv⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv hh,hpv⟩,hrv⟩
    calc
      _ = ∑ p ∈ D, ∑ v ∈ V.filter (fun v => p ∣ v), prime_hits D v := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [sq]
        simp only [prime_hits,sum_mul,ite_mul,one_mul,zero_mul]
      _ ≤ ∑ p ∈ D, ((X:ℝ)/p * prime_mass D + ((V.filter fun v => p ∣ v).card:ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        rw [prime_incidence]
        refine (sum_le_sum fun r hr => bound (hd p hp) (hd r hr)).trans ?_
        rw [sum_add_distrib,← mul_sum]
        simp [hp,prime_mass]
      _ = _ := by
        have he : (∑ p ∈ D, (X:ℝ)/p) = X * prime_mass D := by
          unfold prime_mass; rw [mul_sum]
          simp_rw [mul_one_div]
        rw [sum_add_distrib,← sum_mul,prime_incidence,sq,← mul_assoc,he]

  have light_mass {t N : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ N) (D U : Finset ℕ)
      (hd : ∀ r ∈ D, Nat.Prime r) (hu : U.card ≤ N)
      (h : ∀ r ∈ D, t^12*N ≤ 2*r*(U.filter fun v => 1 ≤ v ∧ v ≤ t^18*N ∧ r ∣ v).card) :
      (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4 := by
    let X := t^18*N
    let V := U.filter fun v => 1 ≤ v ∧ v ≤ X
    let S := ∑ v ∈ V, prime_hits D v
    have hv : V ⊆ Icc 1 X := fun _ hx => mem_Icc.mpr (mem_filter.mp hx).2
    have hc : V.card ≤ N := (card_le_card (filter_subset ..)).trans hu
    have hlow : (t:ℝ)^12 * N * prime_mass D ≤ 2*S := by
      dsimp only [S]
      rw [prime_incidence]; unfold prime_mass; rw [mul_sum,mul_sum]
      refine sum_le_sum fun p hp => ?_
      have he : (V.filter fun v => p ∣ v) =
          (U.filter fun v => 1 ≤ v ∧ v ≤ t^18*N ∧ p ∣ v) := by
        ext v
        simp [V,X,and_assoc]
      rw [he,mul_one_div,div_le_iff₀ (Nat.cast_pos.mpr (hd p hp).pos),mul_right_comm]
      exact_mod_cast h p hp
    have hup : S^2 ≤ (N:ℝ) * (X * prime_mass D ^ 2 + S) := by
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (Nat.cast_le.mpr hc)
        (restricted_second hd hv) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    have h6 : (8:ℝ) ≤ (t:ℝ)^6 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ (t:ℝ) by exact_mod_cast ht) 6
      linarith
    have hw := prime_mass_nonneg D
    have hcomp : 8 * (N:ℝ) * X * prime_mass D ^ 2 ≤ (2*S)^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlow 2)
      simp only [X,Nat.cast_mul,Nat.cast_pow]
      linarith only [mul_le_mul_of_nonneg_right h6
        (show 0 ≤ (t:ℝ)^18 * (N:ℝ)^2 * prime_mass D ^ 2 by positivity)]
    have hS : S ≤ 2*(N:ℝ) := by
      by_contra! hh
      have hs : 0 < S := lt_of_le_of_lt (by positivity) hh
      linarith only [hup,hcomp,mul_lt_mul_of_pos_right hh hs]
    change (t:ℝ)^12 * prime_mass D ≤ 4
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (show 0 < N from hn) : 0 < (N:ℝ))
    linarith only [hlow,hS]

  exact ⟨@bridge, @light_mass⟩

/- If the reciprocal mass is small, so are the sets of multiples of one or two primes from the family. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem fewComposites :
    (∀ {t r : ℕ} (D : Finset ℕ) (_hd : ∀ q ∈ D, Nat.Prime q)
        (_hm : (t:ℝ)^12 * (∑ q ∈ D, 1 / (q:ℝ)) ≤ 4) (_hr : r ∈ D), t^12 ≤ 4*r) ∧
    (∀ {t N : ℕ} (_ht : 2 ≤ t) (_hn : 1 ≤ N) (D S : Finset ℕ)
        (_hd : ∀ r ∈ D, Nat.Prime r) (_hm : (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4)
        (_hs : ∀ v ∈ S, (v ∈ D ∧ v ≤ t^10*N) ∨
          (v ∈ Icc 1 (t^20*N) ∧ ∃ r ∈ D, ∃ q ∈ D, r*q ∣ v)), t^2 * S.card ≤ 20*N) := by
  let smallMultiples (X d : ℕ) : Finset ℕ :=
    (Icc 1 (X/d)).image (d * ·)

  have min_allowed {t r : ℕ} (D : Finset ℕ) (hd : ∀ q ∈ D, Nat.Prime q)
      (hm : (t:ℝ)^12 * (∑ q ∈ D, 1 / (q:ℝ)) ≤ 4) (hr : r ∈ D) : t^12 ≤ 4*r := by
    have hs : 1 / (r:ℝ) ≤ ∑ q ∈ D, 1 / (q:ℝ) :=
      single_le_sum (f := fun q : ℕ => 1 / (q:ℝ)) (fun _ _ => by positivity) hr
    have he := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (t:ℝ)^12)).trans hm
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr (hd r hr).pos)] at he
    exact_mod_cast he

  have smallMultiples_mem {v X d : ℕ} (hv : v ∈ Icc 1 X) (hd : 0 < d) (h : d ∣ v) :
      v ∈ smallMultiples X d := by
    obtain ⟨k,rfl⟩ := h
    obtain ⟨h1,h2⟩ := mem_Icc.mp hv
    rw [mul_comm] at h2
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1,
      (Nat.le_div_iff_mul_le hd).mpr h2⟩,rfl⟩

  have smallMultiples_card (X d : ℕ) :
      ((smallMultiples X d).card : ℝ) ≤ (X:ℝ) * (1 / (d:ℝ)) := by
    have h : (smallMultiples X d).card ≤ X/d :=
      card_image_le.trans (by simp [Nat.card_Icc])
    rw [← mul_div_assoc, mul_one]
    exact (Nat.cast_le.mpr h).trans Nat.cast_div_le

  have small_union (D : Finset ℕ) (f : ℕ → Finset ℕ) (a : ℝ)
      (hf : ∀ r ∈ D, ((f r).card:ℝ) ≤ a * (1 / (r:ℝ))) :
      ((D.biUnion f).card : ℝ) ≤ a * (∑ r ∈ D, 1 / (r:ℝ)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ r ∈ D, ((f r).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := sum_le_sum hf

  /- Use one union bound for single factors and two for ordered pairs,
  retaining the diagonal so a repeated factor is counted as well. -/

  have few_small_factors {t N : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ N) (D S : Finset ℕ)
      (hd : ∀ r ∈ D, Nat.Prime r) (hm : (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4)
      (hs : ∀ v ∈ S, (v ∈ D ∧ v ≤ t^10*N) ∨
        (v ∈ Icc 1 (t^20*N) ∧ ∃ r ∈ D, ∃ q ∈ D, r*q ∣ v)) :
      t^2 * S.card ≤ 20*N := by
    let X := t^10*N
    let Y := t^20*N
    let a := ∑ r ∈ D, 1 / (r:ℝ)
    let U := D.biUnion (smallMultiples X)
    let V := D.biUnion fun r => D.biUnion fun q => smallMultiples Y (r*q)
    have hc : S ⊆ U ∪ V := by
      intro v hv
      rcases hs v hv with ⟨h,hv⟩ | ⟨h,r,hr,q,hq,hv⟩
      · have hp := (hd v h).pos
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨v,h,smallMultiples_mem (mem_Icc.mpr ⟨hp,hv⟩) hp (dvd_refl v)⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr
          ⟨q,hq,smallMultiples_mem h (Nat.mul_pos (hd r hr).pos (hd q hq).pos) hv⟩⟩)
    have hu : (U.card:ℝ) ≤ (X:ℝ)*a := small_union D _ _ (fun r _ => smallMultiples_card X r)
    have hv : (V.card:ℝ) ≤ (Y:ℝ)*a*a := by
      apply small_union
      intro r _
      rw [mul_right_comm (Y:ℝ) a]
      apply small_union
      intro q _
      refine (smallMultiples_card Y (r*q)).trans ?_
      simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    have hs' : (S.card:ℝ) ≤ (t:ℝ)^10*N*a + (t:ℝ)^20*N*a*a := by
      have h : (S.card:ℝ) ≤ (U.card:ℝ) + (V.card:ℝ) := by
        exact_mod_cast (card_le_card hc).trans (card_union_le ..)
      simpa only [X, Y, Nat.cast_mul, Nat.cast_pow] using h.trans (add_le_add hu hv)
    have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hn)
    have ha : 0 ≤ a := sum_nonneg (fun _ _ => by positivity)
    have h1 : (t:ℝ)^2 * ((t:ℝ)^10*N*a) ≤ 4 * N := by
      rw [show (t:ℝ)^2 * ((t:ℝ)^10*N*a) = ((t:ℝ)^12*a)*N by ring]
      exact mul_le_mul_of_nonneg_right hm hn0.le
    have h2 : (t:ℝ)^2 * ((t:ℝ)^20*N*a*a) ≤ 16 * N := by
      calc
        _ ≤ (t:ℝ)^4 * ((t:ℝ)^20*N*a*a) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 (by decide)) (by positivity)
        _ = ((t:ℝ)^12*a)^2 * N := by ring
        _ ≤ (4:ℝ)^2 * N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) hn0.le
        _ = _ := by norm_num
    have h : (t:ℝ)^2 * S.card ≤ 20 * N := by
      refine (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ (t:ℝ)^2)).trans ?_
      rw [mul_add]
      exact (add_le_add h1 h2).trans (by linarith)
    exact_mod_cast h

  exact ⟨@min_allowed, @few_small_factors⟩

/- Greedy selection, the local obstruction for a missing term, and the two ways that a prime first enters. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem greedyWindows :
    let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
    let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
    let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
    let val (n:ℕ) := a (n+1)
    let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
    let used (N : ℕ) := (range N).image val
    let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
    let mask (n : ℕ) := val n * val (n+1) * val (n+2)
    let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
    let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
    let Entry : Prop :=
      ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
        (3 ≤ i → conflict (i-3) = 1)
    (∀ (x y : ℕ), edge x y=edge y x) ∧
    (∀ (x y : ℕ), edge x y≤1) ∧
    (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
    (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
    (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
    (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
    (∀ (n:ℕ), 0< val n) ∧
    (Function.Injective val) ∧
    (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
    (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
        (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
    (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
    (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
    (∀ (N : ℕ), (used N).card = N) ∧
    (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
    (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
        (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
    (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
    (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
    (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
    (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
    (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
    (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
    (∀ (n : ℕ), 0 < mask n) ∧
    (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
        p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
    (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
    (∀ (n : ℕ), conflict n ≤ 1) ∧
    (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
    (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
    (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
    (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
    (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
        (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
    (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
    (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
        (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
          ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := by
  intro edge tri quad val Missing used Supports mask conflict Fits Entry

  let eligible (l:List ℕ) (x:ℕ) := 0< x ∧ x∉l ∧ (3≤ l.length → badPairs (x::l.take 3)=1)

  have sym_edge (x y : ℕ) : edge x y=edge y x := by simp only [edge,Nat.gcd_comm]

  have edge_bound (x y : ℕ) : edge x y≤1 := by
    dsimp [edge]
    split <;> omega

  have cop_edge {x y : ℕ} (h : x.Coprime y) : edge x y=0 := by
    simp [edge,Nat.Coprime.gcd_eq_one h]

  have edge_cop {x y : ℕ} (hx : 0< x) (h : edge x y=0) : x.Coprime y := by
    have hg := Nat.gcd_pos_of_pos_left y hx
    change x.gcd y=1
    by_contra ne
    have hh : 1< x.gcd y := by omega
    simp [edge,hh] at h

  have prime_edge (p y:ℕ) (hp:p.Prime) :
      edge p y=if p∣y then 1 else 0 := by
    by_cases h : p∣y
    · rw [if_pos h]
      simp [edge,Nat.gcd_eq_left h,hp.one_lt]
    · rw [if_neg h]
      exact cop_edge (hp.coprime_iff_not_dvd.mpr h)

  have rm_edge {q x y : ℕ} (hq : q.Coprime y) (hy : 0< y) :
      edge (q*x) y=edge x y := by
    by_cases h:x.Coprime y
    · rw [cop_edge h,cop_edge (Nat.coprime_mul_iff_left.mpr ⟨hq,h⟩)]
    · have ne : (q*x).gcd y≠1 := fun hh => h (Nat.coprime_mul_iff_left.mp hh).2
      have ne' : x.gcd y≠1 := h
      have h₁ := Nat.gcd_pos_of_pos_right (q*x) hy
      have h₂ := Nat.gcd_pos_of_pos_right x hy
      simp only [edge,if_pos (show 1<(q*x).gcd y by omega),if_pos (show 1< x.gcd y by omega)]

  have quad_window (a b c d : ℕ) : badPairs [d,c,b,a]=quad a b c d := by
    classical
    unfold badPairs
    let pred := fun p:Fin 4×Fin 4 => p.1< p.2 ∧ 1<([d,c,b,a].getD p.1 0).gcd ([d,c,b,a].getD p.2 0)
    have s : (Finset.univ.filter pred).card=∑p,if pred p then 1 else 0 := Finset.natCast_card_filter (R:=ℕ) pred univ
    rw [show ((Finset.univ : Finset (Fin 4×Fin 4)).filter pred).card = _ from s]
    rw [Fintype.sum_prod_type]
    let ds := [d,c,b,a]
    have one (i j:Fin 4) : (if pred (i,j) then (1:ℕ) else 0)=
        if i< j then edge (ds.getD i 0) (ds.getD j 0) else 0 := by
      by_cases h:i< j <;> simp [pred,ds,edge,h]
    simp_rw [one]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0+(edge d c+(edge d b+edge d a)))+
      ((0+(0+(edge c b+edge c a)))+((0+(0+(0+edge b a)))+0))=_
    rw [sym_edge d c,sym_edge d b,sym_edge d a,sym_edge c b,sym_edge c a,sym_edge b a]
    unfold quad tri
    omega

  have uniform_candidate {a b c T : ℕ}
      (ha:0< a) (hb:0< b) (hc:0< c) (ab:a≠b)
      (bound:tri a b c≤1) (safe:T.Coprime a ∧ T.Coprime b ∧ T.Coprime c) (_tpos:0< T) :
      ∃x:ℕ,T∣x ∧ T≤ x ∧ quad a b c x=1 ∧
        (x=T ∨ ∃r:ℕ,r.Prime ∧ (r∣a ∨ r∣b) ∧ x=T*r) := by
    classical
    have repl (u z:ℕ) (hzp:0< z) (hz:T.Coprime z) : edge z (T*u)=edge u z := by
      rw [sym_edge,rm_edge hz hzp]
    by_cases full:tri a b c=1
    · refine ⟨T,dvd_refl _,le_rfl,?_,Or.inl rfl⟩
      change tri a b c + edge a T + edge b T + edge c T = 1
      rw [full,sym_edge a T,sym_edge b T,sym_edge c T,cop_edge safe.1,cop_edge safe.2.1,cop_edge safe.2.2]
    · have nil:tri a b c=0 := by omega
      have ea : edge a b=0 ∧ edge a c=0 ∧ edge b c=0 := by unfold tri at nil;omega
      have mk (r:ℕ) (pr:r.Prime) (which:r∣a ∨ r∣b) (e:edge r a+edge r b+edge r c=1) :
          ∃x:ℕ,T∣x ∧ T≤ x ∧ quad a b c x=1 ∧ (x=T ∨ ∃r:ℕ,r.Prime ∧ (r∣a ∨ r∣b) ∧ x=T*r) := by
        refine ⟨T*r,dvd_mul_right ..,by nlinarith [pr.pos],?_,Or.inr ⟨r,pr,which,rfl⟩⟩
        change tri a b c + edge a (T*r) + edge b (T*r) + edge c (T*r) = 1
        rw [nil,repl _ _ ha safe.1,repl _ _ hb safe.2.1,repl _ _ hc safe.2.2]
        simpa using e
      by_cases one:a=1
      · have bne:b≠1 := by omega
        obtain ⟨r,hr,rb⟩ := Nat.exists_prime_and_dvd bne
        have ra : ¬r∣a := by rw [one];exact hr.not_dvd_one
        have rc : ¬r∣c := hr.coprime_iff_not_dvd.mp ((edge_cop hb ea.2.2).coprime_dvd_left rb)
        apply mk r hr (Or.inr rb)
        simp [prime_edge _ _ hr,ra,rb,rc]
      · obtain ⟨r,hr,ra⟩ := Nat.exists_prime_and_dvd one
        have rb : ¬r∣b := hr.coprime_iff_not_dvd.mp ((edge_cop ha ea.1).coprime_dvd_left ra)
        have rc : ¬r∣c := hr.coprime_iff_not_dvd.mp ((edge_cop ha ea.2.1).coprime_dvd_left ra)
        apply mk r hr (Or.inl ra)
        simp [prime_edge _ _ hr,ra,rb,rc]

  have hist_step (n:ℕ) : terms (n+1)=val n::terms n := rfl

  have hist_len (n:ℕ) : (terms n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hist_step,List.length_cons,ih]

  have hist_mem (n x:ℕ) : x∈terms n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [terms]
    | succ n ih =>
      rw [hist_step,List.mem_cons,ih]
      constructor
      · rintro (eq|⟨i,hi,e⟩)
        · exact ⟨n,by omega,eq.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases h:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have selected {n:ℕ} (h:∃x,eligible (terms n) x) : eligible (terms n) (val n) :=
    Nat.sInf_mem h

  have selected_le {n x:ℕ} (h:eligible (terms n) x) : val n≤ x := Nat.sInf_le h

  have elig_three (k x:ℕ) : eligible (terms (k+3)) x ↔
      0< x ∧ x∉terms (k+3) ∧ quad (val k) (val (k+1)) (val (k+2)) x=1 := by
    unfold eligible
    rw [hist_len]
    simp only [show 3≤ k+3 by omega, true_implies]
    rw [show terms (k+3)=val (k+2)::val (k+1)::val k::terms k from rfl]
    simp only [List.take_succ_cons,List.take_zero,quad_window]

  have initial : val 0=1 ∧ val 1=2 ∧ val 2=3 := by
    classical
    have e₁:eligible (terms 0) 1 := by simp [eligible,terms]
    have z:val 0=1 := by have := (selected (n:=0) ⟨1,e₁⟩).1;have := selected_le e₁;omega
    have e₂:eligible (terms 1) 2 := by rw [show terms 1=[val 0] from rfl,z];simp [eligible]
    have o:val 1=2 := by
      have h := selected (n:=1) ⟨2,e₂⟩
      have m:=selected_le e₂
      have ne : val 1≠1 := fun eq => h.2.1 (by rw [hist_step,z,eq];simp)
      have := h.1
      omega
    have e₃:eligible (terms 2) 3 := by
      rw [show terms 2=val 1::val 0::[] from rfl,o,z]
      simp [eligible]
    have t:val 2=3 := by
      have h := selected (n:=2) ⟨3,e₃⟩
      have m:=selected_le e₃
      have ne : val 2≠1 ∧ val 2≠2 := by
        have := h.2.1
        simpa [show terms 2=val 1::val 0::[] from rfl,o,z,and_comm] using this
      have := h.1
      omega
    exact ⟨z,o,t⟩

  have ensure (n:ℕ) : eligible (terms n) (val n) := by
    classical
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · rw [initial.1];simp [eligible,terms]
      rcases n with _|n
      · rw [initial.2.1,show terms 1=[val 0] from rfl,initial.1];simp [eligible]
      rcases n with _|k
      · rw [initial.2.2,show terms 2=val 1::val 0::[] from rfl,initial.1,initial.2.1];simp [eligible]
      have pa:0< val k := (ih k (by omega)).1
      have pb:0< val (k+1) := (ih (k+1) (by omega)).1
      have pc:0< val (k+2) := (ih (k+2) (by omega)).1
      have ne : val k≠val (k+1) := by
        intro e
        exact (ih (k+1) (by omega)).2.1 ((hist_mem ..).mpr ⟨k,by omega,e⟩)
      have small : tri (val k) (val (k+1)) (val (k+2))≤1 := by
        cases k with
        | zero => rw [initial.1,initial.2.1,initial.2.2];decide
        | succ j =>
          have last := ((elig_three j (val (j+3))).mp (ih (j+3) (by omega))).2.2
          change tri (val (j+1)) (val (j+2)) (val (j+3))≤1
          simp only [quad,tri] at last ⊢
          omega
      obtain ⟨T,bT,pT⟩ := Nat.exists_infinite_primes ((terms (k+3)).sum+1)
      have cop (y:ℕ) (hy:y∈terms (k+3)) (yp:0< y) : T.Coprime y := pT.coprime_iff_not_dvd.mpr (fun d => by
        have u:=Nat.le_of_dvd yp d
        have v:=List.le_sum_of_mem hy
        omega)
      obtain ⟨x,_,xl,xq,_⟩ := uniform_candidate pa pb pc ne small
        ⟨cop _ ((hist_mem ..).mpr ⟨k,by omega,rfl⟩) pa,
         cop _ ((hist_mem ..).mpr ⟨k+1,by omega,rfl⟩) pb,
         cop _ ((hist_mem ..).mpr ⟨k+2,by omega,rfl⟩) pc⟩ pT.pos
      apply selected
      refine ⟨x,(elig_three k x).mpr ⟨by have := pT.pos;omega,?_,xq⟩⟩
      intro hx
      have := List.le_sum_of_mem hx
      omega

  have pos (n:ℕ) : 0< val n := (ensure n).1

  have val_inj : Function.Injective val := by
    intro i j he
    by_contra ne
    rcases lt_or_gt_of_ne ne with hl|hl
    · exact (ensure j).2.1 ((hist_mem ..).mpr ⟨i,hl,he⟩)
    · exact (ensure i).2.1 ((hist_mem ..).mpr ⟨j,hl,he.symm⟩)

  have window (n:ℕ) : quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1 :=
    ((elig_three ..).mp (ensure _)).2.2

  have selection {n x:ℕ} (xp:0< x) (nu:∀i< n+3,val i≠x)
      (rule:quad (val n) (val (n+1)) (val (n+2)) x=1) : val (n+3)≤ x :=
    selected_le ((elig_three ..).mpr ⟨xp,fun h => by obtain ⟨i,hi,e⟩ := (hist_mem ..).mp h;exact nu i hi e,rule⟩)

  have eventually_large (B:ℕ) : ∃N,∀n≥ N,B< val n := by
    classical
    let prior := fun r => if h:∃i,val i=r then Nat.find h else 0
    refine ⟨(range (B+1)).sup prior+1,?_⟩
    intro n hn
    by_contra! small
    have seen : ∃i,val i=val n := ⟨n,rfl⟩
    have e : val (prior (val n))=val n := by
      dsimp only [prior]
      rw [dif_pos seen]
      exact Nat.find_spec seen
    have same := val_inj e
    have hb : prior (val n)≤(range (B+1)).sup prior := le_sup (mem_range.mpr (by omega))
    omega

  have used_iff {x N : ℕ} : x ∈ used N ↔ ∃ i < N, val i = x := by
    simp [used]

  have used_card (N : ℕ) : (used N).card = N := by
    unfold used; rw [card_image_of_injective _ val_inj,card_range]

  have used_pos {x N : ℕ} (h : x ∈ used N) : 0 < x := by
    obtain ⟨j,_,rfl⟩ := used_iff.mp h
    exact pos _

  have force {n x N : ℕ} (hn : n+3 < N) (hx : 0 < x) (hl : x < val (n+3))
      (h : quad (val n) (val (n+1)) (val (n+2)) x = 1) : x ∈ used N := by
    by_contra hh
    exact not_le.mpr hl (selection hx (fun i hi he => hh (used_iff.mpr ⟨i,by omega,he⟩)) h)

  have edge_mono {a b : ℕ} (h : a ∣ b) (v : ℕ) (hv : 0 < v) :
      edge v a ≤ edge v b := by
    by_cases hz : edge v b = 0
    · have hc := (edge_cop hv hz).coprime_dvd_right h
      rw [cop_edge hc]
      omega
    have := edge_bound v a
    omega

  have common_edge {p v m : ℕ} (hp : 1 < p) (h : p ∣ v) (g : p ∣ m) (hv : 0 < v) :
      edge v m = 1 := by
    by_contra he
    have := edge_bound v m
    exact Nat.not_coprime_of_dvd_of_dvd hp h g (edge_cop hv (by omega))

  have no_missing_window {m : ℕ} (hm : Missing m) (n : ℕ) (h : m < val (n+3)) :
      quad (val n) (val (n+1)) (val (n+2)) m ≠ 1 := by
    intro he
    exact not_le.mpr h (selection hm.1 (fun i _ => hm.2 i) he)

  have support_edge {m b : ℕ} (h : Supports m b) (v : ℕ) (hv : 0 < v) :
      edge v m ≤ edge v b := by
    by_cases he : v.Coprime m
    · rw [cop_edge he];omega
    obtain ⟨q,hq,hd,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    rw [common_edge hq.one_lt hd (h q hq hg) hv]
    exact edge_bound _ _

  /- If all the prime factors occur together far out, one of the next three windows frees the
  corresponding factor. This is the expiration argument of @mariebks. -/

  have no_late_support {m : ℕ} (hm : Missing m) {n : ℕ}
      (h : ∀ i ≥ n+3, m < val i) : ¬ Supports m (val (n+3)) := by
    intro hd
    have hm1 : 1 < m := by
      have hne := hm.2 0
      rw [initial.1] at hne
      have := hm.1
      omega
    obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd hm1.ne'
    have d := common_edge hr.one_lt (hd r hr hrm) hrm (pos _)
    have a := support_edge hd (val n) (pos _)
    have b := support_edge hd (val (n+1)) (pos _)
    have c := support_edge hd (val (n+2)) (pos _)
    have e := support_edge hd (val (n+4)) (pos _)
    have f := support_edge hd (val (n+5)) (pos _)
    rw [sym_edge (val (n+4)) (val (n+3))] at e
    rw [sym_edge (val (n+5)) (val (n+3))] at f
    have w := window n
    have x := window (n+1)
    have y := window (n+2)
    have w0 := no_missing_window hm n (h _ le_rfl)
    have w1 := no_missing_window hm (n+1) (h _ (by omega))
    have w2 := no_missing_window hm (n+2) (h _ (by omega))
    have w3 := no_missing_window hm (n+3) (h _ (by omega))
    norm_num only [quad,tri,Nat.add_assoc] at w x y w0 w1 w2 w3
    omega

  have no_late_multiple {m : ℕ} (hm : Missing m) {n : ℕ}
      (h : ∀ i ≥ n+3, m < val i) : ¬m ∣ val (n+3) := by
    intro hd
    exact no_late_support hm h (fun _ _ he => he.trans hd)

  have eventually_no_support {m : ℕ} (hm : Missing m) :
      ∃ i, ∀ j ≥ i, ¬ Supports m (val j) := by
    obtain ⟨N,hN⟩ := eventually_large m
    refine ⟨N+3,fun j hj => ?_⟩
    have h := no_late_support hm (n:=j-3) (fun i hi => hN i (by omega))
    rwa [show j-3+3=j by omega] at h

  have eventually_free {m : ℕ} (hm : Missing m) : ∃ i, ∀ j ≥ i, ¬m ∣ val j := by
    obtain ⟨N,hN⟩ := eventually_large m
    refine ⟨N+3,fun j hj => ?_⟩
    have h := no_late_multiple hm (n:=j-3) (fun i hi => hN i (by omega))
    rwa [show j-3+3=j by omega] at h

  have mask_pos (n : ℕ) : 0 < mask n :=
    Nat.mul_pos (Nat.mul_pos (pos _) (pos _)) (pos _)

  have factors {p n : ℕ} (hp : p.Prime) : p ∣ mask n ↔
      p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2) := by
    unfold mask; rw [hp.dvd_mul,hp.dvd_mul,or_assoc]

  have edge_mul (a b z : ℕ) (ha : 0 < a) (hz : z.Coprime a) :
      edge a (z*b) = edge a b := by
    rw [sym_edge,rm_edge hz ha,sym_edge]

  have fits_scale {n r z : ℕ} (hr : Fits n r) (hz : z.Coprime (mask n)) :
      Fits n (z*r) := by
    unfold mask at hz; rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at hz
    unfold Fits quad
    rw [edge_mul _ _ z (pos _) hz.1.1,edge_mul _ _ z (pos _) hz.1.2,
      edge_mul _ _ z (pos _) hz.2]
    exact hr

  have clash_le (n : ℕ) : conflict n ≤ 1 := by
    have h := window n
    unfold quad at h
    unfold conflict
    omega

  have one_fits {n : ℕ} (h : conflict n = 1) : Fits n 1 := by
    unfold Fits quad
    rw [cop_edge (Nat.coprime_one_right _),cop_edge (Nat.coprime_one_right _),
      cop_edge (Nat.coprime_one_right _)]
    exact h

  have hit_fits {p n : ℕ} (hc : conflict n = 0) (hp : p.Prime) (hd : p ∣ mask n) :
      Fits n p := by
    unfold conflict tri at hc
    have ab := edge_cop (pos n) (show edge (val n) (val (n+1))=0 by omega)
    have ac := edge_cop (pos n) (show edge (val n) (val (n+2))=0 by omega)
    have bc := edge_cop (pos (n+1)) (show edge (val (n+1)) (val (n+2))=0 by omega)
    unfold Fits quad tri
    rw [hc,sym_edge (val n),sym_edge (val (n+1)),sym_edge (val (n+2)),
      prime_edge _ _ hp,prime_edge _ _ hp,prime_edge _ _ hp]
    rcases (factors hp).mp hd with a|b|c
    · have nb := hp.coprime_iff_not_dvd.mp (ab.coprime_dvd_left a)
      have nc := hp.coprime_iff_not_dvd.mp (ac.coprime_dvd_left a)
      simp [a,nb,nc]
    · have na := hp.coprime_iff_not_dvd.mp (ab.symm.coprime_dvd_left b)
      have nc := hp.coprime_iff_not_dvd.mp (bc.coprime_dvd_left b)
      simp [na,b,nc]
    · have na := hp.coprime_iff_not_dvd.mp (ac.symm.coprime_dvd_left c)
      have nb := hp.coprime_iff_not_dvd.mp (bc.symm.coprime_dvd_left c)
      simp [na,nb,c]

  have index_dvd {i n : ℕ} (hi : n ≤ i) (hj : i ≤ n+2) : val i ∣ mask n := by
    rcases (by omega : i=n ∨ i=n+1 ∨ i=n+2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · exact dvd_mul_left ..

  have val_gt_one {j : ℕ} (hj : 1 ≤ j) : 1 < val j := by
    have h1 := pos j
    have h2 : val j ≠ 1 := fun e => (show j ≠ 0 by omega) (val_inj (e.trans initial.1.symm))
    omega

  have entry_free {n p : ℕ} (hp : p.Prime)
      (he : ∀ j < n+3, ¬ p ∣ val j) : p.Coprime (mask n) := by
    rw [hp.coprime_iff_not_dvd, factors hp]
    exact fun h => h.elim (he _ (by omega))
      (fun e => e.elim (he _ (by omega)) (he _ (by omega)))

  /- An unused prime with no earlier multiple can itself be selected
  whenever the old triple already contributes the required edge. -/

  have entry_le {i p : ℕ} (hp : p.Prime) (he : ∀ j < i, ¬ p ∣ val j)
      (hc : 3 ≤ i → conflict (i-3) = 1) : val i ≤ p := by
    have hu : ∀ j < i, val j ≠ p := by
      intro j hj h
      exact he j hj (by rw [h])
    by_cases hi : 3 ≤ i
    · obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
      have ho : conflict n = 1 := by simpa using hc hi
      have hf := fits_scale (one_fits ho) (entry_free hp he)
      rw [mul_one] at hf
      exact selection hp.pos hu hf
    · apply selected_le
      refine ⟨hp.pos, ?_, ?_⟩
      · intro h
        obtain ⟨j,hj,e⟩ := (hist_mem i p).mp h
        exact hu j hj e
      · rw [hist_len]
        exact fun h => (hi h).elim

  have entry_first (h : Entry) {i : ℕ} (hi : (val i).Prime) :
      ∀ j < i, ¬ val i ∣ val j := by
    have ex : ∃ j, val i ∣ val j := ⟨i,dvd_refl _⟩
    have he : ∀ j < Nat.find ex, ¬ val i ∣ val j := fun j hj => Nat.find_min ex hj
    have hd := Nat.find_spec ex
    have hl := entry_le hi he (h _ _ hi hd he)
    have e := val_inj (Nat.le_antisymm hl (Nat.le_of_dvd (pos _) hd))
    rwa [e] at he

  have prime_order (h : Entry) :
      ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j := by
    intro i j hij hi hj
    have hc := h i (val i) hi (dvd_refl _) (entry_first h hi)
    have hl := entry_le (i:=i) hj (fun k hk => entry_first h hj k (hk.trans hij)) hc
    exact lt_of_le_of_ne hl (fun e => hij.ne (val_inj e))

  /- In a clean triple, a new prime enters together with the least prime
  factor of the mask. Each product with a mask prime is an unused candidate. -/

  have mixed {n p : ℕ} (hp : p.Prime) (hd : p ∣ val (n+3))
      (he : ∀ j < n+3, ¬ p ∣ val j) (h0 : conflict n = 0) :
      ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
        ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s := by
    have hfree := entry_free hp he
    have upper (s : ℕ) (hs : s.Prime) (hd' : s ∣ mask n) : val (n+3) ≤ p*s := by
      apply selection (Nat.mul_pos hp.pos hs.pos) _ (fits_scale (hit_fits h0 hs hd') hfree)
      intro j hj hj'
      exact he j hj (by rw [hj']; exact dvd_mul_right ..)
    have hnc : ¬ (val (n+3)).Coprime (mask n) := by
      intro hc
      unfold mask at hc; rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hc
      have hw := window n
      unfold conflict at h0
      unfold quad at hw
      rw [h0,cop_edge hc.1.1.symm,cop_edge hc.1.2.symm,cop_edge hc.2.symm] at hw
      omega
    obtain ⟨r,hr,hrd,hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpr : p.Coprime r := hfree.coprime_dvd_right hrm
    have hl := Nat.le_of_dvd (pos _) (hpr.mul_dvd_of_dvd_of_dvd hd hrd)
    refine ⟨r,hr,hrm,Nat.le_antisymm (upper r hr hrm) hl,?_⟩
    intro s hs hd'
    exact Nat.le_of_mul_le_mul_left (hl.trans (upper s hs hd')) hp.pos

  exact ⟨@sym_edge, @edge_bound, @cop_edge, @edge_cop, @prime_edge, @initial, @pos, @val_inj, @window, @selection, @eventually_large, @used_iff, @used_card, @used_pos, @force, @edge_mono, @common_edge, @no_missing_window, @support_edge, @eventually_no_support, @eventually_free, @mask_pos, @factors, @fits_scale, @clash_le, @one_fits, @hit_fits, @index_dvd, @val_gt_one, @entry_le, @prime_order, @mixed⟩

/- The values divided by prefix length have uniformly small upper tails. No omission assumption is needed. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem tailBound :
    let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
    let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
    let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
    let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
    let val (n:ℕ) := a (n+1)
    let mask (n : ℕ) := val n * val (n+1) * val (n+2)
    let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
    let Small (n M : ℕ) := ∃ r, 0 < r ∧ r ≤ M ∧ Fits n r
    let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
    let spikes (X t : ℕ) := (Icc 1 X).filter fun v => (t:ℝ) < J v ^ 6
    let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
    let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
    let Tight : Prop := ∀ A : ℕ, ∃ K B : ℕ, 1 ≤ K ∧ ∀ N ≥ B, A*(excess K N).card ≤ N
    (∀ {n t : ℕ} (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), J (mask n)^2 ≤ (t:ℝ)) ∧
    (∀ {n M t N : ℕ} (_hn : n+3 < N) (_hs : Small n M)
        (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), val (n+3) ≤ M*(t*N+1)) ∧
    (∀ (D : Finset ℕ) (r : ℕ), (touched D r).card ≤ r * D.card) ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ X t : ℕ, t^4*(spikes X t).card ≤ C*X) ∧
    (∀ (K t N : ℕ), (hot K t N).card ≤ (excess K N).card + (spikes (K*N) t).card) ∧
    (∀ {N C : ℕ} (_hn : 1 ≤ N) (_hc : ∀ X u, u^4*(spikes X u).card ≤ C*X)
        (t : ℕ) (_ht : 12^9 ≤ t), t*(excess (t^18) N).card ≤ 2*(6*C+20)*N) ∧
    (Tight) := by
  intro J edge tri quad val mask Fits Small excess spikes touched hot Tight

  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let used (N : ℕ) := (range N).image val
  let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
  let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let room (n t : ℕ) := ∀ j, n ≤ j → j < n+3 → J (val j)^6 ≤ ((t^6:ℕ):ℝ)
  let band (t N r : ℕ) := (used N).filter fun v => 1 ≤ v ∧ v ≤ t^18*N ∧ r ∣ v
  let shadow (t N : ℕ) := touched (hot (t^20) (t^6) N) 3
  let heavy (t N : ℕ) := (Icc 1 (t^10*N)).filter fun r =>
    r.Prime ∧ t^12*N ≤ 2*r*(band t N r).card
  let largePrimes (t N : ℕ) := (used N).filter fun p => p.Prime ∧ t^10*N < p

  obtain ⟨_, J_one, J_mul, J_avoid, moment, _, _⟩ :
      (∀ {p : ℕ} (_hp : Nat.Prime p), 0 < 1 - 1 / Real.sqrt p) ∧
      (∀ (m : ℕ), 1 ≤ J m) ∧
      (∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b), J (a*b) ≤ J a * J b) ∧
      (∀ {m : ℕ} (_hm : 0 < m) (T : ℕ), (T:ℝ) ≤ J m ^ 2 * (((Icc 1 T).filter fun v => v.Coprime m).card:ℝ)) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ,
          (∑ v ∈ Icc 1 X, (∏ p ∈ v.primeFactors, (1 - 1 / Real.sqrt p)⁻¹) ^ (24:ℕ)) ≤ C * X) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + m.primeFactors.card) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + 2 * Real.sqrt m) := primeSieve

  obtain ⟨_, light_mass⟩ :
      (∀ (K A L : ℕ) (_hK : 1 ≤ K) (_hA : 1 ≤ A), ∃ R N₀ : ℕ, ∀ N ≥ N₀, ∀ S T : Finset ℕ,
            S ⊆ Icc 1 (K*N) → T ⊆ Icc 1 (K*N) → N ≤ A*S.card → N ≤ A*T.card →
            ∃ r : ℕ, r.Prime ∧ L < r ∧ r ≤ R ∧ (∃ v ∈ S, r ∣ v) ∧
              N ≤ 4*A*r*(T.filter fun u => r ∣ u).card) ∧
      (∀ {t N : ℕ} (_ht : 2 ≤ t) (_hn : 1 ≤ N) (D U : Finset ℕ)
          (_hd : ∀ r ∈ D, Nat.Prime r) (_hu : U.card ≤ N)
          (_h : ∀ r ∈ D, t^12*N ≤ 2*r*(U.filter fun v => 1 ≤ v ∧ v ≤ t^18*N ∧ r ∣ v).card), (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4) := largeFactors

  obtain ⟨min_allowed, few_small_factors⟩ :
      (∀ {t r : ℕ} (D : Finset ℕ) (_hd : ∀ q ∈ D, Nat.Prime q)
          (_hm : (t:ℝ)^12 * (∑ q ∈ D, 1 / (q:ℝ)) ≤ 4) (_hr : r ∈ D), t^12 ≤ 4*r) ∧
      (∀ {t N : ℕ} (_ht : 2 ≤ t) (_hn : 1 ≤ N) (D S : Finset ℕ)
          (_hd : ∀ r ∈ D, Nat.Prime r) (_hm : (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4)
          (_hs : ∀ v ∈ S, (v ∈ D ∧ v ≤ t^10*N) ∨
            (v ∈ Icc 1 (t^20*N) ∧ ∃ r ∈ D, ∃ q ∈ D, r*q ∣ v)), t^2 * S.card ≤ 20*N) := fewComposites

  obtain ⟨_, _, _, _, _, initial, pos, val_inj, _, selection, _, _, used_card, _, force, _, _, _, _, _, _, mask_pos, factors, fits_scale, clash_le, one_fits, hit_fits, index_dvd, val_gt_one, _, _, mixed⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  have J_mask {n t : ℕ} (h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t) :
      J (mask n)^2 ≤ (t:ℝ) := by
    let B := max (J (val n)) (max (J (val (n+1))) (J (val (n+2))))
    have hb : B^6 ≤ (t:ℝ) := by
      unfold B
      rcases le_total (max (J (val (n+1))) (J (val (n+2)))) (J (val n)) with he|he
      · rw [max_eq_left he]
        exact h _ le_rfl (by omega)
      rw [max_eq_right he]
      rcases le_total (J (val (n+1))) (J (val (n+2))) with ha|ha
      · rw [max_eq_right ha]
        exact h _ (by omega) (by omega)
      rw [max_eq_left ha]
      exact h _ (by omega) (by omega)
    have hm : J (mask n) ≤ B^3 := by
      unfold mask
      have h0 : 0 ≤ J (val (n+2)) := zero_le_one.trans (J_one _)
      have h1 : J (val n) ≤ B := le_max_left _ _
      have h2 : J (val (n+1)) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      have h3 : J (val (n+2)) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      refine (J_mul (Nat.mul_pos (pos _) (pos _)) (pos _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (J_mul (pos _) (pos _)) h0).trans ?_
      rw [show B^3 = B*B*B by ring]
      have h4 := J_one (val (n+1))
      have h5 := J_one (val n)
      have h6 := h0.trans h3
      gcongr
    refine (pow_le_pow_left₀ (zero_le_one.trans (J_one _)) hm 2).trans ?_
    rw [← pow_mul]
    exact hb

  have small_bound {n M t N : ℕ} (hn : n+3 < N) (hs : Small n M)
      (h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t) :
      val (n+3) ≤ M*(t*N+1) := by
    obtain ⟨r,hr,hrM,hrf⟩ := hs
    by_contra! hl
    let Z := (Icc 1 (t*N+1)).filter fun v => v.Coprime (mask n)
    have hcard : Z.card ≤ N := by
      rw [←used_card N]
      refine card_le_card_of_injOn (fun z => z*r) ?_ ?_
      · intro z hz
        obtain ⟨hz,hc⟩ := mem_filter.mp hz
        obtain ⟨h1,h2⟩ := mem_Icc.mp hz
        apply force hn (Nat.mul_pos h1 hr) _ (fits_scale hrf hc)
        rw [Nat.mul_comm]
        exact lt_of_le_of_lt (Nat.mul_le_mul hrM h2) hl
      · intro u _ v _ he
        exact Nat.eq_of_mul_eq_mul_right hr he
    have hb := J_avoid (mask_pos n) (t*N+1)
    have he := hb.trans (mul_le_mul (J_mask h) (Nat.cast_le (α:=ℝ) |>.mpr hcard)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    push_cast at he
    linarith

  have touched_card (D : Finset ℕ) (r : ℕ) : (touched D r).card ≤ r * D.card := by
    rw [Nat.mul_comm]
    refine card_biUnion_le.trans ?_
    simp [Nat.card_Icc]

  have spike_count : ∃ C : ℕ, 1 ≤ C ∧ ∀ X t : ℕ, t^4*(spikes X t).card ≤ C*X := by
    obtain ⟨c,hc,h⟩ := moment
    obtain ⟨C,hC⟩ := exists_nat_gt c
    refine ⟨C,by exact_mod_cast (hc.trans hC.le : (1:ℝ) ≤ C),?_⟩
    intro X t
    have he : (t:ℝ)^4*(spikes X t).card ≤ (C:ℝ)*X := calc
      _ = ∑ _ ∈ spikes X t, (t:ℝ)^4 := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ v ∈ spikes X t, J v^24 := by
        refine sum_le_sum fun v hv => ?_
        rw [show 24=6*4 by decide,pow_mul]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hv).2.le 4
      _ ≤ ∑ v ∈ Icc 1 X, J v^24 := sum_le_sum_of_subset_of_nonneg
        (filter_subset ..) (fun v _ _ => by positivity)
      _ ≤ c*X := h X
      _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (by positivity)
    exact_mod_cast he

  have hot_card (K t N : ℕ) :
      (hot K t N).card ≤ (excess K N).card + (spikes (K*N) t).card := by
    let F := (range N).filter fun i => val i ∈ spikes (K*N) t
    have hs : hot K t N ⊆ excess K N ∪ F := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      by_cases ho : K*N < val i
      · exact mem_union_left _ (mem_filter.mpr ⟨h1,ho⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨h1,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨pos _,le_of_not_gt ho⟩,h2.resolve_left ho⟩⟩)
    have hl : F.card ≤ (spikes (K*N) t).card :=
      card_le_card_of_injOn val (fun _ h => (mem_filter.mp h).2) val_inj.injOn
    exact (card_le_card hs).trans (card_union_le .. |>.trans (Nat.add_le_add_left hl _))

  have pressure {n t N r : ℕ} (ht : 2 ≤ t) (_hn : 1 ≤ N) (hu : n+3 < N)
      (h : room n t) (hg : t^18*N < val (n+3))
      (hr : r.Prime) (hs : r ≤ t^10*N) (hd : r ∣ mask n) (hc : conflict n = 0) :
      t^12*N ≤ 2*r*(band t N r).card := by
    let X := t^18*N
    let Z := (Icc 1 (X/r)).filter fun z => z.Coprime (mask n)
    have hz : Z.card ≤ (band t N r).card := by
      refine card_le_card_of_injOn (fun z => z*r) ?_ ?_
      · intro z h1
        obtain ⟨he,ho⟩ := mem_filter.mp h1
        obtain ⟨hl,hx⟩ := mem_Icc.mp he
        have hp := Nat.mul_pos hl hr.pos
        have hx' := (Nat.le_div_iff_mul_le hr.pos).mp hx
        exact mem_filter.mpr ⟨force hu hp (lt_of_le_of_lt hx' hg) (fits_scale (hit_fits hc hr hd) ho),
          hp,hx',dvd_mul_left ..⟩
      intro x _ y _ he
      exact Nat.eq_of_mul_eq_mul_right hr.pos he
    have hh := (J_avoid (mask_pos n) (X/r)).trans
      (mul_le_mul (J_mask h) (Nat.cast_le (α:=ℝ) |>.mpr hz) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have he : X/r ≤ t^6*(band t N r).card := by exact_mod_cast hh
    have hc' : r ≤ X := hs.trans (Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by omega) (by decide)))
    have hp : 1 ≤ X/r := (Nat.le_div_iff_mul_le hr.pos).mpr (by simpa)
    have hx := (Nat.lt_mul_div_succ X hr.pos).le.trans
      (Nat.mul_le_mul_left r (show X/r+1 ≤ 2*(t^6*(band t N r).card) by omega))
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^6)
    calc
      _ = X := by unfold X;rw [←Nat.mul_assoc,←pow_add]
      _ ≤ _ := hx
      _ = _ := by ring

  have free_excludes {n t N : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ N) (hu : n+3 < N)
      (h : room n t) (hg : t^18*N < val (n+3)) : conflict n = 0 := by
    by_contra he
    have hf : conflict n = 1 := by have := clash_le n;omega
    have hh := small_bound (M:=1) hu ⟨1,by decide,le_rfl,one_fits hf⟩ h
    have hx : t^6*N+1 ≤ t^18*N := by
      have hl := Nat.pow_lt_pow_right ht (by decide : 6 < 18)
      have hz := Nat.mul_lt_mul_of_pos_right hl hn
      omega
    omega

  have first_bound {n t N p : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ N) (hu : n+3 < N)
      (h : room n t) (hp : p.Prime) (hd : p ∣ val (n+3))
      (he : ∀ j < n+3, ¬ p ∣ val j) : p ≤ t^10*N := by
    obtain ⟨r,hr,hf,hg⟩ : ∃ r : ℕ, 0 < r ∧ Fits n r ∧ p*r ≤ val (n+3) := by
      by_cases hc : conflict n = 0
      · obtain ⟨r,hr,hdr,hb,_⟩ := mixed hp hd he hc
        exact ⟨r,hr.pos,hit_fits hc hr hdr,hb.ge⟩
      exact ⟨1,by decide,one_fits (by have := clash_le n;omega),
        by rw [mul_one]; exact Nat.le_of_dvd (pos _) hd⟩
    have hh := small_bound (M:=r) hu ⟨r,hr,le_rfl,hf⟩ h
    rw [Nat.mul_comm r] at hh
    have hb := Nat.le_of_mul_le_mul_right (hg.trans hh) hr
    have hl := Nat.pow_lt_pow_right ht (by decide : 6 < 10)
    have hz := Nat.mul_lt_mul_of_pos_right hl hn
    omega

  have first_unique {i p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ val i)
      (hg : q ∣ val i) (he : ∀ j < i, ¬ p ∣ val j) (hf : ∀ j < i, ¬ q ∣ val j) : p = q := by
    rcases le_or_gt 3 i with hi|hi
    · obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
      by_cases hc : conflict n = 0
      · obtain ⟨r,hr,hrd,hb,_⟩ := mixed hp hd he hc
        rw [hb,hq.dvd_mul] at hg
        rcases hg with h|h
        · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
        rcases (factors hq).mp (h.trans hrd) with he'|he'|he'
        all_goals exact False.elim (hf _ (by omega) he')
      have hpc : p.Coprime (mask n) := hp.coprime_iff_not_dvd.mpr fun h => by
        rcases (factors hp).mp h with ho|ho|ho
        all_goals exact he _ (by omega) ho
      have hb := selection hp.pos (n:=n) (fun j hj hj' => he _ hj (hj'.symm ▸ dvd_refl p))
        (by simpa [Fits] using fits_scale (one_fits (show conflict n = 1 by have := clash_le n;omega)) hpc)
      have hv := le_antisymm hb (Nat.le_of_dvd (pos _) hd)
      rw [hv] at hg
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hg).symm
    interval_cases i
    · rw [initial.1] at hd; exact False.elim (hp.not_dvd_one hd)
    · have hv : (val 1).Prime := by rw [initial.2.1];decide
      exact ((Nat.prime_dvd_prime_iff_eq hp hv).mp hd).trans ((Nat.prime_dvd_prime_iff_eq hq hv).mp hg).symm
    · have hv : (val 2).Prime := by rw [initial.2.2];decide
      exact ((Nat.prime_dvd_prime_iff_eq hp hv).mp hd).trans ((Nat.prime_dvd_prime_iff_eq hq hv).mp hg).symm

  have heavy_prime {t N : ℕ} : ∀ r ∈ heavy t N, Nat.Prime r :=
    fun _ h => (mem_filter.mp h).2.1

  have light {t N : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ N) :
      (t:ℝ)^12 * (∑ r ∈ heavy t N, 1 / (r:ℝ)) ≤ 4 :=
    light_mass ht hn _ (used N) heavy_prime (used_card _).le (fun _ h => (mem_filter.mp h).2.2)

  have room_of {t N n : ℕ} (hu : n+3 < N) (hx : n+3 ∉ shadow t N) :
      room n t ∧ val (n+2) ≤ t^20*N := by
    have h (j : ℕ) (hj : n ≤ j) (hj' : j < n+3) :
        ¬ (t^20*N < val j ∨ ((t^6:ℕ):ℝ) < J (val j)^6) :=
      fun z => hx (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),z⟩,
        mem_Icc.mpr ⟨by omega,by omega⟩⟩)
    exact ⟨fun j hj hh => le_of_not_gt (fun hh' => h j hj hh (.inr hh')),
      le_of_not_gt (fun hh' => h (n+2) (by omega) (by omega) (.inl hh'))⟩

  have two_heavy {t N v : ℕ} (ht : 3 ≤ t) (hn : 1 ≤ N) (hv : 1 < v)
      (hmax : v ≤ t^20*N) (hcomp : ¬v.Prime)
      (hf : ∀ r : ℕ, r.Prime → r ≤ t^10*N → r ∣ v → r ∈ heavy t N) :
      ∃ r ∈ heavy t N, ∃ q ∈ heavy t N, r*q ∣ v := by
    let r := v.minFac
    have hr : r.Prime := Nat.minFac_prime hv.ne'
    have hd : r ∣ v := Nat.minFac_dvd _
    have hs : r^2 ≤ v := Nat.minFac_sq_le_self (by omega) hcomp
    have hu : r ≤ t^10*N := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega : 0 ≤ t^10*N)
      rw [mul_pow,←pow_mul]
      exact (hs.trans hmax).trans (Nat.mul_le_mul_left _ (by nlinarith))
    have hrh := hf r hr hu hd
    obtain ⟨u,hvu⟩ := hd
    have hru : r ≤ u := Nat.le_of_mul_le_mul_left (by rw [←sq,←hvu];exact hs) hr.pos
    have hb := min_allowed (heavy t N) heavy_prime (light (by omega) hn) hrh
    have hl : t^10 ≤ r := by
      have ha : t^10*4 ≤ t^12 := by
        rw [show t^12 = t^10*t^2 by rw [←pow_add]]
        exact Nat.mul_le_mul_left _ (by nlinarith)
      exact Nat.le_of_mul_le_mul_right (by rw [mul_comm r];exact ha.trans hb) (by decide : 0 < 4)
    have hu' : u ≤ t^10*N := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^10)
      rw [←Nat.mul_assoc,←pow_add]
      exact (Nat.mul_le_mul_right u hl).trans (hvu.symm.le.trans hmax)
    have hq := Nat.minFac_prime (show u ≠ 1 by have := hr.two_le;omega)
    have hqd := Nat.minFac_dvd u
    refine ⟨r,hrh,u.minFac,hf _ hq ?_ ?_,?_⟩
    · exact (Nat.le_of_dvd (hr.pos.trans_le hru) hqd).trans hu'
    · rw [hvu];exact hqd.trans (dvd_mul_left ..)
    · rw [hvu];exact mul_dvd_mul_left _ hqd

  have large_prime_count {t N : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ N) :
      (largePrimes t N).card ≤ (shadow t N).card := by
    have ex : ∀ p ∈ largePrimes t N, ∃ j ∈ shadow t N, p ∣ val j ∧ ∀ i < j, ¬p ∣ val i := by
      intro p hp
      obtain ⟨hp,hpr,hb⟩ := mem_filter.mp hp
      obtain ⟨i,hi,hv⟩ := mem_image.mp hp
      have he : ∃ k, p ∣ val k := ⟨i,hv.symm ▸ dvd_refl _⟩
      let j := Nat.find he
      have hj : j < N := lt_of_le_of_lt (Nat.find_min' he (show p ∣ val i by rw [hv])) (mem_range.mp hi)
      have hd : p ∣ val j := Nat.find_spec he
      have hm : ∀ i < j, ¬p ∣ val i := fun _ h => Nat.find_min he h
      refine ⟨j,?_,hd,hm⟩
      by_contra hh
      have hl : 3 ≤ j := by
        have h2 : 3 ≤ t^10*N :=
          (show 3 ≤ 2^10*1 by decide).trans (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) hn)
        have hx := Nat.le_of_dvd (pos _) hd
        by_contra! ho
        interval_cases j
        · rw [initial.1] at hx;omega
        · rw [initial.2.1] at hx;omega
        · rw [initial.2.2] at hx;omega
      obtain ⟨n,heq⟩ : ∃ n, j=n+3 := ⟨j-3,by omega⟩
      rw [heq] at hd hm hj hh
      exact not_le.mpr hb (first_bound ht hn hj (room_of hj hh).1 hpr hd hm)
    choose! f hf using ex
    apply card_le_card_of_injOn f (fun p hp => (hf p hp).1)
    intro p hp q hq he
    obtain ⟨_,hd,hm⟩ := hf p hp
    rw [he] at hd hm
    exact first_unique (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1 hd
      (hf q hq).2.1 hm (hf q hq).2.2

  have prev_count {t N : ℕ} (ht : 3 ≤ t) (hn : 1 ≤ N) :
      t^2*(excess (t^18) N).card ≤ 2*t^2*(shadow t N).card + 20*N := by
    let F := excess (t^18) N
    let G := F \ shadow t N
    let U := G.image (fun i => val (i-1))
    let S := U \ largePrimes t N
    have h3 (i : ℕ) (h : i ∈ G) : 3 ≤ i := by
      have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
      have h2 : 3 ≤ t^18*N :=
        (show 3 ≤ 3^18*1 by decide).trans (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) hn)
      by_contra! ho
      interval_cases i
      · rw [initial.1] at hx;omega
      · rw [initial.2.1] at hx;omega
      · rw [initial.2.2] at hx;omega
    have hu : U.card = G.card := by
      apply card_image_of_injOn
      intro i hi j hj he
      have := val_inj he
      have := h3 i hi
      have := h3 j hj
      omega
    have hs : t^2*S.card ≤ 20*N := by
      apply few_small_factors (by omega) hn (heavy t N) S heavy_prime (light (by omega) hn)
      intro v hv
      obtain ⟨hu',hnp⟩ := mem_sdiff.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu'
      obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by have := h3 i hi;omega⟩
      obtain ⟨hf,hx⟩ := mem_sdiff.mp hi
      obtain ⟨hi',hg⟩ := mem_filter.mp hf
      have hiN := mem_range.mp hi'
      obtain ⟨hr,hv⟩ := room_of hiN hx
      have hc := free_excludes (by omega) hn hiN hr hg
      have hh (r : ℕ) (hpr : r.Prime) (hb : r ≤ t^10*N) (hd : r ∣ val (n+2)) :
          r ∈ heavy t N :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hb⟩,hpr,pressure (by omega) hn hiN hr hg hpr hb
          (hd.trans (index_dvd (by omega) le_rfl)) hc⟩
      by_cases hp : (val (n+2)).Prime
      · have hl : val (n+2) ≤ t^10*N :=
          le_of_not_gt (fun hz => hnp (mem_filter.mpr ⟨mem_image.mpr
            ⟨n+2,mem_range.mpr (by omega),rfl⟩,hp,hz⟩))
        exact Or.inl ⟨hh _ hp hl (dvd_refl _),hl⟩
      exact Or.inr ⟨mem_Icc.mpr ⟨pos _,hv⟩,two_heavy ht hn (val_gt_one (by omega)) hv hp hh⟩
    have hf : F.card ≤ G.card + (shadow t N).card := card_le_card_sdiff_add_card ..
    have hl : U.card ≤ S.card + (largePrimes t N).card := card_le_card_sdiff_add_card ..
    have hp := large_prime_count (by omega : 2 ≤ t) hn
    have he : (excess (t^18) N).card ≤ S.card + 2*(shadow t N).card := by
      change F.card ≤ _
      omega
    linarith only [hs,Nat.mul_le_mul_left (t^2) he]

  have uniform_step {t N C : ℕ} (ht : 3 ≤ t) (hn : 1 ≤ N)
      (hc : ∀ X u, u^4*(spikes X u).card ≤ C*X) :
      t^2*(excess (t^18) N).card ≤ 6*t^2*(excess (t^20) N).card + (6*C+20)*N := by
    have hs : t^2*(spikes (t^20*N) (t^6)).card ≤ C*N := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^20)
      have he := hc (t^20*N) (t^6)
      have hl : t^22 ≤ (t^6)^4 := by rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) (by decide)
      rw [←Nat.mul_assoc,←pow_add]
      exact (Nat.mul_le_mul_right _ hl).trans (he.trans (by rw [mul_left_comm]))
    have hh : (shadow t N).card ≤ 3*((excess (t^20) N).card +
        (spikes (t^20*N) (t^6)).card) :=
      (touched_card ..).trans (Nat.mul_le_mul_left _ (hot_card ..))
    linarith only [prev_count ht hn,hs,Nat.mul_le_mul_left (t^2) hh]

  have uniform_bound {N C : ℕ} (hn : 1 ≤ N) (hc : ∀ X u, u^4*(spikes X u).card ≤ C*X)
      (t : ℕ) (ht : 12^9 ≤ t) : t*(excess (t^18) N).card ≤ 2*(6*C+20)*N := by
    let V := (range N).sup val
    suffices ∀ b k : ℕ, 12^9 ≤ k → V-k ≤ b →
        k*(excess (k^18) N).card ≤ 2*(6*C+20)*N by exact this _ t ht le_rfl
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro k hk hbk
      have h3 : 3 ≤ k := (by decide : 3 ≤ 12^9).trans hk
      by_cases hV : V ≤ k
      · have he : excess (k^18) N = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hi,hx⟩ := mem_filter.mp hi
          have h1 : val i ≤ V := le_sup hi
          have h2 : k ≤ k^18 := Nat.le_self_pow (by decide) _
          have h4 := Nat.le_mul_of_pos_right (k^18) hn
          omega
        simp [he]
      have hi := ih (V-12*k) (by omega) (12*k) (by omega) le_rfl
      have hsub : excess (k^20) N ⊆ excess ((12*k)^18) N := by
        intro i hi'
        obtain ⟨hu,hx⟩ := mem_filter.mp hi'
        refine mem_filter.mpr ⟨hu,lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hx⟩
        rw [mul_pow,show k^20=k^2*k^18 by rw [←pow_add]]
        exact Nat.mul_le_mul_right _ (by simpa only [←pow_mul] using Nat.pow_le_pow_left hk 2)
      have hi' := (Nat.mul_le_mul_left (12*k) (card_le_card hsub)).trans hi
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
      have ha := Nat.le_mul_of_pos_left ((6*C+20)*N) (by omega : 0 < k)
      linarith only [uniform_step h3 hn hc,Nat.mul_le_mul_left k hi',ha]

  have tight : Tight := by
    intro A
    obtain ⟨C,_,hc⟩ := spike_count
    let D := 2*(6*C+20)
    let t := A*D+12^9
    have hd : 0 < D := by unfold D;omega
    have ht : 12^9 ≤ t := Nat.le_add_left _ _
    refine ⟨t^18,1,Nat.pow_pos (by omega),?_⟩
    intro N hN
    have h := uniform_bound hN hc t ht
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [←mul_assoc,mul_comm D A]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right (A*D) (12^9))).trans h

  exact ⟨@J_mask, @small_bound, @touched_card, @spike_count, @hot_card, @uniform_bound, @tight⟩

/- A shift that removes one small prime while preserving the others almost always lands on a used value. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem shifting :
    let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
    let val (n:ℕ) := a (n+1)
    let used (N : ℕ) := (range N).image val
    let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
    let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
    let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
    let Tight : Prop := ∀ A : ℕ, ∃ K B : ℕ, 1 ≤ K ∧ ∀ N ≥ B, A*(excess K N).card ≤ N
    let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
    let Normal (K Y N i : ℕ) : Prop :=
      3 ≤ i ∧ i < N ∧ ∀ j, j ≤ i → i ≤ j+3 → val j ≤ K*N ∧ J (val j) ≤ Y
    let slides (p Q t N : ℕ) :=
      (used N).filter fun x => p ∣ x ∧ p*Q < x ∧ x - t*Q ∉ used N
    let SlideLaw : Prop :=
      ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ,
        ∃ Q B : ℕ, 0 < Q ∧ d ∣ Q ∧ ¬ p ∣ Q ∧ ∀ N ≥ B, ∀ t : ℕ,
          1 ≤ t → t < p → A*(slides p Q t N).card ≤ N
    let census (d N : ℕ) :=
      ((used N).filter fun v => v.Coprime d).card
    let ValueLaw : Prop :=
      ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ, ∃ B : ℕ, ∀ N ≥ B,
        A*(p-1)*census d N ≤ A*p*census (d*p) N + N
    (∀ {K Y N i : ℕ} (_hi : i < N) (_ho : i ∉ outliers K Y N), Normal K Y N i) ∧
    (∀ (_s : Tight) (A : ℕ), ∃ K Y B : ℕ, 1 ≤ K ∧ 1 ≤ Y ∧ ∀ N ≥ B, A*(outliers K Y N).card ≤ N) ∧
    (∀ {p Q t u x y : ℕ} (_hp : p.Prime) (_hn : ¬p ∣ Q)
        (_ht : t < p) (_hu : u < p) (_hx : p ∣ x) (_hy : p ∣ y)
        (_hl : p*Q < x) (_hr : p*Q < y) (_he : x - t*Q = y - u*Q), t = u ∧ x = y) ∧
    (∀ (_s : Tight), SlideLaw) ∧
    (ValueLaw) := by
  intro J val used excess touched hot Tight outliers Normal slides SlideLaw census ValueLaw

  let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
  let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
  let mask (n : ℕ) := val n * val (n+1) * val (n+2)
  let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
  let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
  let Small (n M : ℕ) := ∃ r, 0 < r ∧ r ≤ M ∧ Fits n r
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let spikes (X t : ℕ) := (Icc 1 X).filter fun v => (t:ℝ) < J v ^ 6
  let Pivot (i j : ℕ) : Prop :=
    j ≤ i ∧ i ≤ j+3 ∧
    (∀ k, k < i → i ≤ k+3 → edge (val k) (val i) = 1 → k = j) ∧
    (∀ k, k < i → i ≤ k+3 → edge (val k) (val i) = 0 → (val k).Coprime (val j))
  let Modulus (L p Q : ℕ) : Prop :=
    1 ≤ Q ∧ ¬ p ∣ Q ∧ (∀ q : ℕ, q.Prime → q ≤ L → q ≠ p → q ∣ Q) ∧
    (∀ q : ℕ, q.Prime → L < q → ¬ q ∣ Q)

  obtain ⟨_, J_one, _, _, _, _, residue_block⟩ :
      (∀ {p : ℕ} (_hp : Nat.Prime p), 0 < 1 - 1 / Real.sqrt p) ∧
      (∀ (m : ℕ), 1 ≤ J m) ∧
      (∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b), J (a*b) ≤ J a * J b) ∧
      (∀ {m : ℕ} (_hm : 0 < m) (T : ℕ), (T:ℝ) ≤ J m ^ 2 * (((Icc 1 T).filter fun v => v.Coprime m).card:ℝ)) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ,
          (∑ v ∈ Icc 1 X, (∏ p ∈ v.primeFactors, (1 - 1 / Real.sqrt p)⁻¹) ^ (24:ℕ)) ≤ C * X) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + m.primeFactors.card) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + 2 * Real.sqrt m) := primeSieve

  obtain ⟨bridge, _⟩ :
      (∀ (K A L : ℕ) (_hK : 1 ≤ K) (_hA : 1 ≤ A), ∃ R N₀ : ℕ, ∀ N ≥ N₀, ∀ S T : Finset ℕ,
            S ⊆ Icc 1 (K*N) → T ⊆ Icc 1 (K*N) → N ≤ A*S.card → N ≤ A*T.card →
            ∃ r : ℕ, r.Prime ∧ L < r ∧ r ≤ R ∧ (∃ v ∈ S, r ∣ v) ∧
              N ≤ 4*A*r*(T.filter fun u => r ∣ u).card) ∧
      (∀ {t N : ℕ} (_ht : 2 ≤ t) (_hn : 1 ≤ N) (D U : Finset ℕ)
          (_hd : ∀ r ∈ D, Nat.Prime r) (_hu : U.card ≤ N)
          (_h : ∀ r ∈ D, t^12*N ≤ 2*r*(U.filter fun v => 1 ≤ v ∧ v ≤ t^18*N ∧ r ∣ v).card), (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4) := largeFactors

  obtain ⟨sym_edge, edge_bound, cop_edge, edge_cop, _, _, pos, val_inj, window, _, _, used_iff, _, used_pos, force, _, common_edge, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  obtain ⟨_, _, touched_card, spike_count, hot_card, _, tight⟩ :
      (∀ {n t : ℕ} (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), J (mask n)^2 ≤ (t:ℝ)) ∧
      (∀ {n M t N : ℕ} (_hn : n+3 < N) (_hs : Small n M)
          (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), val (n+3) ≤ M*(t*N+1)) ∧
      (∀ (D : Finset ℕ) (r : ℕ), (touched D r).card ≤ r * D.card) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X t : ℕ, t^4*(spikes X t).card ≤ C*X) ∧
      (∀ (K t N : ℕ), (hot K t N).card ≤ (excess K N).card + (spikes (K*N) t).card) ∧
      (∀ {N C : ℕ} (_hn : 1 ≤ N) (_hc : ∀ X u, u^4*(spikes X u).card ≤ C*X)
          (t : ℕ) (_ht : 12^9 ≤ t), t*(excess (t^18) N).card ≤ 2*(6*C+20)*N) ∧
      (Tight) := tailBound

  have normal_of {K Y N i : ℕ} (hi : i < N) (ho : i ∉ outliers K Y N) :
      Normal K Y N i := by
    refine ⟨?_,hi,?_⟩
    · by_contra! h
      exact ho (mem_union_left _ (mem_union_left _ (mem_range.mpr h)))
    intro j hj hl
    have ha : j ∉ hot K Y N := by
      intro h
      by_cases he : j=i
      · exact ho (mem_union_left _ (mem_union_right _ (he ▸ h)))
      exact ho (mem_union_right _ (mem_biUnion.mpr ⟨j,h,mem_Icc.mpr ⟨by omega,hl⟩⟩))
    have hb : ¬ (K*N < val j ∨ (Y:ℝ) < J (val j)^6) :=
      fun he => ha (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)
    exact ⟨le_of_not_gt (fun h => hb (.inl h)),
      (le_self_pow₀ (J_one _) (by decide : (6:ℕ) ≠ 0)).trans
        (le_of_not_gt (fun h => hb (.inr h)))⟩

  have outliers_small (s : Tight) (A : ℕ) :
      ∃ K Y B : ℕ, 1 ≤ K ∧ 1 ≤ Y ∧ ∀ N ≥ B, A*(outliers K Y N).card ≤ N := by
    obtain ⟨K,B,hK,h⟩ := s (12*A)
    obtain ⟨C,hC,hc⟩ := spike_count
    let Y := 12*A*C*K+1
    have hy : 1 ≤ Y := by unfold Y;omega
    refine ⟨K,Y,B+9*A,hK,hy,?_⟩
    intro N hN
    have he : 12*A*(excess K N).card ≤ N := h N (by omega)
    have hf : 12*A*(spikes (K*N) Y).card ≤ N := by
      have hx := hc (K*N) Y
      have hb : 12*A*C*K ≤ Y^4 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) Y)
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hC hK)
      refine le_trans ?_ (le_trans (Nat.mul_le_mul_right (spikes (K*N) Y).card hb) hx) |>.trans ?_
      · exact le_of_eq (by ring)
      · exact le_of_eq (by ring)
    have hg : (outliers K Y N).card ≤ 3+4*(hot K Y N).card := by
      unfold outliers
      refine (card_union_le ..).trans ?_
      have hh := Nat.add_le_add (card_union_le (range 3) (hot K Y N))
        (touched_card (hot K Y N) 3)
      rw [card_range] at hh
      omega
    have hu := Nat.mul_le_mul_left (12*A) (hot_card K Y N)
    have hw := Nat.mul_le_mul_left (3*A) hg
    linarith only [he,hf,hN,hu,hw,Nat.zero_le B]

  have shift_good {d p Q t x : ℕ} (hp : p.Prime) (hd : d ∣ Q)
      (hn : ¬p ∣ Q) (ht : 1 ≤ t) (htp : t < p) (hx : x.Coprime d)
      (hv : p ∣ x) (hl : p*Q < x) : (x - t*Q).Coprime (d*p) := by
    have hle := (Nat.mul_le_mul_right Q htp.le).trans hl.le
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rw [← Nat.add_coprime_iff_left (hd.trans (dvd_mul_left Q t)), Nat.sub_add_cancel hle]
      exact hx
    · apply Nat.Coprime.symm
      rw [hp.coprime_iff_not_dvd,Nat.dvd_sub_iff_right hle hv]
      exact hp.not_dvd_mul (fun h => htp.not_ge (Nat.le_of_dvd ht h)) hn

  have shift_unique {p Q t u x y : ℕ} (hp : p.Prime) (hn : ¬p ∣ Q)
      (ht : t < p) (hu : u < p) (hx : p ∣ x) (hy : p ∣ y)
      (hl : p*Q < x) (hr : p*Q < y) (he : x - t*Q = y - u*Q) : t = u ∧ x = y := by
    have ht' := (Nat.mul_le_mul_right Q ht.le).trans hl.le
    have hu' := (Nat.mul_le_mul_right Q hu.le).trans hr.le
    have dir (v w : ℕ) (hv : v < p) (hd : p ∣ v*Q - w*Q) : v ≤ w := by
      rw [← Nat.sub_mul] at hd
      have h := (hp.dvd_mul.mp hd).resolve_right hn
      by_contra! hlt
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) h
      omega
    have h : t = u := le_antisymm
      (dir t u ht (by rw [show t*Q-u*Q=x-y by omega]; exact Nat.dvd_sub hx hy))
      (dir u t hu (by rw [show u*Q-t*Q=y-x by omega]; exact Nat.dvd_sub hy hx))
    subst u
    exact ⟨rfl,by omega⟩

  have value_of_slide (hs : SlideLaw) :
      ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ, ∃ B : ℕ, ∀ N ≥ B,
        A*(p-1)*((used N).filter fun v => v.Coprime d).card ≤
          A*p*((used N).filter fun v => v.Coprime (d*p)).card + N := by
    intro d p hd hp hpd A
    obtain ⟨Q,B,_,hdq,hn,hq⟩ := hs d p hd hp hpd (2*A*p)
    refine ⟨B + 2*A*p*(p*Q),?_⟩
    intro N hN
    let C := (used N).filter fun x => x.Coprime d
    let H := (used N).filter fun x => x.Coprime (d*p)
    let G (t : ℕ) := C.filter fun x => p ∣ x ∧ p*Q < x ∧ x - t*Q ∈ used N
    have hsum : (∑ t ∈ Ico 1 p, (G t).card) ≤ H.card := by
      rw [← card_sigma]
      apply card_le_card_of_injOn (fun y => y.2 - y.1*Q)
      · rintro ⟨t,x⟩ hx
        obtain ⟨ht,hx⟩ := mem_sigma.mp hx
        obtain ⟨hc,hv,hl,hu⟩ := mem_filter.mp hx
        obtain ⟨ht,htp⟩ := mem_Ico.mp ht
        exact mem_filter.mpr ⟨hu,shift_good hp hdq hn ht htp (mem_filter.mp hc).2 hv hl⟩
      · rintro ⟨t,x⟩ hx ⟨u,y⟩ hy he
        obtain ⟨ht,hx⟩ := mem_sigma.mp hx
        obtain ⟨hu,hy⟩ := mem_sigma.mp hy
        obtain ⟨_,hx,hl,_⟩ := mem_filter.mp hx
        obtain ⟨_,hy,hr,_⟩ := mem_filter.mp hy
        obtain ⟨rfl,rfl⟩ := shift_unique hp hn (mem_Ico.mp ht).2 (mem_Ico.mp hu).2 hx hy hl hr he
        rfl
    have one (t : ℕ) (ht : t ∈ Ico 1 p) :
        A*p*C.card ≤ A*p*H.card + A*p*(G t).card + N := by
      have sub : C ⊆ H ∪ G t ∪ slides p Q t N ∪ Icc 1 (p*Q) := by
        intro x hx
        obtain ⟨hu,hc⟩ := mem_filter.mp hx
        rcases le_or_gt x (p*Q) with hl|hl
        · exact mem_union_right _ (mem_Icc.mpr ⟨used_pos hu,hl⟩)
        apply mem_union_left
        by_cases hv : p ∣ x
        · by_cases hy : x - t*Q ∈ used N
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hv,hl,hy⟩))
          exact mem_union_right _ (mem_filter.mpr ⟨hu,hv,hl,hy⟩)
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨hu,Nat.coprime_mul_iff_right.mpr ⟨hc,(hp.coprime_iff_not_dvd.mpr hv).symm⟩⟩))
      have hcard := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right
        ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
      have hsmall : (Icc 1 (p*Q)).card = p*Q := by simp
      rw [hsmall] at hcard
      have hm := hq N (by omega) t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
      linarith only [hN,hm,Nat.mul_le_mul_left (A*p) hcard,Nat.zero_le B]
    have h := sum_le_sum one
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,sum_const,
      Nat.card_Ico,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
    change A*(p-1)*C.card ≤ A*p*H.card + N
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    have hpc : (p-1) * (A*p*H.card) + A*p*H.card = p * (A*p*H.card) := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
    rw [← mul_sum] at h
    linarith only [h,hpc,Nat.mul_le_mul_left (A*p) hsum,Nat.mul_le_mul_right N (Nat.sub_le p 1)]

  /- On a clean triple, use the member that shares a factor with the output.
  When the old triple already has an edge, use the output itself. -/

  have pivot_aux (n : ℕ) : ∃ j, Pivot (n+3) j := by
    have h := window n
    unfold quad tri at h
    have slots (k : ℕ) (hk : k < n+3) (hl : n+3 ≤ k+3) : k=n ∨ k=n+1 ∨ k=n+2 := by omega
    by_cases ha : edge (val n) (val (n+3)) = 1
    · refine ⟨n,le_of_lt (by omega),le_rfl,?_,?_⟩
      · intro k hk hl he
        rcases slots k hk hl with rfl|rfl|rfl <;> omega
      intro k hk hl he
      apply edge_cop (pos k)
      rw [sym_edge]
      rcases slots k hk hl with rfl|rfl|rfl <;> omega
    by_cases hb : edge (val (n+1)) (val (n+3)) = 1
    · refine ⟨n+1,by omega,by omega,?_,?_⟩
      · intro k hk hl he
        rcases slots k hk hl with rfl|rfl|rfl <;> omega
      intro k hk hl he
      apply edge_cop (pos k)
      rcases slots k hk hl with rfl|rfl|rfl
      · omega
      · omega
      rw [sym_edge];omega
    by_cases hc : edge (val (n+2)) (val (n+3)) = 1
    · refine ⟨n+2,by omega,by omega,?_,?_⟩
      · intro k hk hl he
        rcases slots k hk hl with rfl|rfl|rfl <;> omega
      intro k hk hl he
      apply edge_cop (pos k)
      rcases slots k hk hl with rfl|rfl|rfl <;> omega
    refine ⟨n+3,by omega,by omega,?_,fun k _ _ he => edge_cop (pos k) he⟩
    intro k hk hl he
    rcases slots k hk hl with rfl|rfl|rfl <;> omega

  have has_pivot {i : ℕ} (h : 3 ≤ i) : ∃ j, Pivot i j := by
    simpa only [Nat.sub_add_cancel h] using pivot_aux (i-3)

  have picked {K Y N : ℕ} (I : Finset ℕ) (h : ∀ i ∈ I, Normal K Y N i) :
      ∃ S : Finset ℕ, S ⊆ Icc 1 (K*N) ∧ I.card ≤ 4*S.card ∧
        ∀ v ∈ S, ∃ i ∈ I, ∃ j, Pivot i j ∧ v = val j := by
    classical
    choose! f hf using fun i (hi : i ∈ I) => has_pivot (h i hi).1
    let S := I.image f
    refine ⟨S.image val,?_,?_,?_⟩
    · intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨pos _,((h i hi).2.2 _ (hf i hi).1 (hf i hi).2.1).1⟩
    · rw [card_image_of_injective _ val_inj]
      have hs : I ⊆ S.biUnion (fun j => Icc j (j+3)) := by
        intro i hi
        exact mem_biUnion.mpr ⟨f i,mem_image_of_mem _ hi,
          mem_Icc.mpr ⟨(hf i hi).1,(hf i hi).2.1⟩⟩
      refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
      simp [Nat.card_Icc,mul_comm,Nat.add_assoc]
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨i,hi,f i,hf i hi,rfl⟩

  have obstruct {i j r y N : ℕ} (hi : 3 ≤ i) (hiN : i < N) (hp : Pivot i j)
      (hr : r.Prime) (hrj : r ∣ val j) (hry : r ∣ y)
      (hy : 0 < y) (hyx : y < val i) (hnu : y ∉ used N) :
      ∃ k, k < i ∧ i ≤ k+3 ∧ edge (val k) (val i) = 0 ∧ ¬ (val k).Coprime y := by
    by_contra! h
    have ha (k : ℕ) (hk : k < i) (hl : i ≤ k+3) : edge (val k) y = edge (val k) (val i) := by
      by_cases hz : edge (val k) (val i) = 0
      · exact (cop_edge (h k hk hl hz)).trans hz.symm
      have he := edge_bound (val k) (val i)
      have he' : edge (val k) (val i) = 1 := by omega
      have hj := hp.2.2.1 _ hk hl he'
      exact (common_edge hr.one_lt (by rw [hj];exact hrj) hry (pos k)).trans he'.symm
    apply hnu
    have he := Nat.sub_add_cancel hi
    apply force (n:=i-3) (by omega) hy (by rwa [he])
    have hw := window (i-3)
    rw [he] at hw
    unfold quad at hw ⊢
    rw [ha _ (by omega) (by omega),ha (i-3+1) (by omega) (by omega),
      ha (i-3+2) (by omega) (by omega)]
    exact hw

  have slide_split {p Q t N A : ℕ} (hq : 0 < Q) (ha : 0 < A) (ht : t < p)
      (bad : Finset ℕ) (hbad : (2*A)*bad.card ≤ N) (hN : 8*A*Q ≤ N)
      (hbig : N < A*(slides p Q t N).card) :
      ∃ b : ℕ, ∃ I T : Finset ℕ, N ≤ 8*A*Q*I.card ∧ N ≤ 8*A*Q*T.card ∧
        (∀ i ∈ I, i < N ∧ i ∉ bad ∧ val i % Q = b) ∧
        (∀ u ∈ T, 1 ≤ u ∧ u ∉ used N ∧ u % Q = b ∧
          (∃ x ∈ slides p Q t N, u = x-t*Q)) ∧
        (∀ i ∈ I, ∀ u ∈ T, u < val i) := by
    let S := slides p Q t N \ bad.image val
    have hsize : N < 2*A*S.card := by
      have h : (slides p Q t N).card ≤ S.card + bad.card :=
        card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
      linarith only [hbig, hbad, Nat.mul_le_mul_left A h]
    obtain ⟨b, _, hmax⟩ := exists_max_image (range Q)
      (fun r => (S.filter fun x => x % Q = r).card) ⟨0, mem_range.mpr hq⟩
    let D := S.filter fun x => x % Q = b
    have hD : S.card ≤ Q * D.card := calc
      S.card = ∑ r ∈ range Q, (S.filter fun x => x % Q = r).card := by
        rw [sum_card_fiberwise_eq_card_filter S (range Q) (fun x => x % Q),
          filter_true_of_mem (fun x _ => mem_range.mpr (Nat.mod_lt x hq))]
      _ ≤ ∑ _ ∈ range Q, D.card := sum_le_sum fun r hr => hmax r hr
      _ = Q * D.card := by simp
    have haux : N < 2*A*Q*D.card :=
      (hsize.trans_le (Nat.mul_le_mul_left (2*A) hD)).trans_eq (by ring)
    have hd : 2 ≤ D.card := by
      by_contra! h
      linarith only [haux, hN, Nat.mul_pos ha hq,
        Nat.mul_le_mul_left (2*A*Q) (show D.card ≤ 1 by omega)]
    let j : Fin D.card := ⟨D.card / 2, by omega⟩
    have hlarge : N ≤ 8*A*Q*j.val := by
      have hm : D.card ≤ 4*j.val := by dsimp [j]; omega
      exact haux.le.trans ((Nat.mul_le_mul_left (2*A*Q) hm).trans_eq (by ring))
    -- Enumerate the class in increasing value order, then recover its indices.
    let e := D.orderEmbOfFin rfl
    have hem (i : Fin D.card) :
        (e i ∈ slides p Q t N ∧ e i ∉ bad.image val) ∧ e i % Q = b := by
      have h : e i ∈ D := D.orderEmbOfFin_mem rfl i
      exact ⟨mem_sdiff.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    have he (i : Fin D.card) : ∃ k < N, val k = e i :=
      used_iff.mp (mem_filter.mp (hem i).1.1).1
    choose f hf hv using he
    have hinj : Function.Injective f := by
      intro i k h
      exact e.injective (by rw [← hv i, ← hv k, h])
    let g := fun i => e i - t*Q
    have hlt (i : Fin D.card) : t*Q < e i :=
      (Nat.mul_le_mul_right Q ht.le).trans_lt (mem_filter.mp (hem i).1.1).2.2.1
    have ginj : Function.Injective g := by
      intro i k h
      apply e.injective
      have hi := hlt i
      have hk := hlt k
      dsimp [g] at h
      omega
    refine ⟨b, (Ici j).image f, (Iio j).image g, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hinj, Fin.card_Ici]
      exact hlarge.trans (Nat.mul_le_mul_left _ (by dsimp [j]; omega))
    · rwa [card_image_of_injective _ ginj, Fin.card_Iio]
    · intro k hk
      obtain ⟨i, _, rfl⟩ := mem_image.mp hk
      exact ⟨hf i, fun h => (hem i).1.2 (mem_image.mpr ⟨f i, h, hv i⟩),
        by rw [hv i]; exact (hem i).2⟩
    · intro u hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      refine ⟨Nat.sub_pos_of_lt (hlt i), (mem_filter.mp (hem i).1.1).2.2.2, ?_,
        e i, (hem i).1.1, rfl⟩
      have h := congrArg (fun x => x % Q) (Nat.sub_add_cancel (hlt i).le)
      simpa [Nat.add_mod, g] using h.trans (hem i).2
    · intro k hk u hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hu
      rw [hv i]
      exact (Nat.sub_le _ _).trans_lt
        (e.strictMono ((mem_Iio.mp hl).trans_le (mem_Ici.mp hi)))

  have modulus_exists {d L p : ℕ} (hd : 0 < d) (hl : d ≤ L) (hp : p.Prime)
      (hpd : ¬ p ∣ d) : ∃ Q : ℕ, d ∣ Q ∧ Modulus L p Q := by
    let P := (Nat.primesLE L).erase p
    let B := ∏ q ∈ P, q
    have spec (r : ℕ) (hr : r.Prime) (h : r ∣ B) : r ≤ L ∧ r ≠ p := by
      obtain ⟨q,hq,hg⟩ := (hr.prime.dvd_finsetProd_iff (S:=P) (fun q => q)).mp h
      obtain ⟨hn,hq⟩ := mem_erase.mp hq
      obtain ⟨hx,hy⟩ := Nat.mem_primesLE.mp hq
      have he := (Nat.prime_dvd_prime_iff_eq hr hy).mp hg
      exact he.symm ▸ (show q ≤ L ∧ q ≠ p from ⟨hx,hn⟩)
    refine ⟨d*B,dvd_mul_right ..,⟨Nat.mul_pos hd ?_,?_,?_,?_⟩⟩
    · exact prod_pos fun q hq => (Nat.prime_of_mem_primesLE (mem_erase.mp hq).2).pos
    · exact hp.not_dvd_mul hpd (fun h => (spec p hp h).2 rfl)
    · intro q hq hL hn
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q)
        (show q ∈ P from mem_erase.mpr ⟨hn,Nat.mem_primesLE.mpr ⟨hL,hq⟩⟩)) _
    intro q hq hL
    exact hq.not_dvd_mul (fun h => hL.not_ge ((Nat.le_of_dvd hd h).trans hl))
      (fun h => hL.not_ge (spec q hq h).1)

  have shifted_free {p Q t x N : ℕ} (hp : p.Prime) (hn : ¬ p ∣ Q)
      (ht : 1 ≤ t) (htp : t < p) (hx : x ∈ slides p Q t N) : ¬ p ∣ x-t*Q := by
    obtain ⟨_,hd,hl,_⟩ := mem_filter.mp hx
    rw [Nat.dvd_sub_iff_right ((Nat.mul_le_mul_right Q htp.le).trans hl.le) hd]
    exact hp.not_dvd_mul (fun h => htp.not_ge (Nat.le_of_dvd ht h)) hn

  /- A common factor of the putative smaller output and one of the
  coprime old entries must be large and distinct from the pivot factor. -/

  have large_obstruction {L p Q i j r y N : ℕ} (hq : Modulus L p Q)
      (hi : 3 ≤ i) (hiN : i < N) (hj : Pivot i j)
      (hr : r.Prime) (hrj : r ∣ val j) (hry : r ∣ y)
      (hy : 0 < y) (hyx : y < val i) (hnu : y ∉ used N)
      (he : y % Q = val i % Q) (hn : ¬p ∣ y) :
      ∃ k, k < i ∧ i ≤ k+3 ∧ ∃ q : ℕ, q.Prime ∧ L < q ∧
        q ∣ val k ∧ q ∣ y ∧ (Q*r).Coprime q := by
    obtain ⟨k,hk,hl,hz,hc⟩ := obstruct hi hiN hj hr hrj hry hy hyx hnu
    obtain ⟨q,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hqL : L < q := by
      by_contra! h
      have hne : q ≠ p := fun e => hn (e ▸ hd')
      have hh := (hq.2.2.1 q hp h hne).trans ((Nat.modEq_iff_dvd' hyx.le).mp he)
      have hx : q ∣ val i := (Nat.dvd_sub_iff_left hyx.le hd').mp hh
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hx (edge_cop (pos _) hz)
    refine ⟨k,hk,hl,q,hp,hqL,hd,hd',?_⟩
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    apply hp.not_dvd_mul (hq.2.2.2 _ hp hqL)
    exact fun hg => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd (hg.trans hrj) (hj.2.2.2 _ hk hl hz)

  have residue_loss {L p Q i j r N b K Y : ℕ} (hq : Modulus L p Q) (hl : 1 ≤ L)
      (hi : Normal K Y N i) (hj : Pivot i j) (hb : val i % Q = b)
      (hr : r.Prime) (hrL : L < r) (hrj : r ∣ val j) (T : Finset ℕ)
      (hs : ∀ u ∈ T, 0 < u ∧ u ∉ used N ∧ u % Q = b ∧ ¬ p ∣ u ∧ u < val i) :
      ((T.filter fun u => r ∣ u).card:ℝ) ≤
        3 * (((K*N:ℕ):ℝ) / ((Q:ℝ)*r) * ((Y:ℝ) / √L) + 2*√((K*N:ℕ):ℝ)) := by
    let D := Ico (i-3) i
    let W := T.filter fun u => r ∣ u
    let G (k : ℕ) := W.filter fun u => ∃ q : ℕ, q.Prime ∧ L < q ∧
       q ∣ val k ∧ q ∣ u ∧ (Q*r).Coprime q
    have hsub : W ⊆ D.biUnion G := by
      intro u hu
      obtain ⟨hut,hur⟩ := mem_filter.mp hu
      obtain ⟨hu1,nu,he,hn,hu2⟩ := hs u hut
      obtain ⟨k,hk,hl',hg⟩ := large_obstruction hq hi.1 hi.2.1 hj hr hrj hur
        hu1 hu2 nu (he.trans hb.symm) hn
      exact mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨by omega,hk⟩,mem_filter.mpr ⟨hu,hg⟩⟩
    have hqr := (hr.coprime_iff_not_dvd.mpr (hq.2.2.2 _ hr hrL)).symm
    have bound (k : ℕ) (hk : k ∈ D) :
        ((G k).card:ℝ) ≤ ((K*N:ℕ):ℝ)/((Q:ℝ)*r) * ((Y:ℝ)/√L) + 2*√((K*N:ℕ):ℝ) := by
      obtain ⟨h1,h2⟩ := mem_Ico.mp hk
      obtain ⟨hx,hy⟩ := hi.2.2 k h2.le (by omega)
      refine (residue_block (X:=K*N) (b:=b) hq.1 hr.pos (pos k) hqr L hl (G k) ?_).trans ?_
      · intro u hu
        obtain ⟨hw,hg⟩ := mem_filter.mp hu
        obtain ⟨ht,hd⟩ := mem_filter.mp hw
        obtain ⟨h0,_,hm,_,hu'⟩ := hs u ht
        exact ⟨h0,hu'.le.trans (hi.2.2 _ le_rfl (by omega)).1,hm,hd,hg⟩
      gcongr
    have he : D.card = 3 := by rw [show D = Ico (i-3) i by rfl,Nat.card_Ico];have := hi.1;omega
    have hu : W.card ≤ ∑ k ∈ D, (G k).card := (card_le_card hsub).trans card_biUnion_le
    refine (Nat.cast_le (α:=ℝ) |>.mpr hu).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum bound).trans ?_
    rw [sum_const,nsmul_eq_mul,he]
    simp

  have no_collision {L A K Q r R N Y c : ℕ} (hq : 1 ≤ Q) (hr : 1 ≤ r)
      (hrR : r ≤ R) (hL : (2048*A*K*Y)^2 ≤ L) (hl : 1 ≤ L)
      (hN : (4096*A*Q*R)^2*K < N) (hc : N ≤ 4*(32*A*Q)*r*c)
      (hloss : (c:ℝ) ≤ 3 * (((K*N:ℕ):ℝ) / ((Q:ℝ)*r) * ((Y:ℝ) / √L) +
        2*√((K*N:ℕ):ℝ))) : False := by
    have hl' : (0:ℝ) < L := by exact_mod_cast hl
    have hq' : (0:ℝ) < Q := by exact_mod_cast hq
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hn' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hm : (2048:ℝ)*A*K*Y ≤ √L := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      exact_mod_cast hL
    have ht : (4096:ℝ)*A*Q*r*√((K:ℝ)*N) ≤ N := by
      have ht0 : ((4096:ℝ)*A*Q*r)^2*K ≤ N := by
        exact_mod_cast (show (4096*A*Q*r)^2*K ≤ N from le_trans (by gcongr) hN.le)
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right ht0 hn'.le]
    have hb : (2048:ℝ)*A*K*Y / √L ≤ 1 := (div_le_one (by positivity)).mpr hm
    have he : (N:ℝ) ≤ 4*(32*(A:ℝ)*Q)*r*c := by exact_mod_cast hc
    rw [Nat.cast_mul] at hloss
    have hf := he.trans (mul_le_mul_of_nonneg_left hloss (by positivity))
    have hg : (4:ℝ)*(32*A*Q)*r*(3*((K*N:ℝ)/((Q:ℝ)*r)*(Y/√L)+2*√(K*N:ℝ))) =
        (384:ℝ)*A*K*Y/√L*N + 768*A*Q*r*√(K*N:ℝ) := by
      field_simp
      ring
    rw [hg] at hf
    rw [div_eq_mul_inv] at hb hf
    linarith only [hf,mul_le_mul_of_nonneg_right hb hn'.le,ht,hn']

  /- On bounded prefixes, a positive proportion of failed residue shifts
  would yield a shared large prime and too many blocked smaller choices. -/

  have slides_of_tight (s : Tight) : SlideLaw := by
    intro d p hd hp hpd A
    by_cases ha : A = 0
    · exact ⟨d,0,hd,dvd_refl _,hpd,by simp [ha]⟩
    have hap := Nat.pos_of_ne_zero ha
    obtain ⟨K,Y,B,hK,hY,hB⟩ := outliers_small s (2*A)
    let L := d+(2048*A*K*Y)^2
    have hdL : d ≤ L := Nat.le_add_right .. 
    have hl : 1 ≤ L := Nat.le_trans hd hdL
    obtain ⟨Q,hqd,hq⟩ := modulus_exists hd hdL hp hpd
    have hQ : 0 < Q := hq.1
    have hu : 1 ≤ 32*A*Q := by exact Nat.mul_pos (Nat.mul_pos (by decide) hap) hQ
    obtain ⟨R,N₀,join⟩ := bridge K (32*A*Q) L hK hu
    refine ⟨Q,B+N₀+8*A*Q+(4096*A*Q*R)^2*K+1,hQ,hqd,hq.2.1,?_⟩
    intro N hn t ht htp
    by_contra! hbig
    obtain ⟨b,I,T,hI,hT,hi,hy,hxy⟩ := slide_split hQ hap htp
      (outliers K Y N) (hB N (by omega)) (by omega) hbig
    have hnormal (i : ℕ) (h : i ∈ I) : Normal K Y N i :=
      normal_of (hi i h).1 (hi i h).2.1
    obtain ⟨S,hS,hc,hsel⟩ := picked I hnormal
    have hsub : T ⊆ Icc 1 (K*N) := by
      have hi0 : 0 < I.card := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hI
        omega
      obtain ⟨i,hii⟩ := card_pos.mp hi0
      exact fun y hu => mem_Icc.mpr ⟨(hy y hu).1,
        (hxy i hii y hu).le.trans ((hnormal i hii).2.2 _ le_rfl (by omega)).1⟩
    have hs : N ≤ 32*A*Q*S.card := calc
      N ≤ 8*A*Q*I.card := hI
      _ ≤ 8*A*Q*(4*S.card) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
    have hs' : N ≤ 32*A*Q*T.card := hT.trans (by gcongr;decide)
    obtain ⟨r,hr,hrL,hrR,⟨v,hv,hrv⟩,hcount⟩ := join N (by omega) S T hS hsub hs hs'
    obtain ⟨i,hii,j,hj,rfl⟩ := hsel v hv
    refine no_collision (Y:=Y) (K:=K) hQ hr.pos hrR (by unfold L;omega) hl (by omega) hcount ?_
    apply residue_loss hq hl (hnormal i hii) hj (hi i hii).2.2 hr hrL hrv
    intro u hu'
    obtain ⟨h1,nu,he,x,hx,rfl⟩ := hy u hu'
    exact ⟨h1,nu,he,shifted_free hp hq.2.1 ht htp hx,hxy i hii _ hu'⟩

  have law : ValueLaw := value_of_slide (slides_of_tight tight)

  exact ⟨@normal_of, @outliers_small, @shift_unique, @slides_of_tight, @law⟩

/- Unconditional coverage, including every support of size two except possibly the pair 2, 3. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem supportCoverage :
    let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
    let val (n:ℕ) := a (n+1)
    let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
    (∀ {m : ℕ} (_h : m < 2*m.totient), ∃ i, val i = m) ∧
    (∀ {m p d : ℕ} (_hm : 0 < m) (_hp : p.Prime)
        (_hd : 0 < d) (_hf : 4*d < 5*d.totient)
        (_h : ∀ i, edge (val i) m ≤ edge (val i) p + edge (val i) d), ∃ i, val i = m) ∧
    (∀ {m p q : ℕ} (_hm : 0 < m) (_hp : p.Prime) (_hq : q.Prime)
        (_h5 : 5 ≤ q) (_hs : Supports m (p*q)), ∃ i, val i = m) ∧
    (∀ (K A : ℕ) (_hk : 1 ≤ K) (_ha : 1 ≤ A), ∃ L N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ, S ⊆ Icc 1 (K*N) →
          (∀ v ∈ S, ∀ p : ℕ, p.Prime → p ≤ L → ¬p ∣ v) → A*S.card < N) ∧
    (∀ {m p : ℕ} (_hm : 0 < m) (_hp : p.Prime) (_hs : Supports m p), ∃ i, val i = m) := by
  intro edge val Supports

  let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
  let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let Ban (M : ℕ) : Prop := 0 < M ∧ ∀ i, ¬ M ∣ val i
  let used (N : ℕ) := (range N).image val
  let mask (n : ℕ) := val n * val (n+1) * val (n+2)
  let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
  let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
  let Small (n M : ℕ) := ∃ r, 0 < r ∧ r ≤ M ∧ Fits n r
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
  let spikes (X t : ℕ) := (Icc 1 X).filter fun v => (t:ℝ) < J v ^ 6
  let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
  let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
  let Tight : Prop := ∀ A : ℕ, ∃ K B : ℕ, 1 ≤ K ∧ ∀ N ≥ B, A*(excess K N).card ≤ N
  let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
  let Normal (K Y N i : ℕ) : Prop :=
    3 ≤ i ∧ i < N ∧ ∀ j, j ≤ i → i ≤ j+3 → val j ≤ K*N ∧ J (val j) ≤ Y
  let slides (p Q t N : ℕ) :=
    (used N).filter fun x => p ∣ x ∧ p*Q < x ∧ x - t*Q ∉ used N
  let SlideLaw : Prop :=
    ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ,
      ∃ Q B : ℕ, 0 < Q ∧ d ∣ Q ∧ ¬ p ∣ Q ∧ ∀ N ≥ B, ∀ t : ℕ,
        1 ≤ t → t < p → A*(slides p Q t N).card ≤ N
  let hits (m N : ℕ) :=
    (range N).filter fun i => edge (val i) m = 1
  let emptyStarts (m N : ℕ) :=
    (range N).filter fun i =>
      edge (val i) m + edge (val (i+1)) m + edge (val (i+2)) m = 0
  let emptyBit (m i : ℕ) : ℕ :=
    if edge (val i) m + edge (val (i+1)) m + edge (val (i+2)) m = 0 then 1 else 0
  let census (d N : ℕ) :=
    ((used N).filter fun v => v.Coprime d).card
  let ValueLaw : Prop :=
    ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ, ∃ B : ℕ, ∀ N ≥ B,
      A*(p-1)*census d N ≤ A*p*census (d*p) N + N

  obtain ⟨bridge, _⟩ :
      (∀ (K A L : ℕ) (_hK : 1 ≤ K) (_hA : 1 ≤ A), ∃ R N₀ : ℕ, ∀ N ≥ N₀, ∀ S T : Finset ℕ,
            S ⊆ Icc 1 (K*N) → T ⊆ Icc 1 (K*N) → N ≤ A*S.card → N ≤ A*T.card →
            ∃ r : ℕ, r.Prime ∧ L < r ∧ r ≤ R ∧ (∃ v ∈ S, r ∣ v) ∧
              N ≤ 4*A*r*(T.filter fun u => r ∣ u).card) ∧
      (∀ {t N : ℕ} (_ht : 2 ≤ t) (_hn : 1 ≤ N) (D U : Finset ℕ)
          (_hd : ∀ r ∈ D, Nat.Prime r) (_hu : U.card ≤ N)
          (_h : ∀ r ∈ D, t^12*N ≤ 2*r*(U.filter fun v => 1 ≤ v ∧ v ≤ t^18*N ∧ r ∣ v).card), (t:ℝ)^12 * (∑ r ∈ D, 1 / (r:ℝ)) ≤ 4) := largeFactors

  obtain ⟨sym_edge, edge_bound, cop_edge, edge_cop, prime_edge, initial, pos, val_inj, window, selection, eventually_large, _, used_card, _, _, _, _, no_missing_window, support_edge, eventually_no_support, eventually_free, _, factors, fits_scale, clash_le, _, hit_fits, _, _, _, _, _⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  obtain ⟨_, _, _, _, _, _, tight⟩ :
      (∀ {n t : ℕ} (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), J (mask n)^2 ≤ (t:ℝ)) ∧
      (∀ {n M t N : ℕ} (_hn : n+3 < N) (_hs : Small n M)
          (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), val (n+3) ≤ M*(t*N+1)) ∧
      (∀ (D : Finset ℕ) (r : ℕ), (touched D r).card ≤ r * D.card) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X t : ℕ, t^4*(spikes X t).card ≤ C*X) ∧
      (∀ (K t N : ℕ), (hot K t N).card ≤ (excess K N).card + (spikes (K*N) t).card) ∧
      (∀ {N C : ℕ} (_hn : 1 ≤ N) (_hc : ∀ X u, u^4*(spikes X u).card ≤ C*X)
          (t : ℕ) (_ht : 12^9 ≤ t), t*(excess (t^18) N).card ≤ 2*(6*C+20)*N) ∧
      (Tight) := tailBound

  obtain ⟨_, _, _, _, law⟩ :
      (∀ {K Y N i : ℕ} (_hi : i < N) (_ho : i ∉ outliers K Y N), Normal K Y N i) ∧
      (∀ (_s : Tight) (A : ℕ), ∃ K Y B : ℕ, 1 ≤ K ∧ 1 ≤ Y ∧ ∀ N ≥ B, A*(outliers K Y N).card ≤ N) ∧
      (∀ {p Q t u x y : ℕ} (_hp : p.Prime) (_hn : ¬p ∣ Q)
          (_ht : t < p) (_hu : u < p) (_hx : p ∣ x) (_hy : p ∣ y)
          (_hl : p*Q < x) (_hr : p*Q < y) (_he : x - t*Q = y - u*Q), t = u ∧ x = y) ∧
      (∀ (_s : Tight), SlideLaw) ∧
      (ValueLaw) := shifting

  have rough {m : ℕ} (hm : Missing m) (L : ℕ) :
      ∃ B : ℕ, ∀ n ≥ B,
        edge (val n) m + edge (val (n+1)) m + edge (val (n+2)) m = 0 →
        ∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ val n := by
    obtain ⟨i,hi⟩ := eventually_free hm
    have hm1 : 1 < m := by
      have h := hm.2 0
      rw [initial.1] at h
      have := hm.1
      omega
    let k := (range i).sup val + 1
    have hk : 0 < k := Nat.succ_pos _
    have hb : Ban (m^k) := by
      refine ⟨pow_pos hm.1 _,fun j hd => ?_⟩
      rcases le_or_gt i j with h|h
      · exact hi j h ((dvd_pow_self m hk.ne').trans hd)
      have hj : val j < k := Nat.lt_succ_of_le (le_sup (mem_range.mpr h))
      have hm' : k < m^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hm1 k)
      exact (hj.trans hm').not_ge (Nat.le_of_dvd (pos _) hd)
    obtain ⟨B,hB⟩ := eventually_large (m + m^k*L)
    refine ⟨B,?_⟩
    intro n hn he p hp hL hd
    have hu := hB (n+3) (by omega)
    have hc : conflict n = 0 := by
      have h1 := clash_le n
      have h2 := no_missing_window hm n (by omega)
      unfold quad at h2
      unfold conflict at h1 ⊢
      omega
    have hcop : m.Coprime (mask n) := by
      unfold mask; rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      exact ⟨⟨(edge_cop (pos n) (by omega)).symm,(edge_cop (pos (n+1)) (by omega)).symm⟩,
        (edge_cop (pos (n+2)) (by omega)).symm⟩
    have hf := fits_scale (hit_fits hc hp ((factors hp).mpr (.inl hd))) (hcop.pow_left k)
    have hx := selection (Nat.mul_pos hb.1 hp.pos)
      (fun j _ h => hb.2 j (by rw [h]; exact dvd_mul_right ..)) hf
    exact hu.not_ge ((hx.trans (Nat.mul_le_mul_left _ hL)).trans (Nat.le_add_left _ _))

  have rough_sparse (K A : ℕ) (hk : 1 ≤ K) (ha : 1 ≤ A) :
      ∃ L N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ, S ⊆ Icc 1 (K*N) →
        (∀ v ∈ S, ∀ p : ℕ, p.Prime → p ≤ L → ¬p ∣ v) → A*S.card < N := by
    obtain ⟨L,N₀,h⟩ := bridge K A 0 hk ha
    refine ⟨L,N₀,?_⟩
    intro N hn S hs hu
    by_contra! hc
    obtain ⟨p,hp,_,hL,⟨v,hv,hd⟩,_⟩ := h N hn S S hs hs hc hc
    exact hu v hv p hp hL hd

  have hit_step (m N : ℕ) :
      (hits m (N+1)).card = (hits m N).card + edge (val N) m := by
    unfold hits; rw [range_add_one, filter_insert]
    by_cases he : edge (val N) m = 1
    · rw [if_pos he, card_insert_of_notMem (by simp), he]
    · have h := edge_bound (val N) m
      rw [if_neg he]
      omega

  have empty_step (m N : ℕ) :
      (emptyStarts m (N+1)).card = (emptyStarts m N).card + emptyBit m N := by
    unfold emptyStarts emptyBit; rw [range_add_one, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · simp

  /- Three consecutive triples cannot all have an edge. -/

  have clean_slot (n : ℕ) :
      conflict n = 0 ∨ conflict (n+1) = 0 ∨ conflict (n+2) = 0 := by
    have w := window n
    have z := window (n+1)
    norm_num only [quad, conflict, tri, Nat.add_assoc] at w z ⊢
    omega

  have clean_hits {m i : ℕ} (hm : Missing m) (hl : m < val (i+3))
      (hc : conflict i = 0) :
      2 ≤ edge (val i) m + edge (val (i+1)) m + edge (val (i+2)) m + 2*emptyBit m i := by
    have h := no_missing_window hm i hl
    unfold conflict at hc
    unfold quad at h
    unfold emptyBit
    split <;> omega

  /- Scan backwards in blocks of two. A final pair of misses requires two
  earlier hits, or an empty triple whose start belongs to this block of four. -/

  have two_hits {m : ℕ} (hm : Missing m) :
      ∃ B : ℕ, ∀ N : ℕ, N ≤ 2*(hits m N).card + 5*(emptyStarts m N).card + B := by
    obtain ⟨A,hA⟩ := eventually_large m
    refine ⟨A+4, ?_⟩
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases h : N ≤ A+4
      · omega
      obtain ⟨n,rfl⟩ : ∃ n, N = n+4 := ⟨N-4,by omega⟩
      have hh2 := hit_step m (n+2)
      have hh3 := hit_step m (n+3)
      have he2 := empty_step m (n+2)
      have he3 := empty_step m (n+3)
      by_cases hb : 1 ≤ edge (val (n+2)) m + edge (val (n+3)) m
      · have := ih (n+2) (by omega)
        norm_num only [Nat.add_assoc] at *; omega
      have hh0 := hit_step m n
      have hh1 := hit_step m (n+1)
      have he0 := empty_step m n
      have he1 := empty_step m (n+1)
      have hn := ih n (by omega)
      rcases clean_slot n with c | c | c
      · have := clean_hits hm (hA _ (by omega)) c
        norm_num only [Nat.add_assoc] at *; omega
      · have := clean_hits hm (hA _ (by omega)) c
        have := edge_bound (val (n+1)) m
        norm_num only [Nat.add_assoc] at *; omega
      · have := clean_hits hm (hA _ (by omega)) c
        have := edge_bound (val (n+4)) m
        norm_num only [Nat.add_assoc] at *; omega

  have clean_prime {p i : ℕ} (hp : p.Prime) (hc : conflict i = 0) :
      edge (val i) p + edge (val (i+1)) p + edge (val (i+2)) p ≤ 1 := by
    by_cases h : p ∣ mask i
    · have hf := hit_fits hc hp h
      unfold Fits quad at hf
      omega
    · rw [factors hp] at h
      push Not at h
      rw [sym_edge (val i), sym_edge (val (i+1)), sym_edge (val (i+2))]
      simp [prime_edge _ _ hp, h.1, h.2.1, h.2.2]

  have one_hit {m p d : ℕ} (hm : Missing m) (hp : p.Prime)
      (hd : ∀ i, edge (val i) m ≤ edge (val i) p + edge (val i) d) :
      ∃ B : ℕ, ∀ N : ℕ, N ≤ 5*(hits d N).card + 5*(emptyStarts m N).card + B := by
    obtain ⟨A,hA⟩ := eventually_large m
    have block (i : ℕ) (hi : A ≤ i) (hc : conflict i = 0) :
        1 ≤ edge (val i) d + edge (val (i+1)) d + edge (val (i+2)) d + emptyBit m i := by
      have he := clean_hits hm (hA _ (by omega)) hc
      have ht := clean_prime hp hc
      have h0 := hd i
      have h1 := hd (i+1)
      have h2 := hd (i+2)
      omega
    refine ⟨A+5, ?_⟩
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases h : N ≤ A+5
      · omega
      obtain ⟨n,rfl⟩ : ∃ n, N = n+5 := ⟨N-5,by omega⟩
      have hn := ih n (by omega)
      have hh0 := hit_step d n
      have hh1 := hit_step d (n+1)
      have hh2 := hit_step d (n+2)
      have hh3 := hit_step d (n+3)
      have hh4 := hit_step d (n+4)
      have he0 := empty_step m n
      have he1 := empty_step m (n+1)
      have he2 := empty_step m (n+2)
      have he3 := empty_step m (n+3)
      have he4 := empty_step m (n+4)
      rcases clean_slot n with c | c | c
      · have := block _ (by omega) c
        norm_num only [Nat.add_assoc] at *; omega
      · have := block _ (by omega) c
        norm_num only [Nat.add_assoc] at *; omega
      · have := block _ (by omega) c
        norm_num only [Nat.add_assoc] at *; omega

  have census_hits (d N : ℕ) : census d N + (hits d N).card = N := by
    have he : hits d N = (range N).filter (fun i => ¬ (val i).Coprime d) := by
      unfold hits
      apply filter_congr
      intro i _
      constructor
      · intro h hc
        rw [cop_edge hc] at h
        contradiction
      · intro h
        have h0 : edge (val i) d ≠ 0 := fun e => h (edge_cop (pos i) e)
        have := edge_bound (val i) d
        omega
    unfold census used; rw [filter_image, card_image_of_injective _ val_inj, he,
      card_filter_add_card_filter_not, card_range]

  /- Each new prime uses two estimates, both scaled by two so their combined
  error is at most N after division. Repeated factors leave the count unchanged. -/

  have density (law : ValueLaw) (d : ℕ) (hd : 0 < d) (A : ℕ) :
      ∃ B : ℕ, ∀ N ≥ B, A*d.totient*N ≤ A*d*census d N + N := by
    induction d using Nat.strong_induction_on generalizing A with
    | h n ih =>
      by_cases hn : n = 1
      · subst n
        exact ⟨0,fun N _ => by simp [census, used_card]⟩
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn
      obtain ⟨d,rfl⟩ := hpn
      have hpos : 0 < d := Nat.pos_of_mul_pos_left hd
      have hlt : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      by_cases hpd : p ∣ d
      · obtain ⟨B,hB⟩ := ih d hlt hpos (A*p)
        refine ⟨B,fun N hN => ?_⟩
        have he : census (p*d) N = census d N := by
          unfold census
          congr 1
          apply filter_congr
          intro v _
          rw [Nat.coprime_mul_iff_right]
          exact ⟨And.right,fun hv => ⟨hv.coprime_dvd_right hpd,hv⟩⟩
        rw [he, Nat.totient_mul_of_prime_of_dvd hp hpd]
        simpa only [mul_assoc] using hB N hN
      · obtain ⟨B,hB⟩ := ih d hlt hpos (2*A*(p-1))
        obtain ⟨C,hC⟩ := law d p hpos hp hpd (2*A*d)
        refine ⟨max B C,fun N hN => ?_⟩
        obtain ⟨hb,hc⟩ := max_le_iff.mp hN
        rw [mul_comm p d, Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hpd).symm,
          Nat.totient_prime hp]
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        calc
          _ = 2*A*(p-1)*d.totient*N := by ring
          _ ≤ 2*A*(p-1)*d*census d N + N := hB N hb
          _ = 2*A*d*(p-1)*census d N + N := by ring
          _ ≤ 2*A*d*p*census (d*p) N + N + N := Nat.add_le_add_right (hC N hc) N
          _ = _ := by ring

  /- Beyond a fixed prefix, the first term of each empty triple is either
  in the upper tail or belongs to the sparse set of rough integers. -/

  have empty_rare {m : ℕ} (hm : Missing m) (A : ℕ) :
      ∃ B : ℕ, ∀ N ≥ B, A*(emptyStarts m N).card ≤ N := by
    obtain ⟨K,T,hK,hT⟩ := tight (3*A+1)
    obtain ⟨L,U,hU⟩ := rough_sparse K (3*A+1) hK (by omega)
    obtain ⟨V,hV⟩ := rough hm L
    refine ⟨T+U+(3*A+1)*V, ?_⟩
    intro N hN
    let S := (emptyStarts m N).filter fun i => V ≤ i ∧ val i ≤ K*N
    have hs : S.image val ⊆ Icc 1 (K*N) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_Icc.mpr ⟨pos _, (mem_filter.mp hi).2.2⟩
    have hr : (3*A+1)*(S.image val).card < N := by
      apply hU N (by omega) _ hs
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      obtain ⟨he,hi,_⟩ := mem_filter.mp hi
      exact hV i hi (mem_filter.mp he).2
    rw [card_image_of_injective _ val_inj] at hr
    have hc : emptyStarts m N ⊆ (range V ∪ excess K N) ∪ S := by
      intro i hi
      by_cases h0 : i < V
      · exact mem_union_left _ (mem_union_left _ (mem_range.mpr h0))
      by_cases h1 : K*N < val i
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,h1⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hi,le_of_not_gt h0,le_of_not_gt h1⟩)
    have he : (emptyStarts m N).card ≤ V + (excess K N).card + S.card := by
      rw [← card_range V]
      exact (card_le_card hc).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    calc
      _ = 3*A*(emptyStarts m N).card := by rw [Nat.mul_assoc]
      _ ≤ (3*A+1)*(V+(excess K N).card+S.card) := Nat.mul_le_mul (by omega) he
      _ ≤ N+N+N := by
        rw [Nat.mul_add, Nat.mul_add]
        exact Nat.add_le_add (Nat.add_le_add (by omega) (hT N (by omega))) hr.le
      _ = 3*N := by omega

  /- A covering bound with k+1 copies of the hits forces the corresponding
  totient inequality. An integral violation gives a gap of at least one. -/

  have totient_cover {m d : ℕ} (hm : Missing m) (law : ValueLaw)
      (hd : 0 < d) (k : ℕ)
      (h : ∃ B : ℕ, ∀ N : ℕ, N ≤ (k+1)*(hits d N).card + 5*(emptyStarts m N).card + B) :
      (k+1)*d.totient ≤ k*d := by
    by_contra! hbad
    obtain ⟨B,hB⟩ := h
    obtain ⟨U,hU⟩ := density law d hd (k+3)
    obtain ⟨V,hV⟩ := empty_rare hm (5*(k+3)*d)
    let N := U+V+(k+3)*d*B+1
    have hN : (k+3)*d*B < N := by unfold N; omega
    have he := hV N (by unfold N; omega)
    have ha := Nat.mul_le_mul_right ((k+3)*N) (Nat.succ_le_of_lt hbad)
    have hb := Nat.mul_le_mul_left (k+1) (hU N (by unfold N; omega))
    have hc := Nat.mul_le_mul_left ((k+3)*d) (hB N)
    have hs := congrArg (fun x => (k+3)*d*(k+1)*x) (census_hits d N)
    linarith only [hN,he,ha,hb,hc,hs]

  have high_totient {m : ℕ} (hm : Missing m) (law : ValueLaw) :
      2*m.totient ≤ m := by
    simpa only [one_mul] using totient_cover hm law hm.1 1 (two_hits hm)

  have reduced_totient {m p d : ℕ} (hm : Missing m) (law : ValueLaw) (hp : p.Prime)
      (hd0 : 0 < d) (hd : ∀ i, edge (val i) m ≤ edge (val i) p + edge (val i) d) :
      5*d.totient ≤ 4*d :=
    totient_cover hm law hd0 4 (one_hit hm hp hd)

  have coverage {m : ℕ} (h : m < 2*m.totient) : ∃ i, val i = m := by
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;simp at h)
    by_contra! hh
    exact not_le.mpr h (high_totient ⟨hm,hh⟩ law)

  have coverage_drop {m p d : ℕ} (hm : 0 < m) (hp : p.Prime)
      (hd : 0 < d) (hf : 4*d < 5*d.totient)
      (h : ∀ i, edge (val i) m ≤ edge (val i) p + edge (val i) d) : ∃ i, val i = m := by
    by_contra! hn
    exact not_le.mpr hf (reduced_totient ⟨hm,hn⟩ law hp hd h)

  have edge_split {m b d : ℕ} (hs : Supports m (b*d)) (i : ℕ) :
      edge (val i) m ≤ edge (val i) b + edge (val i) d := by
    by_cases h : edge (val i) b = 0 ∧ edge (val i) d = 0
    · have hc := Nat.coprime_mul_iff_right.mpr ⟨edge_cop (pos i) h.1,edge_cop (pos i) h.2⟩
      have he := support_edge hs _ (pos i)
      rw [cop_edge hc] at he
      omega
    have := edge_bound (val i) m
    omega

  have single_support {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hs : Supports m p) :
      ∃ i, val i = m :=
    coverage_drop hm hp (d:=1) (by decide) (by norm_num) (edge_split (by simpa using hs))

  have exclusive_count {m p q D : ℕ} (hp : p.Prime) (hq0 : q.Prime) (hs : Supports m (p*q))
      (hD : ∀ j ≥ D, ¬ Supports m (val j)) (N : ℕ) :
      census (p*q) N + (hits q N).card ≤ census p N + D := by
    let F := (range N).filter fun i => (val i).Coprime p
    let G := (range N).filter fun i => (val i).Coprime (p*q)
    let E := hits q N \ range D
    have hG : G.card = census (p*q) N := by
      unfold census used; rw [filter_image,card_image_of_injective _ val_inj]
    have hF : F.card = census p N := by
      unfold census used; rw [filter_image,card_image_of_injective _ val_inj]
    have hd : Disjoint G E := by
      refine disjoint_left.mpr ?_
      intro i hi he
      have h := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hi).2).2
      have ho := (mem_filter.mp (mem_sdiff.mp he).1).2
      rw [cop_edge h] at ho
      omega
    have hx : G ∪ E ⊆ F := by
      intro i hi
      rcases mem_union.mp hi with hg|he
      · exact mem_filter.mpr ⟨(mem_filter.mp hg).1,
          (Nat.coprime_mul_iff_right.mp (mem_filter.mp hg).2).1⟩
      obtain ⟨hw,hn⟩ := mem_sdiff.mp he
      obtain ⟨hl,hq⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨hl,?_⟩
      by_contra hh
      have hp' : ¬ (val i).Coprime q := fun h => by rw [cop_edge h] at hq;omega
      obtain ⟨r,hr,hrv,hrp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      obtain ⟨s,hs',hsv,hsq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hp'
      apply hD i (le_of_not_gt (fun e => hn (mem_range.mpr e)))
      intro u hu hdu
      rcases hu.dvd_mul.mp (hs u hu hdu) with hup|huq
      · rw [(Nat.prime_dvd_prime_iff_eq hu hp).mp hup,←(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp];exact hrv
      rw [(Nat.prime_dvd_prime_iff_eq hu hq0).mp huq,←(Nat.prime_dvd_prime_iff_eq hs' hq0).mp hsq];exact hsv
    have ha := card_le_card hx
    rw [card_union_of_disjoint hd,hG,hF] at ha
    have he : (hits q N).card ≤ E.card + D := by
      simpa only [card_range] using (show (hits q N).card ≤ E.card + (range D).card from card_le_card_sdiff_add_card)
    omega

  /- All numbers supported on two primes, with the larger at least five.
  The conditional estimate is needed when the larger prime is five. -/

  have two_support {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
      (h5 : 5 ≤ q) (hs : Supports m (p*q)) : ∃ i, val i = m := by
    by_cases he : p=q
    · subst p
      exact single_support hm hq (fun r hr hd =>
        (hr.dvd_mul.mp (hs r hr hd)).elim id id)
    by_contra! hn
    have h : Missing m := ⟨hm,hn⟩
    obtain ⟨D,hD⟩ := eventually_no_support h
    obtain ⟨B,hB⟩ := one_hit h hp (edge_split hs)
    obtain ⟨C,hC⟩ := one_hit h hq (edge_split (b:=q) (d:=p) (by rwa [mul_comm]))
    obtain ⟨U,hU⟩ := law p q hp.pos hq
      (fun hd => he ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm) 100
    obtain ⟨V,hV⟩ := empty_rare h 500
    let N := U+V+100*(B+C+q*D)+1
    have h1 := hU N (by unfold N;omega)
    have h2 := hV N (by unfold N;omega)
    have h3 := Nat.mul_le_mul_left (100*q) (exclusive_count hp hq hs hD N)
    have h4 := Nat.mul_le_mul_right (100*(hits q N).card) h5
    have h5' := census_hits p N
    have h6 : 100*(B+C+q*D) < N := by unfold N; omega
    have h7 : 100*(q-1)*census p N+100*census p N = 100*q*census p N := by
      have e := congrArg (fun u => 100*u*census p N) (Nat.sub_add_cancel hq.pos)
      simpa only [Nat.mul_add,Nat.mul_one,Nat.add_mul] using e
    linarith only [h1,h2,h3,h4,h5',h6,h7,hB N,hC N,Nat.zero_le B,Nat.zero_le (q*D)]

  exact ⟨@coverage, @coverage_drop, @two_support, @rough_sparse, @single_support⟩

/- The two sufficient conditions. A positive lower frequency at 2 can be extended to joint divisibility by any finite list using H1. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem primeCounts :
    let val (n:ℕ) := a (n+1)
    let used (N : ℕ) := (range N).image val
    let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
    let Tight : Prop := ∀ A : ℕ, ∃ K B : ℕ, 1 ≤ K ∧ ∀ N ≥ B, A*(excess K N).card ≤ N
    let slides (p Q t N : ℕ) :=
      (used N).filter fun x => p ∣ x ∧ p*Q < x ∧ x - t*Q ∉ used N
    let SlideLaw : Prop :=
      ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ,
        ∃ Q B : ℕ, 0 < Q ∧ d ∣ Q ∧ ¬ p ∣ Q ∧ ∀ N ≥ B, ∀ t : ℕ,
          1 ≤ t → t < p → A*(slides p Q t N).card ≤ N
    let multiples (d N : ℕ) := ((used N).filter fun x => d ∣ x).card
    (∀ (_s : Tight) {p : ℕ} (_hp : p.Prime), ∃ C B : ℕ, 1 ≤ C ∧ ∀ N ≥ B, N ≤ C*multiples p N) ∧
    (∀ (_hs : SlideLaw) {p d : ℕ} (_hd : 0 < d) (_hp : p.Prime) (_hpd : ¬ p ∣ d)
        (A : ℕ), ∃ B : ℕ, ∀ N ≥ B,
          A*p*multiples p N + A*multiples d N ≤ A*N + A*p*multiples (d*p) N + N) ∧
    (∀ (_h : H1), Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) ∧
    (∀ (_h : H2), ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j) := by
  intro val used excess Tight slides SlideLaw multiples

  let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
  let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
  let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
  let mask (n : ℕ) := val n * val (n+1) * val (n+2)
  let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
  let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
  let Small (n M : ℕ) := ∃ r, 0 < r ∧ r ≤ M ∧ Fits n r
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let spikes (X t : ℕ) := (Icc 1 X).filter fun v => (t:ℝ) < J v ^ 6
  let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
  let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
  let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
  let Normal (K Y N i : ℕ) : Prop :=
    3 ≤ i ∧ i < N ∧ ∀ j, j ≤ i → i ≤ j+3 → val j ≤ K*N ∧ J (val j) ≤ Y
  let census (d N : ℕ) :=
    ((used N).filter fun v => v.Coprime d).card
  let ValueLaw : Prop :=
    ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ, ∃ B : ℕ, ∀ N ≥ B,
      A*(p-1)*census d N ≤ A*p*census (d*p) N + N
  let Frequent : Prop := ∀ D A B : ℕ, ∃ N ≥ B,
      ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≤ D → A*N ≤ A*p*multiples p N + N

  obtain ⟨_, J_one, _, J_avoid, _, _, _⟩ :
      (∀ {p : ℕ} (_hp : Nat.Prime p), 0 < 1 - 1 / Real.sqrt p) ∧
      (∀ (m : ℕ), 1 ≤ J m) ∧
      (∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b), J (a*b) ≤ J a * J b) ∧
      (∀ {m : ℕ} (_hm : 0 < m) (T : ℕ), (T:ℝ) ≤ J m ^ 2 * (((Icc 1 T).filter fun v => v.Coprime m).card:ℝ)) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ,
          (∑ v ∈ Icc 1 X, (∏ p ∈ v.primeFactors, (1 - 1 / Real.sqrt p)⁻¹) ^ (24:ℕ)) ≤ C * X) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + m.primeFactors.card) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + 2 * Real.sqrt m) := primeSieve

  obtain ⟨_, _, _, _, _, _, pos, val_inj, _, _, _, used_iff, used_card, used_pos, force, _, _, _, _, eventually_no_support, _, mask_pos, factors, fits_scale, clash_le, one_fits, hit_fits, _, _, _, prime_order, mixed⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  obtain ⟨J_mask, _, touched_card, _, _, _, tight⟩ :
      (∀ {n t : ℕ} (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), J (mask n)^2 ≤ (t:ℝ)) ∧
      (∀ {n M t N : ℕ} (_hn : n+3 < N) (_hs : Small n M)
          (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), val (n+3) ≤ M*(t*N+1)) ∧
      (∀ (D : Finset ℕ) (r : ℕ), (touched D r).card ≤ r * D.card) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X t : ℕ, t^4*(spikes X t).card ≤ C*X) ∧
      (∀ (K t N : ℕ), (hot K t N).card ≤ (excess K N).card + (spikes (K*N) t).card) ∧
      (∀ {N C : ℕ} (_hn : 1 ≤ N) (_hc : ∀ X u, u^4*(spikes X u).card ≤ C*X)
          (t : ℕ) (_ht : 12^9 ≤ t), t*(excess (t^18) N).card ≤ 2*(6*C+20)*N) ∧
      (Tight) := tailBound

  obtain ⟨normal_of, outliers_small, shift_unique, slides_of_tight, _⟩ :
      (∀ {K Y N i : ℕ} (_hi : i < N) (_ho : i ∉ outliers K Y N), Normal K Y N i) ∧
      (∀ (_s : Tight) (A : ℕ), ∃ K Y B : ℕ, 1 ≤ K ∧ 1 ≤ Y ∧ ∀ N ≥ B, A*(outliers K Y N).card ≤ N) ∧
      (∀ {p Q t u x y : ℕ} (_hp : p.Prime) (_hn : ¬p ∣ Q)
          (_ht : t < p) (_hu : u < p) (_hx : p ∣ x) (_hy : p ∣ y)
          (_hl : p*Q < x) (_hr : p*Q < y) (_he : x - t*Q = y - u*Q), t = u ∧ x = y) ∧
      (∀ (_s : Tight), SlideLaw) ∧
      (ValueLaw) := shifting

  obtain ⟨_, _, _, rough_sparse, _⟩ :
      (∀ {m : ℕ} (_h : m < 2*m.totient), ∃ i, val i = m) ∧
      (∀ {m p d : ℕ} (_hm : 0 < m) (_hp : p.Prime)
          (_hd : 0 < d) (_hf : 4*d < 5*d.totient)
          (_h : ∀ i, edge (val i) m ≤ edge (val i) p + edge (val i) d), ∃ i, val i = m) ∧
      (∀ {m p q : ℕ} (_hm : 0 < m) (_hp : p.Prime) (_hq : q.Prime)
          (_h5 : 5 ≤ q) (_hs : Supports m (p*q)), ∃ i, val i = m) ∧
      (∀ (K A : ℕ) (_hk : 1 ≤ K) (_ha : 1 ≤ A), ∃ L N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ, S ⊆ Icc 1 (K*N) →
            (∀ v ∈ S, ∀ p : ℕ, p.Prime → p ≤ L → ¬p ∣ v) → A*S.card < N) ∧
      (∀ {m p : ℕ} (_hm : 0 < m) (_hp : p.Prime) (_hs : Supports m p), ∃ i, val i = m) := supportCoverage

  have fibre (hs : SlideLaw) {p d : ℕ} (hd : 0 < d) (hp : p.Prime) (hpd : ¬ p ∣ d)
      (A : ℕ) : ∃ B : ℕ, ∀ N ≥ B,
        A*p*multiples p N + A*multiples d N ≤ A*N + A*p*multiples (d*p) N + N := by
    obtain ⟨Q,B,_,hdq,hn,hq⟩ := hs d p hd hp hpd (2*A*p)
    refine ⟨B + 2*A*p*(p*Q),?_⟩
    intro N hN
    let C := (used N).filter fun x => ¬ d ∣ x
    let X := C.filter fun x => p ∣ x
    let G (t : ℕ) := X.filter fun x => p*Q < x ∧ x - t*Q ∈ used N
    -- The zero shift accounts for the original multiples themselves.
    have hsum : (∑ t ∈ range p, (G t).card) ≤ C.card := by
      rw [← card_sigma]
      apply card_le_card_of_injOn (fun y => y.2 - y.1*Q)
      · rintro ⟨t,x⟩ hx
        obtain ⟨ht,hx⟩ := mem_sigma.mp hx
        obtain ⟨hx,hl,hu⟩ := mem_filter.mp hx
        have he := (Nat.mul_le_mul_right Q (mem_range.mp ht).le).trans hl.le
        refine mem_filter.mpr ⟨hu,fun h => (mem_filter.mp (mem_filter.mp hx).1).2 ?_⟩
        simpa only [Nat.sub_add_cancel he] using dvd_add h (hdq.trans (dvd_mul_left Q t))
      · rintro ⟨t,x⟩ hx ⟨u,y⟩ hy he
        obtain ⟨ht,hx⟩ := mem_sigma.mp hx
        obtain ⟨hu,hy⟩ := mem_sigma.mp hy
        obtain ⟨hx,hl,_⟩ := mem_filter.mp hx
        obtain ⟨hy,hr,_⟩ := mem_filter.mp hy
        obtain ⟨rfl,rfl⟩ := shift_unique hp hn (mem_range.mp ht) (mem_range.mp hu)
          (mem_filter.mp hx).2 (mem_filter.mp hy).2 hl hr he
        rfl
    have one (t : ℕ) (ht : t ∈ range p) : A*p*X.card ≤ A*p*(G t).card + N := by
      have sub : X ⊆ G t ∪ slides p Q t N ∪ Icc 1 (p*Q) := by
        intro x hx
        obtain ⟨hc,hv⟩ := mem_filter.mp hx
        have hu := (mem_filter.mp hc).1
        rcases le_or_gt x (p*Q) with hl|hl
        · exact mem_union_right _ (mem_Icc.mpr ⟨used_pos hu,hl⟩)
        apply mem_union_left
        by_cases hy : x - t*Q ∈ used N
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl,hy⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hu,hv,hl,hy⟩)
      have hcard := (card_le_card sub).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
      have hsmall : (Icc 1 (p*Q)).card = p*Q := by simp
      rw [hsmall] at hcard
      have hm : 2*A*p*(slides p Q t N).card ≤ N := by
        rcases Nat.eq_zero_or_pos t with rfl|ht'
        · have hz : slides p Q 0 N = ∅ := by
            ext x
            simp [slides]
            exact fun hx _ _ => hx
          simp [hz]
        exact hq N (by omega) t ht' (mem_range.mp ht)
      linarith only [hN,hm,Nat.mul_le_mul_left (A*p) hcard,Nat.zero_le B]
    have hX : A*p*X.card ≤ A*C.card + N := by
      have h := sum_le_sum one
      rw [sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,← mul_sum] at h
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      linarith only [h,Nat.mul_le_mul_left (A*p) hsum]
    have hC : multiples d N + C.card = N := by
      dsimp only [multiples,C]
      rw [card_filter_add_card_filter_not,used_card]
    have hP : multiples p N ≤ X.card + multiples (d*p) N := by
      have sub : ((used N).filter fun x => p ∣ x) ⊆
          X ∪ ((used N).filter fun x => d*p ∣ x) := by
        intro x hx
        obtain ⟨hu,hv⟩ := mem_filter.mp hx
        by_cases h : d ∣ x
        · exact mem_union_right _ (mem_filter.mpr
            ⟨hu,(hp.coprime_iff_not_dvd.mpr hpd).symm.mul_dvd_of_dvd_of_dvd h hv⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,h⟩,hv⟩)
      exact (card_le_card sub).trans (card_union_le ..)
    linarith only [hX,Nat.mul_le_mul_left (A*p) hP,congrArg (A*·) hC]

  /- Bound a regular output in terms of the number of multiples of p
  when its triple avoids p and starts with a number having a small factor. -/

  have via_multiple {p K Y L n N r : ℕ} (hp : p.Prime) (hi : Normal K Y N (n+3))
      (hr : r.Prime) (hrd : r ∣ val n) (hrl : r ≤ L) (hn : ¬p ∣ mask n) :
      val (n+3) ≤ (Y^6 * multiples p N + 1) * (p*L) := by
    have hpc : p.Coprime (mask n) := hp.coprime_iff_not_dvd.mpr hn
    have ho : Small n L := by
      by_cases hc : conflict n = 1
      · exact ⟨1,by decide,hr.pos.trans_le hrl,one_fits hc⟩
      exact ⟨r,hr.pos,hrl,hit_fits (by have := clash_le n;omega) hr ((factors hr).mpr (.inl hrd))⟩
    obtain ⟨g,hg,hgl,hgf⟩ := ho
    let T := Y^6*multiples p N+1
    by_contra! hh
    have hbig : T*(p*L) < val (n+3) := hh
    let Z := (Icc 1 T).filter fun x => x.Coprime (mask n)
    have hc : Z.card ≤ multiples p N := by
      unfold multiples
      apply card_le_card_of_injOn (fun x => x*(p*g))
      · intro x hx
        obtain ⟨hx,hcop⟩ := mem_filter.mp hx
        obtain ⟨h1,h2⟩ := mem_Icc.mp hx
        exact mem_filter.mpr ⟨force hi.2.1 (Nat.mul_pos h1 (Nat.mul_pos hp.pos hg))
          (lt_of_le_of_lt (Nat.mul_le_mul h2 (Nat.mul_le_mul_left p hgl)) hbig)
          (fits_scale (fits_scale hgf hpc) hcop),dvd_mul_of_dvd_right (dvd_mul_right ..) _⟩
      intro x _ y _ he
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos hg) he
    have hj : J (mask n)^2 ≤ (↑(Y^6:ℕ):ℝ) := by
      apply J_mask
      intro i h1 h2
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (zero_le_one.trans (J_one _)) (hi.2.2 i h2.le (by omega)).2 6
    have hf := (J_avoid (mask_pos n) T).trans
      (mul_le_mul hj (Nat.cast_le (α:=ℝ) |>.mpr hc) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have ht' : T ≤ Y^6*multiples p N := by exact_mod_cast hf
    exact (Nat.not_succ_le_self _ ht')

  have source_bound {p K Y L N : ℕ} (hp : p.Prime)
      (Z : Finset ℕ) (hz : Z = (Icc 1 (K*N)).filter fun x =>
        ∀ r : ℕ, r.Prime → r ≤ L → ¬r ∣ x) :
      N ≤ (outliers K Y N).card + 3*multiples p N + Z.card + (Y^6*multiples p N+1)*(p*L) := by
    let V := (range N).filter fun i => p ∣ val i
    have hh : multiples p N = V.card := by
      unfold multiples used; rw [filter_image,card_image_of_injective _ val_inj]
    let B := (range N).filter fun i => 3 ≤ i ∧ val (i-3) ∈ Z
    let F := (range N).filter fun i => val i ≤ (Y^6*multiples p N+1)*(p*L)
    have hs : range N ⊆ outliers K Y N ∪ touched V 3 ∪ B ∪ F := by
      intro i h
      by_cases ho : i ∈ outliers K Y N
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ho))
      by_cases ht : i ∈ touched V 3
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ht))
      have hi := normal_of (mem_range.mp h) ho
      have h3 := hi.1
      have hn : ¬p ∣ mask (i-3) := by
        intro hd
        have ne (j : ℕ) (hl : i-3 ≤ j) (hr : j < i) : ¬p ∣ val j :=
          fun h' => ht (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (lt_trans hr hi.2.1),h'⟩,
            mem_Icc.mpr ⟨hr,by omega⟩⟩)
        rcases (factors hp).mp hd with d|d|d <;> exact ne _ (by omega) (by omega) d
      by_cases hr : ∀ r : ℕ, r.Prime → r ≤ L → ¬ r ∣ val (i-3)
      · have hm : val (i-3) ∈ Z := by
          rw [hz]
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos _,(hi.2.2 _ (by omega) (by omega)).1⟩,hr⟩
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,h3,hm⟩))
      push Not at hr
      obtain ⟨r,hp',hl,hd⟩ := hr
      apply mem_union_right
      apply mem_filter.mpr
      refine ⟨h,?_⟩
      have h0 := via_multiple (n:=i-3) (K:=K) (Y:=Y) (N:=N) hp (by rwa [Nat.sub_add_cancel h3])
        hp' hd hl hn
      rwa [Nat.sub_add_cancel h3] at h0
    have hb : B.card ≤ Z.card := by
      apply card_le_card_of_injOn (fun i => val (i-3)) (fun _ hi => (mem_filter.mp hi).2.2)
      intro i hi j hj he
      have := val_inj he
      have := (mem_filter.mp hi).2.1
      have := (mem_filter.mp hj).2.1
      omega
    have hf : F.card ≤ (Y^6*multiples p N+1)*(p*L) := by
      have h := card_le_card_of_injOn val
        (show Set.MapsTo val ↑F ↑(Icc 1 ((Y^6*multiples p N+1)*(p*L))) from
          fun i hi => mem_Icc.mpr ⟨pos _,(mem_filter.mp hi).2⟩) val_inj.injOn
      simpa using h
    have ht : (touched V 3).card ≤ 3*multiples p N := by rw [hh];exact touched_card ..
    have hu := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
        (Nat.add_le_add_left ht _)) hb)) hf))
    rwa [card_range] at hu

  have positive_prime (s : Tight) {p : ℕ} (hp : p.Prime) :
      ∃ C B : ℕ, 1 ≤ C ∧ ∀ N ≥ B, N ≤ C*multiples p N := by
    obtain ⟨K,Y,T,hK,_,hT⟩ := outliers_small s 4
    obtain ⟨L,U,hU⟩ := rough_sparse K 4 hK (by decide)
    refine ⟨12+4*Y^6*p*L,T+U+4*p*L,by omega,?_⟩
    intro N hN
    let Z := (Icc 1 (K*N)).filter fun x => ∀ r : ℕ, r.Prime → r ≤ L → ¬r ∣ x
    have hz := hU N (by omega) Z (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)
    have ht := hT N (by omega)
    have hv := source_bound (K:=K) (Y:=Y) (L:=L) (N:=N) hp Z rfl
    linarith only [hz,ht,hv,hN,Nat.zero_le T,Nat.zero_le U]

  have almost_full {p A N a : ℕ} (ha : a ≤ A)
      (h : A*N ≤ A*p*multiples p N + N) : a*N ≤ a*p*multiples p N + N := by
    rcases le_total N (p*multiples p N) with hl|hl
    · rw [mul_assoc];exact (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right _ _)
    linarith only [h,
      Nat.mul_le_mul_left (A-a) hl,congrArg (· * N) (Nat.sub_add_cancel ha),
      congrArg (· * (p*multiples p N)) (Nat.sub_add_cancel ha)]

  have combine {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hn : ¬p ∣ d)
      (h2 : p ≠ 2) {C B : ℕ} (hc : 1 ≤ C) (h : ∀ A ≥ C, ∀ N ≥ B,
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ d → A*N ≤ A*q*multiples q N + N) →
          N ≤ C*multiples d N) :
      ∃ C' B' : ℕ, 1 ≤ C' ∧ ∀ A ≥ C', ∀ N ≥ B',
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ d*p → A*N ≤ A*q*multiples q N + N) →
          N ≤ C'*multiples (d*p) N := by
    obtain ⟨T,hT⟩ := fibre (slides_of_tight tight) hd hp hn (4*C)
    have hl : 4*C ≤ 4*C*p := Nat.le_mul_of_pos_right _ hp.pos
    refine ⟨4*C*p,B+T,by omega,?_⟩
    intro A ha N hN hh
    have h1 := h A (by omega) N (by omega) (fun q hq hq2 hqd =>
      hh q hq hq2 (hqd.trans (dvd_mul_right ..)))
    have h3 := almost_full (hl.trans ha) (hh p hp h2 (dvd_mul_left ..))
    linarith only [h1,h3,hT N (by omega),Nat.zero_le N]

  have joint (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) :
      ∃ C B : ℕ, 1 ≤ C ∧ ∀ A ≥ C, ∀ N ≥ B,
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2*S.prod id → A*N ≤ A*q*multiples q N + N) →
          N ≤ C*multiples (2*S.prod id) N := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨C,B,hc,h⟩ := positive_prime tight Nat.prime_two
      exact ⟨C,B,hc,fun _ _ _ hn _ => by simpa using h _ hn⟩
    | @insert p S hn ih =>
      obtain ⟨hp,h2⟩ := hs p (mem_insert_self p S)
      have hs' : ∀ q ∈ S, Nat.Prime q ∧ q ≠ 2 := fun _ h => hs _ (mem_insert_of_mem h)
      obtain ⟨C,B,hc,h⟩ := ih hs'
      have hd : 0 < 2*S.prod id := Nat.mul_pos (by decide) (prod_pos (fun _ hq => (hs' _ hq).1.pos))
      have hpd : ¬ p ∣ 2*S.prod id := by
        rw [hp.dvd_mul]
        rintro (h|h)
        · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (S:=S) id).mp h
        exact hn (((Nat.prime_dvd_prime_iff_eq hp (hs' q hq).1).mp hpq).symm ▸ hq)
      rw [prod_insert hn,id_eq,mul_comm p,←mul_assoc]
      exact combine hd hp hpd h2 hc h

  have frequent_range (h : Frequent) {m : ℕ} (hm : 0 < m) : ∃ i, val i = m := by
    by_contra! hmiss
    obtain ⟨L,hL⟩ := eventually_no_support ⟨hm,hmiss⟩
    let S := m.primeFactors.erase 2
    let d := 2*S.prod id
    have hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 := fun _ hp =>
      ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2,(mem_erase.mp hp).1⟩
    have hd : 0 < d := Nat.mul_pos (by decide) (prod_pos fun _ hq => (hs _ hq).1.pos)
    obtain ⟨C,B,_,hj⟩ := joint S hs
    obtain ⟨N,hN,hp⟩ := h d C (B+C*L+1)
    have he : N ≤ C*multiples d N := hj C le_rfl N (by omega)
      (fun _ hq h2 hqd => hp _ hq h2 (Nat.le_of_dvd hd hqd))
    have hu : multiples d N ≤ L := by
      unfold multiples; rw [←used_card L]
      apply card_le_card
      intro x hx
      obtain ⟨hx,hdx⟩ := mem_filter.mp hx
      obtain ⟨i,_,rfl⟩ := used_iff.mp hx
      by_cases hl : i < L
      · exact used_iff.mpr ⟨i,hl,rfl⟩
      exfalso
      apply hL i (by omega)
      intro p hpr hpm
      apply dvd_trans _ hdx
      by_cases h2 : p=2
      · rw [h2];exact dvd_mul_right ..
      have hi : p ∈ S := mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hpr,hpm,hm.ne'⟩⟩
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hi) _
    have := he.trans (Nat.mul_le_mul_left C hu)
    omega

  have prime_test (h : H2) : Entry := by
    intro i p hp hd he hi
    obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
    rw [Nat.add_sub_cancel]
    by_contra hn
    obtain ⟨r,hr,hdr,hx,hl⟩ := mixed hp hd he (by have := clash_le n;omega)
    have hm : 1 < mask n := hr.one_lt.trans_le (Nat.le_of_dvd (mask_pos _) hdr)
    have hr' : r = (mask n).minFac := le_antisymm
      (hl _ (Nat.minFac_prime hm.ne') (Nat.minFac_dvd _)) (Nat.minFac_le_of_dvd hr.two_le hdr)
    rw [hr'] at hx
    obtain ⟨j,hj,hjp⟩ := h n p hp hx
    exact he j hj hjp

  have all_covered (h : H1) : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
    have hf : Frequent := by
      intro D A B
      obtain ⟨N,hN,hp⟩ := h D A B
      refine ⟨N,hN,fun p h1 h2 h3 => ?_⟩
      unfold multiples used; rw [filter_image,card_image_of_injective _ val_inj]
      exact hp p h1 h2 h3
    refine ⟨?_,?_,?_⟩
    · rintro (_|n) hn
      · exact False.elim ((by decide : ¬1 ≤ (0:ℕ)) hn)
      exact pos n
    · rintro (_|i) hi (_|j) hj he
      · exact False.elim ((by decide : ¬1 ≤ (0:ℕ)) hi)
      · exact False.elim ((by decide : ¬1 ≤ (0:ℕ)) hi)
      · exact False.elim ((by decide : ¬1 ≤ (0:ℕ)) hj)
      exact congrArg Nat.succ (val_inj (show val i = val j from he))
    · intro m hm
      obtain ⟨i,hi⟩ := frequent_range hf (m:=m) hm
      exact ⟨i+1,show 1 ≤ i+1 by omega,hi⟩

  have ordered (h : H2) :
      ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
    intro i j hi hij hp hq
    obtain ⟨u,rfl⟩ : ∃ u, i=u+1 := ⟨i-1,by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v, j=v+1 := ⟨j-1,by omega⟩
    exact prime_order (prime_test h) u v (by omega) hp hq

  exact ⟨@positive_prime, @fibre, @all_covered, @ordered⟩

/- An elementary lower bound on the coprime density and a uniform error estimate for short intervals. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem densityProducts :
    let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
    let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
    (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 < den D) ∧
    (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), den D ≤ 1) ∧
    (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 ≤ wt D) ∧
    (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 1 ≤ (4+4*wt D)*den D) ∧
    (∀ {m : ℕ} (_hm : 0 < m), (2 ^ m.primeFactors.card)^4 ≤ 16^16*m) ∧
    (∀ (A : ℕ), ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m) ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
          (W:ℝ) * den m.primeFactors ≤
            (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X) := by
  intro den wt

  let smooth (D : Finset ℕ) (X : ℕ) := (Icc 1 X).filter (fun n => n.primeFactors ⊆ D)
  let countAvoid (D : Finset ℕ) (X : ℕ) := (Icc 1 X).filter (fun n => ∀ r ∈ D, ¬r ∣ n)

  have den_pos {D : Finset ℕ} (h : ∀ r ∈ D, Nat.Prime r) : 0 < den D := by
    apply Finset.prod_pos
    intro r hr
    have h1 : 1 < (r:ℝ) := by exact_mod_cast (h r hr).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<r)).mpr h1)

  have den_le {D : Finset ℕ} (h : ∀ r ∈ D, Nat.Prime r) : den D ≤ 1 := by
    refine Finset.prod_le_one (fun r hr => ?_) (fun r hr => ?_)
    · have h1 : 1 < (r:ℝ) := by exact_mod_cast (h r hr).one_lt
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<r)).mpr h1.le)
    · exact sub_le_self _ (by positivity)

  have wt_nonneg {D : Finset ℕ} (h : ∀ r ∈ D, Nat.Prime r) : 0 ≤ wt D := by
    refine Finset.sum_nonneg fun r hr => div_nonneg (log_natCast_nonneg r) (sub_nonneg.mpr ?_)
    exact_mod_cast (h r hr).pos

  have smooth_insert {D : Finset ℕ} {r : ℕ} (hr : Nat.Prime r) (_hr' : r ∉ D) (X : ℕ) :
      smooth (insert r D) X = smooth D X ∪ (smooth (insert r D) (X/r)).image (r * ·) := by
    ext n
    simp only [smooth, mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hn,hx⟩,hd⟩
      by_cases hrn : r ∣ n
      · right
        obtain ⟨k,rfl⟩ := hrn
        have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
        refine ⟨k,⟨⟨hk,(Nat.le_div_iff_mul_le hr.pos).mpr (by rwa [mul_comm])⟩,?_⟩,rfl⟩
        rw [Nat.primeFactors_mul hr.ne_zero hk.ne'] at hd
        exact (Finset.subset_union_right.trans hd)
      · left
        refine ⟨⟨hn,hx⟩,fun q hq => (mem_insert.mp (hd hq)).resolve_left ?_⟩
        exact fun he => hrn (he ▸ (Nat.mem_primeFactors.mp hq).2.1)
    · rintro (⟨hx,hd⟩ | ⟨k,⟨⟨hk,hx⟩,hd⟩,rfl⟩)
      · exact ⟨hx,hd.trans (subset_insert ..)⟩
      · refine ⟨⟨Nat.mul_pos hr.pos hk,?_⟩,?_⟩
        · rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hr.pos).mp hx
        · rw [Nat.primeFactors_mul hr.ne_zero (Nat.ne_of_gt hk),hr.primeFactors]
          exact Finset.union_subset (singleton_subset_iff.mpr (mem_insert_self ..)) hd

  have smooth_disjoint {D : Finset ℕ} {r : ℕ} (hr : Nat.Prime r) (hr' : r ∉ D) (X : ℕ) :
      Disjoint (smooth D X) ((smooth (insert r D) (X/r)).image (r * ·)) := by
    rw [Finset.disjoint_left]
    intro n h hn
    obtain ⟨k,_,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hd⟩ := mem_filter.mp h
    exact hr' (hd (Nat.mem_primeFactors.mpr
      ⟨hr,dvd_mul_right r k,Nat.ne_of_gt (mem_Icc.mp hi).1⟩))

  have smooth_sum {D : Finset ℕ} {r : ℕ} (hr : Nat.Prime r) (hr' : r ∉ D) (X : ℕ) :
      (∑ n ∈ smooth (insert r D) X, (n:ℝ)⁻¹) = (∑ n ∈ smooth D X, (n:ℝ)⁻¹) +
        1/(r:ℝ)*(∑ n ∈ smooth (insert r D) (X/r), (n:ℝ)⁻¹) := by
    rw [smooth_insert hr hr', sum_union (smooth_disjoint hr hr' X), sum_image, Finset.mul_sum]
    · simp [mul_comm]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h

  have smooth_lower {D : Finset ℕ} (h : ∀ r ∈ D, Nat.Prime r) (c : ℝ) (X : ℕ)
      (hc : log ((X:ℝ)+1) ≤ c) :
      log ((X:ℝ)+1) - wt D ≤ (∑ n ∈ smooth D X, (n:ℝ)⁻¹) * den D * c := by
    induction D using Finset.induction_on generalizing X with
    | empty =>
      by_cases hx : X = 0
      · simp [hx,wt,smooth]
      have h1 : 1 ∈ smooth ∅ X := by
        simp [smooth,Nat.one_le_iff_ne_zero.mpr hx]
      have ha : 1 ≤ ∑ n ∈ smooth ∅ X, (n:ℝ)⁻¹ := by
        simpa using (single_le_sum (f:=fun n : ℕ => (n:ℝ)⁻¹)
          (fun _ _ => by positivity) h1)
      have h0 : 0 ≤ c := (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) X])).trans hc
      simp only [wt, den, sum_empty, prod_empty, sub_zero, mul_one]
      exact hc.trans (le_mul_of_one_le_left h0 ha)
    | @insert r D hD ih =>
      have hr := h r (mem_insert_self ..)
      have hd : ∀ q ∈ D, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
      induction X using Nat.strong_induction_on with
      | h X hi =>
        by_cases hx : X = 0
        · simpa [hx,smooth] using wt_nonneg h
        have h1 : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
        have hp : 0 < (r:ℝ) := by linarith
        have hl : X/r < X := Nat.div_lt_self (Nat.pos_of_ne_zero hx) hr.one_lt
        have hv : log ((X:ℝ)+1) ≤ log (↑(X/r) + 1) + log (r:ℝ) := by
          rw [← log_mul (by positivity) hp.ne']
          apply log_le_log (by positivity)
          exact_mod_cast (show X+1 ≤ (X/r+1)*r by
            rw [mul_comm]
            exact Nat.succ_le_of_lt (Nat.lt_mul_div_succ X hr.pos))
        have a := ih hd X hc
        have b := hi (X/r) hl ((log_le_log (by positivity)
          (add_le_add_left (Nat.cast_le.mpr hl.le) 1)).trans hc)
        rw [smooth_sum hr hD]
        have hw : wt (insert r D) = log r / ((r:ℝ)-1) + wt D := sum_insert hD
        have he : den (insert r D) = (1-1/(r:ℝ))*den D := prod_insert hD
        have hs : 0 ≤ 1 - 1/(r:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr h1.le)
        have adj : (1 - 1/(r:ℝ)) * (log r / ((r:ℝ)-1)) = (1/(r:ℝ))*log r := by
          have : (r:ℝ)-1 ≠ 0 := by linarith
          field_simp
        rw [hw,he] at b ⊢
        linarith only [mul_le_mul_of_nonneg_left a hs, mul_le_mul_of_nonneg_left b
          (show 0 ≤ 1/(r:ℝ) by positivity), mul_le_mul_of_nonneg_left hv
          (show 0 ≤ 1/(r:ℝ) by positivity),adj]

  have den_bound {D : Finset ℕ} (h : ∀ r ∈ D, Nat.Prime r) : 1 ≤ (4+4*wt D)*den D := by
    let a := 1 + 2 * wt D
    have hw := wt_nonneg h
    have ha : 0 ≤ a := by unfold a; positivity
    let X := ⌊exp a⌋₊
    have hlo : a ≤ log ((X:ℝ)+1) := by
      simpa only [log_exp] using log_le_log (exp_pos a) (Nat.lt_floor_add_one (exp a)).le
    have hhi : log ((X:ℝ)+1) ≤ 1+a := by
      have he : 1 ≤ exp a := one_le_exp ha
      calc
        _ ≤ log (2*exp a) := log_le_log (by positivity) (by
          unfold X
          linarith [Nat.floor_le (exp_pos a).le])
        _ ≤ 1+a := by
          rw [log_mul (by norm_num) (exp_pos a).ne',log_exp]
          linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hh : (∑ n ∈ smooth D X, (n:ℝ)⁻¹) ≤ 1 + a := by
      calc
        _ ≤ (harmonic X : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
        _ ≤ 1+a := by
          simpa only [log_exp] using harmonic_floor_le_one_add_log (exp a) (one_le_exp ha)
    have hl := smooth_lower h (1+a) X hhi
    have hd := den_pos h
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hd.le)
      (show 0 ≤ 1+a by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 1 + wt D by positivity)
    unfold a at *
    linarith only [hlo,hl,hb]

  have avoid_eq {m : ℕ} (hm : 0 < m) (X : ℕ) :
      countAvoid m.primeFactors X = (Icc 1 X).filter (fun k => Nat.Coprime k m) := by
    ext n
    simp only [countAvoid,mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_,fun h r hr hnr => ?_⟩
    · exact Nat.coprime_of_dvd fun q hq hqn hqm => h q (hq.mem_primeFactors hqm hm.ne') hqn
    · have hq : r ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd hnr (Nat.dvd_of_mem_primeFactors hr)
      exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one hq

  have avoid_union {D : Finset ℕ} {r : ℕ} (hD : ∀ r ∈ D, Nat.Prime r) (hr : r.Prime) (hr' : r ∉ D) (X : ℕ) :
      countAvoid D X = countAvoid (insert r D) X ∪ (countAvoid D (X/r)).image (r * ·) := by
    ext n
    simp only [countAvoid, mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hn,hx⟩,hd⟩
      by_cases hrn : r ∣ n
      · right
        obtain ⟨k,rfl⟩ := hrn
        have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
        refine ⟨k,⟨⟨hk,(Nat.le_div_iff_mul_le hr.pos).mpr (by rwa [mul_comm])⟩,?_⟩,rfl⟩
        exact fun q hq hqk => hd q hq (dvd_mul_of_dvd_right hqk r)
      · left
        refine ⟨⟨hn,hx⟩,fun q hq => ?_⟩
        rcases mem_insert.mp hq with rfl|hh
        · exact hrn
        · exact hd q hh
    · rintro (⟨hx,hd⟩ | ⟨k,⟨⟨hk,hx⟩,hd⟩,rfl⟩)
      · exact ⟨hx,fun q hq => hd q (mem_insert_of_mem hq)⟩
      · refine ⟨⟨Nat.mul_pos hr.pos hk,?_⟩,fun q hq hdq => ?_⟩
        · rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hr.pos).mp hx
        · rcases (hD q hq).dvd_mul.mp hdq with hqr | hqk
          · exact hr' (((Nat.prime_dvd_prime_iff_eq (hD q hq) hr).mp hqr) ▸ hq)
          · exact hd q hq hqk

  have avoid_disjoint (D : Finset ℕ) (r X : ℕ) :
      Disjoint (countAvoid (insert r D) X) ((countAvoid D (X/r)).image (r * ·)) := by
    rw [Finset.disjoint_left]
    intro n h hn
    obtain ⟨k,_,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp h).2 r (mem_insert_self ..) (dvd_mul_right r k)

  have avoid_error {D : Finset ℕ} (hD : ∀ r ∈ D, Nat.Prime r) (X : ℕ) :
      |((countAvoid D X).card:ℝ) - X * den D| ≤ 2 ^ D.card - 1 := by
    induction D using Finset.induction_on generalizing X with
    | empty => simp [countAvoid,den,Nat.card_Icc]
    | @insert r D hr' ih =>
      have hr := hD r (mem_insert_self ..)
      have hd : ∀ q ∈ D, Nat.Prime q := fun q hq => hD q (mem_insert_of_mem hq)
      have h1 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
      have he : ((countAvoid D X).card:ℝ) =
          (countAvoid (insert r D) X).card + ((countAvoid D (X/r)).card:ℝ) := by
        norm_cast
        rw [avoid_union hd hr hr',card_union_of_disjoint (avoid_disjoint D r X),
          card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]
      have hlow : (↑(X/r):ℝ) ≤ X * (1/(r:ℝ)) := by
        rw [mul_one_div,le_div_iff₀ h1]
        exact_mod_cast Nat.div_mul_le_self X r
      have hhigh : (X:ℝ) * (1/(r:ℝ)) ≤ ↑(X/r) + 1 := by
        rw [mul_one_div,div_le_iff₀ h1,mul_comm]
        exact_mod_cast (Nat.lt_mul_div_succ X hr.pos).le
      have ha := abs_le.mp (ih hd X)
      have hb := abs_le.mp (ih hd (X/r))
      rw [show den (insert r D) = (1-1/(r:ℝ))*den D from prod_insert hr',
        card_insert_of_notMem hr',pow_succ,abs_le]
      have hs := mul_le_mul_of_nonneg_right hlow (den_pos hd).le
      have ht := mul_le_mul_of_nonneg_right hhigh (den_pos hd).le
      constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,he,hs,ht,den_le hd]

  have mask_card {m : ℕ} (hm : 0 < m) : (2 ^ m.primeFactors.card)^4 ≤ 16^16*m := by
    let a := m.primeFactors.filter (fun r => r < 16)
    let b := m.primeFactors.filter (fun r => ¬r < 16)
    have ha : a.card ≤ 16 := by
      simpa using card_le_card (show a ⊆ range 16 from
        fun _ hr => mem_range.mpr (mem_filter.mp hr).2)
    have hc : a.card + b.card = m.primeFactors.card := card_filter_add_card_filter_not ..
    have hb : 16^b.card ≤ ∏ r ∈ m.primeFactors, r := by
      calc
        _ = ∏ _ ∈ b, (16:ℕ) := (prod_const _).symm
        _ ≤ ∏ r ∈ b, r := prod_le_prod' (fun r hr => le_of_not_gt (mem_filter.mp hr).2)
        _ ≤ _ := prod_le_prod_of_subset_of_one_le' (filter_subset ..)
          (fun r hr _ => (Nat.prime_of_mem_primeFactors hr).pos)
    rw [← pow_mul, mul_comm, pow_mul,← hc,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 16) ha)
      (hb.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))

  have avoid_between {m : ℕ} {a b : ℕ} (hm : 0 < m) (ha : a ≤ b) :
      ((countAvoid m.primeFactors b).card:ℝ) = (countAvoid m.primeFactors a).card +
        (((Ioc a b).filter (fun k => Nat.Coprime k m)).card:ℝ) := by
    rw [avoid_eq hm,avoid_eq hm]
    norm_cast
    have he : Icc 1 b = Icc 1 a ∪ Ioc a b := by
      ext n
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    rw [he, filter_union, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    exact fun _ hu hv => (mem_Ioc.mp (mem_filter.mp hv).1).1.not_ge
      (mem_Icc.mp (mem_filter.mp hu).1).2

  /- Each prime at least 2^A pays for its own factor of 2^A.
  There are only finitely many smaller primes. -/

  have small_omega (A : ℕ) :
      ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m := by
    let t : ℕ := 2^A
    have ht : 0 < t := by unfold t; positivity
    refine ⟨t^t, pow_pos ht _, ?_⟩
    intro m hm
    let S := m.primeFactors.filter (fun r => r < t)
    let L := m.primeFactors.filter (fun r => ¬ r < t)
    have hs : S.card ≤ t := by
      simpa using card_le_card (show S ⊆ range t from
        fun _ hr => mem_range.mpr (mem_filter.mp hr).2)
    have hc : S.card + L.card = m.primeFactors.card := card_filter_add_card_filter_not ..
    have hl : t^L.card ≤ m := by
      calc
        _ = ∏ _ ∈ L, t := (prod_const _).symm
        _ ≤ ∏ r ∈ L, r := prod_le_prod' (fun _ hr => le_of_not_gt (mem_filter.mp hr).2)
        _ ≤ ∏ r ∈ m.primeFactors, r := prod_le_prod_of_subset_of_one_le' (filter_subset ..)
          (fun _ hr _ => (Nat.prime_of_mem_primeFactors hr).pos)
        _ ≤ _ := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    rw [← pow_mul, mul_comm, pow_mul, ← hc, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right ht hs) hl

  /- Coprime counts in a translated interval have a uniform square-root
  error for all moduli at most X^30. -/

  have gap_sieve :
      ∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
        (W:ℝ) * den m.primeFactors ≤
          (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X := by
    obtain ⟨C,hC,hω⟩ := small_omega 60
    refine ⟨2*C, by omega, ?_⟩
    intro X m B W _ hm hmx
    have hpow : (2:ℝ)^m.primeFactors.card ≤ (C:ℝ) * Real.sqrt X := by
      have hc : C ≤ C^60 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hC (by decide : 1 ≤ 60)
      have he : (Real.sqrt X)^60 = (X:ℝ)^30 := by
        rw [show (60:ℕ) = 2*30 by decide, pow_mul, Real.sq_sqrt (by positivity)]
      apply le_of_pow_le_pow_left₀ (by decide : (60:ℕ) ≠ 0) (by positivity)
      rw [mul_pow, he]
      exact_mod_cast (hω m hm).trans (Nat.mul_le_mul hc hmx)
    have hd : ∀ r ∈ m.primeFactors, Nat.Prime r := fun _ => Nat.prime_of_mem_primeFactors
    have left := (abs_le.mp (avoid_error hd B)).2
    have right := (abs_le.mp (avoid_error hd (B+W))).1
    rw [avoid_between hm (Nat.le_add_right B W), Nat.cast_add] at right
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [left, right, hpow]

  exact ⟨@den_pos, @den_le, @wt_nonneg, @den_bound, @mask_card, @small_omega, @gap_sieve⟩

open Filter in
/- A slowly growing parameter, estimates for sums over primes, and a common modulus for the small primes. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem numberScale :
    let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
    let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
    let Scale (p w : ℕ) : Prop :=
      (100000000 ≤ w) ∧
      (10 ≤ p) ∧
      ((w:ℝ)^5000 ≤ Real.log p) ∧
      ((Real.log (Real.log p))^200 ≤ w) ∧
      (10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)) ∧
      ((Real.log p)^10 ≤ p) ∧
      (w^5000 ≤ p)
    let level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊
    let raster (w : ℕ) := ∏ q ∈ Nat.primesLE (w^3200), q
    (∀ {p w : ℕ} (_s : Scale p w), 0 < w) ∧
    (∀ {p w : ℕ} (_s : Scale p w), 0 < p) ∧
    (∀ {p w : ℕ} (_s : Scale p w), 1 < (w:ℝ)) ∧
    (∀ {p w : ℕ} (_s : Scale p w), (100000000:ℝ) ≤ w) ∧
    (∀ {p w : ℕ} (_s : Scale p w), 1 < Real.log p) ∧
    (Filter.Tendsto level Filter.atTop Filter.atTop) ∧
    (∀ᶠ p : ℕ in Filter.atTop, Scale p (level p)) ∧
    (∀ {p w : ℕ} (_s : Scale p w), 1000000 ≤ log (log p)) ∧
    (∀ {p w : ℕ} (_s : Scale p w) {j : ℕ} (_hj : j ≤ 200), log (log p) ^ j ≤ w) ∧
    (∀ {X : ℕ} {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r) (_hu : ∀ r ∈ D, r ≤ X), wt D ≤ 2 * log X * (1 + log X)) ∧
    (∀ {p w m : ℕ} (_s : Scale p w) (_hm : 0 < m) (_hu : m ≤ p^30), 1 ≤ 50 * log (log p)^2 * den m.primeFactors) ∧
    (∀ {N w : ℕ} (_s : Scale N w), w^50000 ≤ N) ∧
    (∀ {N w : ℕ} {X : ℕ} (_s : Scale N w) (_hx : N ≤ X), ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X) ∧
    (∀ {p w : ℕ} (_s : Scale p w) {B : Finset ℕ}
        (_hb : B ⊆ Nat.primesLE p), (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w) ∧
    (∀ (w : ℕ), 1 ≤ raster w) ∧
    (∀ {w : ℕ} {q : ℕ} (_hp : q.Prime), q ∣ raster w ↔ q ≤ w^3200) ∧
    (∀ {N w : ℕ} (_s : Scale N w), (raster w)^100 ≤ N) := by
  intro den wt Scale level raster

  obtain ⟨den_pos, _, wt_nonneg, den_bound, _, _, _⟩ :
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 < den D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), den D ≤ 1) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 ≤ wt D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 1 ≤ (4+4*wt D)*den D) ∧
      (∀ {m : ℕ} (_hm : 0 < m), (2 ^ m.primeFactors.card)^4 ≤ 16^16*m) ∧
      (∀ (A : ℕ), ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
            (W:ℝ) * den m.primeFactors ≤
              (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X) := densityProducts

  have scale_wp {p w : ℕ} (s : Scale p w) : 0 < w := by have := s.1; omega

  have scale_pn {p w : ℕ} (s : Scale p w) : 0 < p := by have := s.2.1; omega

  have scale_w1 {p w : ℕ} (s : Scale p w) : 1 < (w:ℝ) := by exact_mod_cast (show 1 < w by have := s.1; omega)

  have scale_p1 {p w : ℕ} (s : Scale p w) : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by have := s.2.1; omega)

  have scale_wr {p w : ℕ} (s : Scale p w) : (100000000:ℝ) ≤ w := by exact_mod_cast s.1

  have scale_pr {p w : ℕ} (s : Scale p w) : (10:ℝ) ≤ p := by exact_mod_cast s.2.1

  have scale_lp {p w : ℕ} (s : Scale p w) : 1 < Real.log p :=
    lt_of_lt_of_le (one_lt_pow₀ (scale_w1 s) (by decide : (5000:ℕ) ≠ 0)) s.2.2.1

  have level_top : Tendsto level atTop atTop := by
    have h : Tendsto (fun p : ℕ => log (log p)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : (201:ℕ) ≠ 0)).comp h)

  have log_power (n : ℕ) (c : ℝ) :
      ∀ᶠ x : ℝ in atTop, c*(log x)^n ≤ x := by
    filter_upwards [eventually_gt_atTop (1:ℝ),
      ((tendsto_exp_div_pow_atTop n).comp tendsto_log_atTop).eventually
        (eventually_ge_atTop c)] with x hx he
    change c ≤ exp (log x) / (log x)^n at he
    rw [exp_log (zero_lt_one.trans hx)] at he
    exact (le_div_iff₀ (pow_pos (log_pos hx) _)).mp he

  have scale_eventually : ∀ᶠ p : ℕ in atTop, Scale p (level p) := by
    have hl : Tendsto (fun p : ℕ => log p) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun p : ℕ => log (log p)) atTop atTop := tendsto_log_atTop.comp hl
    filter_upwards [level_top.eventually (eventually_ge_atTop 100000000),eventually_ge_atTop 10,
      ht.eventually (eventually_ge_atTop 2),ht.eventually (log_power 2 (10^16 * 201^2)),
      hl.eventually (log_power (201*5000) 1),tendsto_natCast_atTop_atTop.eventually
        (log_power 10 1)] with p hw hp h2 hg hq hz
    let t := log (log p)
    let w := level p
    have htp : 2 ≤ t := h2
    have ht1 : 1 ≤ t := by linarith
    have wt : (w:ℝ) ≤ t^201 := Nat.floor_le (pow_nonneg (by linarith : 0 ≤ t) _)
    have hhi : (w:ℝ)^5000 ≤ log p := by
      have hh : 1 * t^(201*5000) ≤ log p := hq
      rw [one_mul, pow_mul] at hh
      exact (pow_le_pow_left₀ (by positivity) wt 5000).trans hh
    have hlo : t^200 ≤ w := by
      have hnear : t^201 < (w:ℝ) + 1 := Nat.lt_floor_add_one _
      rw [show (201:ℕ)=200+1 from rfl,pow_succ] at hnear
      have hge : 1 ≤ t^200 := one_le_pow₀ ht1
      exact le_of_not_gt fun h => by nlinarith only [h,hnear,hge,htp]
    have hgap : 10^16 * (log w)^2 ≤ t := by
      have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ level p by omega)
      have hlog := log_le_log (zero_lt_one.trans_le hw') wt
      rw [log_pow,Nat.cast_ofNat] at hlog
      calc
        _ ≤ 10^16 * (201*log t)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (log_nonneg hw') hlog 2) (by positivity)
        _ = (10^16 * 201^2) * (log t)^2 := by ring
        _ ≤ _ := hg
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have small : (log p)^10 ≤ (p:ℝ) := by simpa using hz
    exact ⟨hw,hp,hhi,hlo,hgap,small,(Nat.cast_le (α:=ℝ)).mp (by rw [Nat.cast_pow];exact hhi.trans (Real.log_le_self hp0.le))⟩

  have logw1 {p w : ℕ} (s : Scale p w) : 1 ≤ log w := by
    rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast (scale_wp s))]
    linarith [(scale_wr s),Real.exp_one_lt_three]

  have llarge {p w : ℕ} (s : Scale p w) : 1000000 ≤ log (log p) := by
    have h := s.2.2.2.2.1
    have ha := logw1 s
    nlinarith only [h,ha]

  have lpow {p w : ℕ} (s : Scale p w) {j : ℕ} (hj : j ≤ 200) :
      log (log p) ^ j ≤ w :=
    (pow_le_pow_right₀ (by linarith [llarge s] : 1 ≤ log (log p)) hj).trans s.2.2.2.1

  have lmul {p w : ℕ} (s : Scale p w) {j : ℕ} (hj : j ≤ 199) :
      1000000 * log (log p)^j ≤ w := by
    have hl := llarge s
    have hx := lpow s (show j+1 ≤ 200 by omega)
    rw [pow_succ'] at hx
    exact le_trans (mul_le_mul_of_nonneg_right hl (pow_nonneg (by linarith) _)) hx

  have wt_one {r : ℕ} (hr : r.Prime) :
      log r / ((r:ℝ)-1) ≤ 2 * log r * (r:ℝ)⁻¹ := by
    have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
    have ha : 0 < (r:ℝ)-1 := by linarith
    have hb : 0 < (r:ℝ) := by linarith
    rw [← div_eq_mul_inv,div_le_div_iff₀ ha hb]
    nlinarith [log_natCast_nonneg r]

  have wt_cap {X : ℕ} {D : Finset ℕ} (h : ∀ r ∈ D, Nat.Prime r) (hu : ∀ r ∈ D, r ≤ X) :
      wt D ≤ 2 * log X * (1 + log X) := by
    calc
      wt D ≤ ∑ r ∈ D, 2 * log X * (r:ℝ)⁻¹ := by
        refine sum_le_sum fun r hr => (wt_one (h r hr)).trans ?_
        have : 0 < r := (h r hr).pos
        gcongr
        exact hu r hr
      _ = 2 * log X * (∑ r ∈ D, (r:ℝ)⁻¹) := by rw [mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (log_natCast_nonneg X))
        refine le_trans ?_ (harmonic_le_one_add_log X)
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun r hr => mem_Icc.mpr ⟨(h r hr).pos,hu r hr⟩) (fun _ _ _ => by positivity)

  have log_rad {m : ℕ} (hm : 0 < m) : (∑ r ∈ m.primeFactors, log r) ≤ log m := by
    rw [← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hr).ne_zero),
      ← Nat.cast_prod]
    apply log_le_log
    · exact_mod_cast prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)
    · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

  have wt_poly {p w m : ℕ} (s : Scale p w) (hm : 0 < m) (hu : m ≤ p^30) :
      wt m.primeFactors ≤ 10 * log (log p)^2 := by
    let X := ⌊log p⌋₊
    have hl : 0 < log p := by linarith [(scale_lp s)]
    have hL := llarge s
    have hX : 0 < X := Nat.floor_pos.mpr (scale_lp s).le
    have hs : log X ≤ log (log p) := log_le_log (by positivity) (Nat.floor_le hl.le)
    let a := m.primeFactors.filter (fun r => r ≤ X)
    let b := m.primeFactors.filter (fun r => ¬ r ≤ X)
    have h1 : wt a ≤ 2 * log (log p) * (1+log (log p)) := by
      refine (wt_cap (D:=a) (X:=X) (fun _ hr =>
        Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1) (fun _ hr => (mem_filter.mp hr).2)).trans ?_
      have ha := log_natCast_nonneg X
      gcongr
    have h2 : wt b ≤ 60 := by
      calc
        wt b ≤ ∑ r ∈ b, 2 * log r / log p := by
          refine sum_le_sum fun r hr => ?_
          obtain ⟨hrm,hrx⟩ := mem_filter.mp hr
          have hy : log p < r := Nat.floor_lt (by positivity) |>.mp (not_le.mp hrx)
          refine (wt_one (Nat.prime_of_mem_primeFactors hrm)).trans ?_
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (log_natCast_nonneg r)) hl hy.le
        _ = 2 * (∑ r ∈ b, log r) / log p := by rw [← sum_div, mul_sum]
        _ ≤ 60 := by
          rw [div_le_iff₀ hl]
          have hsum : (∑ r ∈ b, log r) ≤ log m :=
            (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
              (fun r _ _ => log_natCast_nonneg r)).trans (log_rad hm)
          have hlog := log_le_log (Nat.cast_pos.mpr hm : (0:ℝ) < m) (by exact_mod_cast hu : (m:ℝ) ≤ p^30)
          rw [Real.log_pow] at hlog
          norm_num at hlog
          linarith
    have he : wt m.primeFactors = wt a + wt b := by
      unfold wt a b
      exact (sum_filter_add_sum_filter_not ..).symm
    rw [he]
    nlinarith only [h1,h2,hL]

  have den_poly {p w m : ℕ} (s : Scale p w) (hm : 0 < m) (hu : m ≤ p^30) :
      1 ≤ 50 * log (log p)^2 * den m.primeFactors := by
    have h : ∀ r ∈ m.primeFactors, Nat.Prime r := fun _ => Nat.prime_of_mem_primeFactors
    refine (den_bound h).trans (mul_le_mul_of_nonneg_right ?_ (den_pos h).le)
    nlinarith only [wt_poly s hm hu, llarge s]

  have log_power_bound {N w : ℕ} (s : Scale N w) : w^50000 ≤ N := by
    have h := (pow_le_pow_left₀ (by positivity) s.2.2.1 10).trans s.2.2.2.2.2.1
    rw [← pow_mul] at h
    exact (Nat.cast_le (α:=ℝ)).mp ((Nat.cast_pow _ _).le.trans h)

  have prime_bound {N w : ℕ} {X : ℕ} (s : Scale N w) (hx : N ≤ X) :
      ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X := by
    have hn := (scale_lp s)
    have hxr : (N:ℝ) ≤ X := by exact_mod_cast hx
    have hp := (scale_p1 s).trans_le hxr
    have hπ := Chebyshev.pi_le_log4_mul_div hp
    rw [Nat.floor_natCast, log_sqrt (by positivity)] at hπ
    have hl : log N ≤ log X := log_le_log (by linarith [(scale_p1 s)]) hxr
    have h0 := zero_lt_one.trans (hn.trans_le hl)
    have hs : √(X:ℝ) * log N ≤ X := by
      have hu := (pow_le_pow_right₀ (scale_lp s).le (by decide : 2 ≤ 10)).trans s.2.2.2.2.2.1
      nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) X), hu.trans hxr,
        sq_nonneg (√(X:ℝ) - log N)]
    calc
      _ ≤ (log 4 * X / (log X / 2) + √(X:ℝ)) * log N := by
        rw [Nat.primesLE_card_eq_primeCounting]
        exact mul_le_mul_of_nonneg_right hπ (zero_lt_one.trans hn).le
      _ ≤ log 4 * X / (log X / 2) * log X + √(X:ℝ) * log N := by
        rw [add_mul];gcongr
      _ = 2 * log 4 * X + √(X:ℝ) * log N := by field_simp
      _ ≤ _ := by
        have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
        linarith only [hs,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) X)]

  have inv_sum {p w : ℕ} (s : Scale p w) {B : Finset ℕ}
      (hb : B ⊆ Nat.primesLE p) : (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w := by
    have hl : 0 < log p := zero_lt_one.trans (scale_lp s)
    have hpr : ∀ r ∈ B, Nat.Prime r := fun _ h => Nat.prime_of_mem_primesLE (hb h)
    have hd := den_pos hpr
    have hx : 0 < 4 + 4*wt B := by linarith [wt_nonneg hpr]
    have hlog := log_le_log (by norm_num) (den_bound hpr)
    rw [log_one,log_mul hx.ne' hd.ne'] at hlog
    have hr : ∀ r ∈ B, 0 < 1 - 1/(r:ℝ) := by
      intro r h
      have h1 : 1 < (r:ℝ) := by exact_mod_cast (hpr r h).one_lt
      exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<r)).mpr h1)
    have hm : (∑ r ∈ B, 1/(r:ℝ)) ≤ -log (den B) := by
      unfold den; rw [log_prod (fun r h => (hr r h).ne'),← sum_neg_distrib]
      exact sum_le_sum fun r h => by linarith only [log_le_sub_one_of_pos (hr r h)]
    have hcap : 4 + 4*wt B ≤ 100 * (log p)^2 := by
      have hh := wt_cap (X:=p) hpr fun _ h => Nat.le_of_mem_primesLE (hb h)
      nlinarith only [(scale_lp s),hh]
    have h1 := log_le_log hx hcap
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at h1
    have h2 := lmul s (show 1 ≤ 199 by decide)
    rw [pow_one] at h2
    linarith only [(scale_wr s),h1,h2,hm,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

  have raster_pos (w : ℕ) : 1 ≤ raster w :=
    prod_pos fun _ h => (Nat.prime_of_mem_primesLE h).pos

  have raster_dvd {w : ℕ} {q : ℕ} (hp : q.Prime) : q ∣ raster w ↔ q ≤ w^3200 := by
    constructor
    · intro hd
      obtain ⟨r,hr,hq⟩ := (hp.prime.dvd_finsetProd_iff (S:=Nat.primesLE (w^3200))
        (fun r => r)).mp hd
      rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primesLE hr)).mp hq]
      exact Nat.le_of_mem_primesLE hr
    intro hl
    exact dvd_prod_of_mem (fun r => r) (Nat.mem_primesLE.mpr ⟨hl,hp⟩)

  have raster_bound {N w : ℕ} (s : Scale N w) : (raster w)^100 ≤ N := by
    have hw := (scale_wp s)
    have hp : 0 < raster w := raster_pos w
    have h0 := (scale_pn s)
    have hmax : raster w ≤ (w^3200)^(w^3200) := calc
      _ ≤ ∏ _ ∈ Nat.primesLE (w^3200), w^3200 := prod_le_prod' fun _ h => Nat.le_of_mem_primesLE h
      _ ≤ _ := by
        rw [prod_const]
        have ht : Nat.primesLE (w^3200) ⊆ Icc 1 (w^3200) :=
          fun _ h => mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h⟩
        exact Nat.pow_le_pow_right (by positivity) ((card_le_card ht).trans (by simp))
    have hl := Real.log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)<raster w) (Nat.cast_le.mpr hmax)
    rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow] at hl
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Nat.cast_pow,log_pow]
    push_cast at hl ⊢
    refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 100)).trans ?_
    refine le_trans ?_ s.2.2.1
    calc
      _ ≤ (w:ℝ) * ((w:ℝ)^3200 * ((w:ℝ)*w)) := by
        have h := Real.log_le_self (Nat.cast_nonneg (α:=ℝ) w)
        have h' := (scale_wr s)
        have : 0 ≤ log w := (logw1 s).trans' (by norm_num)
        gcongr <;> linarith
      _ = (w:ℝ)^3203 := by ring
      _ ≤ _ := pow_le_pow_right₀ (scale_w1 s).le (by decide)

  exact ⟨@scale_wp, @scale_pn, @scale_w1, @scale_wr, @scale_lp, @level_top, @scale_eventually, @llarge, @lpow, @wt_cap, @den_poly, @log_power_bound, @prime_bound, @inv_sum, @raster_pos, @raster_dvd, @raster_bound⟩

/- On an interval containing W odd numbers the sum of (v / phi(v))^2 - 1 over these numbers is less than W up to a small error. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem oddCosts :
    let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
    let cost (v : ℕ) : ℝ := (den v.primeFactors)⁻¹ ^ 2 - 1
    (∀ (v : ℕ), 0 ≤ cost v) ∧
    (∀ {X W Z : ℕ} (_hx : 1 ≤ X) (_hw : 1 ≤ W) (_h : X+2*W ≤ Z), (∑ v ∈ (Ioc X (X+2*W)).filter (fun v => ¬2 ∣ v), cost v) ≤
          0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2) := by
  intro den cost

  let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
  let Scale (p w : ℕ) : Prop :=
    (100000000 ≤ w) ∧
    (10 ≤ p) ∧
    ((w:ℝ)^5000 ≤ Real.log p) ∧
    ((Real.log (Real.log p))^200 ≤ w) ∧
    (10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)) ∧
    ((Real.log p)^10 ≤ p) ∧
    (w^5000 ≤ p)
  let level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊
  let raster (w : ℕ) := ∏ q ∈ Nat.primesLE (w^3200), q
  let amp (p : ℕ) : ℝ := (1 - 1/(p:ℝ))⁻¹ ^ 2
  let avg (p : ℕ) : ℝ := 1 + (amp p - 1) / (p:ℝ)
  let curve (k : ℕ) : ℝ := 1 + 1/((k:ℝ)-3)

  -- This telescopes on the odd integers starting at nine.
  let odds (X W : ℕ) := (Ioc X (X+2*W)).filter fun v => ¬2 ∣ v
  let weight (D : Finset ℕ) (v : ℕ) : ℝ := ∏ p ∈ D, if p ∣ v then amp p else 1
  let sample (D : Finset ℕ) (X W d : ℕ) : ℝ :=
    ∑ v ∈ (odds X W).filter (fun v => d ∣ v), weight D v

  obtain ⟨den_pos, den_le, _, den_bound, _, _, _⟩ :
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 < den D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), den D ≤ 1) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 ≤ wt D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 1 ≤ (4+4*wt D)*den D) ∧
      (∀ {m : ℕ} (_hm : 0 < m), (2 ^ m.primeFactors.card)^4 ≤ 16^16*m) ∧
      (∀ (A : ℕ), ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
            (W:ℝ) * den m.primeFactors ≤
              (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X) := densityProducts

  obtain ⟨_, _, _, _, _, _, _, _, _, wt_cap, _, _, _, _, _, _, _⟩ :
      (∀ {p w : ℕ} (_s : Scale p w), 0 < w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 0 < p) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < (w:ℝ)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), (100000000:ℝ) ≤ w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < Real.log p) ∧
      (Filter.Tendsto level Filter.atTop Filter.atTop) ∧
      (∀ᶠ p : ℕ in Filter.atTop, Scale p (level p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1000000 ≤ log (log p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {j : ℕ} (_hj : j ≤ 200), log (log p) ^ j ≤ w) ∧
      (∀ {X : ℕ} {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r) (_hu : ∀ r ∈ D, r ≤ X), wt D ≤ 2 * log X * (1 + log X)) ∧
      (∀ {p w m : ℕ} (_s : Scale p w) (_hm : 0 < m) (_hu : m ≤ p^30), 1 ≤ 50 * log (log p)^2 * den m.primeFactors) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^50000 ≤ N) ∧
      (∀ {N w : ℕ} {X : ℕ} (_s : Scale N w) (_hx : N ≤ X), ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {B : Finset ℕ}
          (_hb : B ⊆ Nat.primesLE p), (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w) ∧
      (∀ (w : ℕ), 1 ≤ raster w) ∧
      (∀ {w : ℕ} {q : ℕ} (_hp : q.Prime), q ∣ raster w ↔ q ≤ w^3200) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (raster w)^100 ≤ N) := numberScale

  have amp_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ amp p := by
    have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p from hp)
    apply one_le_pow₀
    exact one_le_inv_iff₀.mpr ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr h),
      sub_le_self _ (by positivity)⟩

  have avg_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ avg p :=
    le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (amp_one hp)) (by positivity))

  have avg_step {p : ℕ} (hp : 9 ≤ p) : avg p * curve (p+2) ≤ curve p := by
    have h : (9:ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hp3 : 0 < (p:ℝ)-3 := by linarith
    unfold avg amp curve
    rw [show 1 - 1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp,
      inv_div, Nat.cast_add, Nat.cast_ofNat, show (p:ℝ)+2-3 = p-1 by ring]
    field_simp
    linarith only [mul_nonneg hp0.le (show 0 ≤ 3*(p:ℝ)-1 by linarith)]

  have avg_tail (D : Finset ℕ) (k : ℕ) (hk : 9 ≤ k)
      (hd : ∀ p ∈ D, k ≤ p ∧ ¬2 ∣ p) : (∏ p ∈ D, avg p) ≤ curve k := by
    induction D using Finset.induction_on_min generalizing k with
    | empty =>
      rw [prod_empty]
      have h : (9:ℝ) ≤ k := by exact_mod_cast hk
      exact le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))
    | insert p D hl ih =>
      obtain ⟨hkp,hpo⟩ := hd p (mem_insert_self ..)
      have hrest : ∀ r ∈ D, p+2 ≤ r ∧ ¬2 ∣ r := by
        intro r hr
        have ho := (hd r (mem_insert_of_mem hr)).2
        have := hl r hr
        exact ⟨by omega,ho⟩
      rw [prod_insert (show p ∉ D from fun h => (hl p h).false)]
      have hp := hk.trans hkp
      refine (mul_le_mul_of_nonneg_left (ih (p+2) (by omega) hrest)
        (zero_le_one.trans (avg_one (by omega)))).trans ((avg_step hp).trans ?_)
      have h : (9:ℝ) ≤ k := by exact_mod_cast hk
      unfold curve
      apply add_le_add le_rfl
      exact one_div_le_one_div_of_le (by linarith) (sub_le_sub (Nat.cast_le.mpr hkp) le_rfl)

  have avg_bound {D : Finset ℕ} (hd : ∀ p ∈ D, 2 ≤ p ∧ ¬2 ∣ p) :
      (∏ p ∈ D, avg p) ≤ 1.96 := by
    let T := D.filter fun p => 9 ≤ p
    have hT : (∏ p ∈ T, avg p) ≤ curve 9 := by
      apply avg_tail _ _ le_rfl
      intro p hp
      exact ⟨(mem_filter.mp hp).2,(hd p (mem_filter.mp hp).1).2⟩
    have hs : D ⊆ insert 3 (insert 5 (insert 7 T)) := by
      intro p hp
      obtain ⟨h2,ho⟩ := hd p hp
      simp only [mem_insert,T,mem_filter,hp,true_and]
      omega
    have ha : (∏ p ∈ D, avg p) ≤ ∏ p ∈ insert 3 (insert 5 (insert 7 T)), avg p := by
      apply prod_le_prod_of_subset_of_one_le hs
      · exact fun p hp => zero_le_one.trans (avg_one (hd p hp).1)
      intro p hp _
      apply avg_one
      simp only [mem_insert,T,mem_filter] at hp
      omega
    refine ha.trans ?_
    rw [prod_insert (by norm_num [T]), prod_insert (by norm_num [T]),
      prod_insert (by norm_num [T])]
    norm_num [curve,avg,amp] at hT ⊢
    linarith only [hT]

  have cost_nonneg (v : ℕ) : 0 ≤ cost v := by
    have hp : ∀ r ∈ v.primeFactors, Nat.Prime r := fun _ => Nat.prime_of_mem_primeFactors
    exact sub_nonneg.mpr (one_le_pow₀ ((one_le_inv₀ (den_pos hp)).mpr (den_le hp)))

  have odds_lower (X W : ℕ) : W ≤ (odds X W).card := by
    refine (card_range W).symm.le.trans ?_
    apply card_le_card_of_injOn (fun i => X+2*i+1+X%2)
    · intro i hi
      have := mem_range.mp hi
      change X+2*i+1+X%2 ∈ odds X W
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),by omega⟩
    · intro i _ j _ h
      dsimp at h
      omega

  -- The odd multiples of d are spaced at least 2d apart.

  have spaced (X W d : ℕ) (ho : ¬2 ∣ d) :
      ((odds X W).filter fun v => d ∣ v).card ≤ W/d+1 := by
    let T := (odds X W).filter fun v => d ∣ v
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with h|h
    · simp [h]
    let a := T.min' h
    have ha : a ∈ T := min'_mem _ h
    obtain ⟨ha,had⟩ := mem_filter.mp ha
    obtain ⟨ha,hao⟩ := mem_filter.mp ha
    have hal := (mem_Ioc.mp ha).1
    have hd : 0 < d := by omega
    have hs : T ⊆ (range (W/d+1)).image (fun k => a+2*d*k) := by
      intro v hv
      have hav : a ≤ v := min'_le _ _ hv
      obtain ⟨hv,hvd⟩ := mem_filter.mp hv
      obtain ⟨hv,hvo⟩ := mem_filter.mp hv
      have hvu := (mem_Ioc.mp hv).2
      obtain ⟨k,hk⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).mul_dvd_of_dvd_of_dvd
        (show 2 ∣ v-a by omega) (Nat.dvd_sub hvd had)
      refine mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le ?_),by omega⟩
      apply (Nat.le_div_iff_mul_le hd).mpr
      linarith only [show 2*d*k ≤ 2*W by omega]
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

  have sample_insert {D : Finset ℕ} {p d : ℕ} (hD : p ∉ D)
      (hc : p.Coprime d) (X W : ℕ) :
      sample (insert p D) X W d = sample D X W d + (amp p - 1) * sample D X W (p*d) := by
    unfold sample
    simp only [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have he : p*d ∣ v ↔ d ∣ v ∧ p ∣ v :=
      ⟨fun h => ⟨(dvd_mul_left d p).trans h,(dvd_mul_right p d).trans h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.2 h.1⟩
    by_cases hd : d ∣ v <;> by_cases hp : p ∣ v <;>
      simp [weight,prod_insert hD,he,hd,hp]
    ring

  have sample_bound (X W d : ℕ) (ho : ¬2 ∣ d) (D : Finset ℕ)
      (hD : ∀ p ∈ D, Nat.Prime p ∧ ¬2 ∣ p ∧ ¬p ∣ d) :
      sample D X W d ≤ (W:ℝ)/d * (∏ p ∈ D, avg p) + ∏ p ∈ D, amp p := by
    induction D using Finset.induction_on generalizing d with
    | empty =>
      simp only [sample,weight,prod_empty,sum_const,nsmul_eq_mul,mul_one]
      refine (Nat.cast_le.mpr (spaced X W d ho)).trans ?_
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add Nat.cast_div_le le_rfl
    | @insert p D hpD ih =>
      obtain ⟨hp,hpo,hpd⟩ := hD p (mem_insert_self ..)
      have hd := fun q (hq : q ∈ D) => hD q (mem_insert_of_mem hq)
      have h1 := ih d ho hd
      have h2 := ih (p*d) (Nat.prime_two.not_dvd_mul hpo ho) (by
        intro q hq
        obtain ⟨hq',hqo,hqd⟩ := hd q hq
        refine ⟨hq',hqo,hq'.not_dvd_mul ?_ hqd⟩
        intro he
        exact hpD ((Nat.prime_dvd_prime_iff_eq hq' hp).mp he ▸ hq))
      rw [sample_insert hpD (hp.coprime_iff_not_dvd.mpr hpd),prod_insert hpD,prod_insert hpD]
      refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2
        (sub_nonneg.mpr (amp_one hp.two_le)))).trans ?_
      unfold avg; rw [Nat.cast_mul,← div_div]
      exact le_of_eq (by ring)

  have amp_prod (D : Finset ℕ) : (∏ p ∈ D, amp p) = (den D)⁻¹ ^ 2 := by
    simp only [amp,den,prod_pow,prod_inv_distrib]

  have amp_bound {Z : ℕ} {D : Finset ℕ} (hd : ∀ p ∈ D, Nat.Prime p)
      (hu : ∀ p ∈ D, p ≤ Z) :
      (∏ p ∈ D, amp p) ≤ (10+10*log Z*(1+log Z))^2 := by
    have hl := log_natCast_nonneg Z
    rw [amp_prod]
    apply pow_le_pow_left₀ (inv_nonneg.mpr (den_pos hd).le)
    rw [← one_div,div_le_iff₀ (den_pos hd)]
    refine (den_bound hd).trans (mul_le_mul_of_nonneg_right ?_ (den_pos hd).le)
    nlinarith only [wt_cap hd hu,hl]

  have odd_cost {X W Z : ℕ} (hx : 1 ≤ X) (hw : 1 ≤ W) (h : X+2*W ≤ Z) :
      (∑ v ∈ (Ioc X (X+2*W)).filter (fun v => ¬2 ∣ v), cost v) ≤
        0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2 := by
    let D := (Nat.primesLE Z).filter fun p => ¬2 ∣ p
    have hd : ∀ p ∈ D, Nat.Prime p :=
      fun _ hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    have ha := avg_bound (D:=D) (fun p hp => ⟨(hd p hp).two_le,(mem_filter.mp hp).2⟩)
    have hb := amp_bound (Z:=Z) hd (fun _ hp => Nat.le_of_mem_primesLE (mem_filter.mp hp).1)
    have hs := sample_bound X W 1 Nat.prime_two.not_dvd_one D
      (fun p hp => ⟨hd p hp,(mem_filter.mp hp).2,(hd p hp).not_dvd_one⟩)
    simp only [sample,one_dvd,filter_true,Nat.cast_one,div_one] at hs
    have he : (∑ v ∈ odds X W, cost v) =
        (∑ v ∈ odds X W, weight D v) - ((odds X W).card:ℝ) := by
      have he (v : ℕ) (hv : v ∈ odds X W) : cost v = weight D v - 1 := by
        obtain ⟨hi,ho⟩ := mem_filter.mp hv
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
        have hn : 0 < v := lt_trans (show 0 < X from hx) hl
        have hf : D.filter (fun p => p ∣ v) = v.primeFactors := by
          ext p
          simp only [D,mem_filter,Nat.mem_primeFactors,Nat.mem_primesLE]
          exact ⟨fun h => ⟨h.1.1.2,h.2,hn.ne'⟩,
            fun hp => ⟨⟨⟨(Nat.le_of_dvd hn hp.2.1).trans (hu.trans h),hp.1⟩,
              fun he => ho (he.trans hp.2.1)⟩,hp.2.1⟩⟩
        unfold weight cost; rw [← prod_filter,hf,amp_prod]
      rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    rw [show (Ioc X (X+2*W)).filter (fun v => ¬2 ∣ v) = odds X W from rfl,he]
    have hW : (0:ℝ) < W := Nat.cast_pos.mpr hw
    linarith only [hs,hb,mul_le_mul_of_nonneg_left ha hW.le,
      Nat.cast_le (α:=ℝ) |>.mpr (odds_lower X W)]

  exact ⟨@cost_nonneg, @odd_cost⟩

/- Polynomial control on the largest value, tail bounds at the chosen scale, and a count of possible least prime factors. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem earlyBounds :
    let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
    let val (n:ℕ) := a (n+1)
    let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
    let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
    let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
    let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
    let Scale (p w : ℕ) : Prop :=
      (100000000 ≤ w) ∧
      (10 ≤ p) ∧
      ((w:ℝ)^5000 ≤ Real.log p) ∧
      ((Real.log (Real.log p))^200 ≤ w) ∧
      (10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)) ∧
      ((Real.log p)^10 ≤ p) ∧
      (w^5000 ≤ p)
    let raster (w : ℕ) := ∏ q ∈ Nat.primesLE (w^3200), q
    let pay (X : ℕ) := (Icc 1 X).sup fun m => 2^m.primeFactors.card
    let routes (X : ℕ) := insert 1 (Nat.primesLE X.sqrt)
    (∃ B : ℕ, ∀ N ≥ B, ∀ i ≤ N, val i ≤ N^6) ∧
    (∃ B : ℕ, ∀ N w : ℕ, Scale N w → B ≤ w →
        w^62*(outliers (w^1152) (w^320) N).card ≤ N ∧ w*(excess (w^36) N).card ≤ N) ∧
    (∀ {N w : ℕ} (_s : Scale N w), w^62*(Nat.primesLE (w^1152*N)).card ≤ N) ∧
    (∀ {m X : ℕ} (_hm : 1 ≤ m) (_hu : m ≤ X), m.primeFactors.card < pay X) ∧
    (∀ {N w : ℕ} (_s : Scale N w), w^62*(raster w*(routes (w^1152*N)).card*(3*pay (w^1152*N))) ≤ N) ∧
    (∀ {N w : ℕ} (_s : Scale N w), (w:ℝ)^62*(2*((w^1152*N:ℕ):ℝ) * ((w:ℝ)^320 / √((w^3200:ℕ):ℝ)) *
          (∑ r ∈ routes (w^1152*N), 1/(r:ℝ))) ≤ N) := by
  intro J val excess touched hot outliers Scale raster pay routes

  let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
  let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let used (N : ℕ) := (range N).image val
  let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
  let mask (n : ℕ) := val n * val (n+1) * val (n+2)
  let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
  let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
  let Small (n M : ℕ) := ∃ r, 0 < r ∧ r ≤ M ∧ Fits n r
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let spikes (X t : ℕ) := (Icc 1 X).filter fun v => (t:ℝ) < J v ^ 6
  let Tight : Prop := ∀ A : ℕ, ∃ K B : ℕ, 1 ≤ K ∧ ∀ N ≥ B, A*(excess K N).card ≤ N
  let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
  let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
  let level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊

  obtain ⟨sievePositive, J_one, _, _, _, _, _⟩ :
      (∀ {p : ℕ} (_hp : Nat.Prime p), 0 < 1 - 1 / Real.sqrt p) ∧
      (∀ (m : ℕ), 1 ≤ J m) ∧
      (∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b), J (a*b) ≤ J a * J b) ∧
      (∀ {m : ℕ} (_hm : 0 < m) (T : ℕ), (T:ℝ) ≤ J m ^ 2 * (((Icc 1 T).filter fun v => v.Coprime m).card:ℝ)) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ,
          (∑ v ∈ Icc 1 X, (∏ p ∈ v.primeFactors, (1 - 1 / Real.sqrt p)⁻¹) ^ (24:ℕ)) ≤ C * X) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + m.primeFactors.card) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + 2 * Real.sqrt m) := primeSieve

  obtain ⟨_, _, _, _, _, initial, pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, factors, _, clash_le, one_fits, hit_fits, _, val_gt_one, _, _, mixed⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  obtain ⟨_, small_bound, touched_card, spike_count, hot_card, uniform_bound, _⟩ :
      (∀ {n t : ℕ} (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), J (mask n)^2 ≤ (t:ℝ)) ∧
      (∀ {n M t N : ℕ} (_hn : n+3 < N) (_hs : Small n M)
          (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), val (n+3) ≤ M*(t*N+1)) ∧
      (∀ (D : Finset ℕ) (r : ℕ), (touched D r).card ≤ r * D.card) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X t : ℕ, t^4*(spikes X t).card ≤ C*X) ∧
      (∀ (K t N : ℕ), (hot K t N).card ≤ (excess K N).card + (spikes (K*N) t).card) ∧
      (∀ {N C : ℕ} (_hn : 1 ≤ N) (_hc : ∀ X u, u^4*(spikes X u).card ≤ C*X)
          (t : ℕ) (_ht : 12^9 ≤ t), t*(excess (t^18) N).card ≤ 2*(6*C+20)*N) ∧
      (Tight) := tailBound

  obtain ⟨_, _, _, _, mask_card, small_omega, _⟩ :
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 < den D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), den D ≤ 1) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 ≤ wt D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 1 ≤ (4+4*wt D)*den D) ∧
      (∀ {m : ℕ} (_hm : 0 < m), (2 ^ m.primeFactors.card)^4 ≤ 16^16*m) ∧
      (∀ (A : ℕ), ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
            (W:ℝ) * den m.primeFactors ≤
              (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X) := densityProducts

  obtain ⟨scale_wp, scale_pn, scale_w1, scale_wr, _, _, _, _, _, _, _, log_power_bound, prime_bound, inv_sum, raster_pos, _, raster_bound⟩ :
      (∀ {p w : ℕ} (_s : Scale p w), 0 < w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 0 < p) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < (w:ℝ)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), (100000000:ℝ) ≤ w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < Real.log p) ∧
      (Filter.Tendsto level Filter.atTop Filter.atTop) ∧
      (∀ᶠ p : ℕ in Filter.atTop, Scale p (level p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1000000 ≤ log (log p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {j : ℕ} (_hj : j ≤ 200), log (log p) ^ j ≤ w) ∧
      (∀ {X : ℕ} {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r) (_hu : ∀ r ∈ D, r ≤ X), wt D ≤ 2 * log X * (1 + log X)) ∧
      (∀ {p w m : ℕ} (_s : Scale p w) (_hm : 0 < m) (_hu : m ≤ p^30), 1 ≤ 50 * log (log p)^2 * den m.primeFactors) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^50000 ≤ N) ∧
      (∀ {N w : ℕ} {X : ℕ} (_s : Scale N w) (_hx : N ≤ X), ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {B : Finset ℕ}
          (_hb : B ⊆ Nat.primesLE p), (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w) ∧
      (∀ (w : ℕ), 1 ≤ raster w) ∧
      (∀ {w : ℕ} {q : ℕ} (_hp : q.Prime), q ∣ raster w ↔ q ≤ w^3200) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (raster w)^100 ≤ N) := numberScale

  have poly_J (v : ℕ) :
      J v ^ 6 ≤ (((2 ^ v.primeFactors.card)^12 : ℕ) : ℝ) := by
    have hf : J v ≤ ∏ _ ∈ v.primeFactors, (4 : ℝ) := by
      apply prod_le_prod
      · exact fun _ h => (inv_pos.mpr (sievePositive (Nat.prime_of_mem_primeFactors h))).le
      intro p h
      have hp := Nat.prime_of_mem_primeFactors h
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hr : (4 : ℝ) / 3 ≤ Real.sqrt p :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      have hu : 1 / Real.sqrt p ≤ 3/4 :=
        (div_le_iff₀ (by linarith : 0 < Real.sqrt p)).mpr (by linarith)
      exact (inv_le_iff_one_le_mul₀ (sievePositive hp)).mpr (by linarith)
    rw [prod_const, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2, pow_mul] at hf
    have he := pow_le_pow_left₀ (zero_le_one.trans (J_one v)) hf 6
    rw [← pow_mul] at he
    push_cast
    exact he

  /- Bound each prime at its first appearance, then use any prime factor
  of the preceding middle term to give a candidate in a clean triple. -/

  have poly_prefix {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t)
      (h : ∀ j ≤ N, J (val j)^6 ≤ (t:ℝ)) :
      ∀ i ≤ N, val i ≤ (t*(N+1)+1)^2 := by
    let L := t*(N+1)+1
    have hL : 3 ≤ L := by
      have := Nat.le_mul_of_pos_left (N+1) ht
      unfold L
      omega
    have seed (i : ℕ) (hi : i < 3) : val i ≤ L := by
      interval_cases i
      · rw [initial.1]; omega
      · rw [initial.2.1]; omega
      · rw [initial.2.2]; omega
    have estimate (n r : ℕ) (hn : n+3 ≤ N) (hs : Small n r) :
        val (n+3) ≤ r*L :=
      small_bound (t:=t) (N:=N+1) (by omega) hs (fun j _ hj => h j (by omega))
    have fresh (i p : ℕ) (hi : i ≤ N) (hp : p.Prime) (hd : p ∣ val i)
        (he : ∀ k < i, ¬p ∣ val k) : p ≤ L := by
      by_cases hi' : i < 3
      · exact (Nat.le_of_dvd (pos _) hd).trans (seed i hi')
      obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3, by omega⟩
      by_cases hc : conflict n = 0
      · obtain ⟨r,hr,hrm,hpr,_⟩ := mixed hp hd he hc
        have hb := estimate n r hi ⟨r,hr.pos,le_rfl,hit_fits hc hr hrm⟩
        rw [hpr,mul_comm r] at hb
        exact Nat.le_of_mul_le_mul_right hb hr.pos
      have hf := one_fits (show conflict n = 1 by have := clash_le n; omega)
      have hb := estimate n 1 hi ⟨1,by decide,le_rfl,hf⟩
      rw [one_mul] at hb
      exact (Nat.le_of_dvd (pos _) hd).trans hb
    have prime_cap (j p : ℕ) (hj : j ≤ N) (hp : p.Prime) (hd : p ∣ val j) : p ≤ L := by
      have ex : ∃ i, p ∣ val i := ⟨j,hd⟩
      exact fresh (Nat.find ex) p ((Nat.find_min' ex hd).trans hj) hp (Nat.find_spec ex)
        (fun _ hk => Nat.find_min ex hk)
    intro i hi
    change val i ≤ L^2
    rw [sq]
    by_cases hi' : i < 3
    · exact (seed i hi').trans (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3, by omega⟩
    apply estimate n L hi
    by_cases hc : conflict n = 0
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (val_gt_one (j:=n+1) (by omega)).ne'
      exact ⟨p,hp.pos,prime_cap _ p (by omega) hp hd,hit_fits hc hp
        ((factors hp).mpr (.inr (.inl hd)))⟩
    exact ⟨1,by decide,by omega,one_fits (by have := clash_le n; omega)⟩

  /- Maximize the integer majorant for J^6 on the prefix. Applying the
  prefix bound to that maximizer bounds the majorant itself. -/

  have poly_bound : ∃ B : ℕ, ∀ N ≥ B, ∀ i ≤ N, val i ≤ N^6 := by
    obtain ⟨C,hC,hω⟩ := small_omega 96
    refine ⟨9*C, ?_⟩
    intro N hN
    have hn : 1 ≤ N := by omega
    let f : ℕ → ℕ := fun i => (2^(val i).primeFactors.card)^12
    obtain ⟨j,hj,hmax⟩ := exists_max_image (range (N+1)) f ⟨0,mem_range.mpr (by omega)⟩
    let t := f j
    have ht : 0 < t := by unfold t f; positivity
    have hJ (i : ℕ) (hi : i ≤ N) : J (val i)^6 ≤ (t:ℝ) :=
      (poly_J _).trans (Nat.cast_le.mpr (hmax i (mem_range.mpr (by omega))))
    have he : t*(N+1)+1 ≤ 3*t*N := by
      have hl := Nat.le_mul_of_pos_right t hn
      rw [mul_add,mul_one,mul_assoc]
      omega
    have hv (i : ℕ) (hi : i ≤ N) : val i ≤ (3*t*N)^2 :=
      (poly_prefix hn ht hJ i hi).trans (Nat.pow_le_pow_left he 2)
    have ht8 : t^8 ≤ C * val j := by
      unfold t f
      rw [← pow_mul]
      exact hω _ (pos _)
    have ht6 : t^6 ≤ 9*C*N^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
      calc
        _ = t^8 := by rw [← pow_add]
        _ ≤ C * val j := ht8
        _ ≤ C * (3*t*N)^2 := Nat.mul_le_mul_left C (hv j (Nat.le_of_lt_succ (mem_range.mp hj)))
        _ = _ := by ring
    have htn : t ≤ N := by
      apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (Nat.zero_le _)
      calc
        _ ≤ 9*C*N^2 := ht6
        _ ≤ N*N^2 := Nat.mul_le_mul_right _ hN
        _ = N^3 := by ring
        _ ≤ N^6 := Nat.pow_le_pow_right hn (by decide)
    intro i hi
    calc
      _ ≤ (3*t*N)^2 := hv i hi
      _ ≤ (N*N*N)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by omega) htn)) 2
      _ = N^6 := by ring

  have scaled_tail : ∃ B : ℕ, ∀ N w : ℕ, Scale N w → B ≤ w →
      w^62*(outliers (w^1152) (w^320) N).card ≤ N ∧ w*(excess (w^36) N).card ≤ N := by
    obtain ⟨C,hC,hc⟩ := spike_count
    let D := 2*(6*C+20)
    refine ⟨D+12^9,?_⟩
    intro N w s hw
    have hD : D ≤ w := by omega
    have hw' : 12 ≤ w := by have := s.1; omega
    have hs (k : ℕ) (hk : 2 ≤ k) :
        w^(k-1) * (excess (w^(k*18)) N).card ≤ N := by
      have h := uniform_bound (scale_pn s) hc (w^k) (le_trans (show 12^9 ≤ w by omega)
        (Nat.le_self_pow (by omega) _))
      rw [←pow_mul] at h
      apply Nat.le_of_mul_le_mul_left _ (scale_wp s)
      rw [←Nat.mul_assoc,←pow_succ',Nat.sub_add_cancel (show 1 ≤ k by omega)]
      exact h.trans (Nat.mul_le_mul_right _ hD)
    refine ⟨?_,by simpa only [show 2-1 = (1:ℕ) by decide,pow_one] using hs 2 le_rfl⟩
    have he : w^63*(excess (w^1152) N).card ≤ N := hs 64 (by decide)
    have hf : w^63*(spikes (w^1152*N) (w^320)).card ≤ N := by
      have hx := hc (w^1152*N) (w^320)
      have hu : C ≤ w := by unfold D at hD;omega
      apply Nat.le_of_mul_le_mul_left _ (by have := (scale_wp s); positivity : 0 < w^1153)
      have hl : w^1153*w^63 ≤ (w^320)^4 := by
        rw [←pow_add,←pow_mul];exact Nat.pow_le_pow_right (scale_wp s) (by decide)
      rw [←Nat.mul_assoc]
      refine (Nat.mul_le_mul_right _ hl).trans (hx.trans ?_)
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right N (by rw [show w^1153=w*w^1152 by rw [←pow_succ']];exact Nat.mul_le_mul_right _ hu)
    have hg : (outliers (w^1152) (w^320) N).card ≤ 3+4*(hot (w^1152) (w^320) N).card := by
      unfold outliers
      refine (card_union_le ..).trans ?_
      have hh := Nat.add_le_add (card_union_le (range 3) (hot (w^1152) (w^320) N))
        (touched_card (hot (w^1152) (w^320) N) 3)
      rw [card_range] at hh
      omega
    have hh : w^63 ≤ N := (Nat.pow_le_pow_right (scale_wp s) (by decide : 63 ≤ 5000)).trans s.2.2.2.2.2.2
    have h12 := Nat.mul_le_mul_right N hw'
    have hu := Nat.mul_le_mul_left (w^63) (hot_card (w^1152) (w^320) N)
    have hv := Nat.mul_le_mul_left (w^63) hg
    apply Nat.le_of_mul_le_mul_left _ (scale_wp s)
    rw [←Nat.mul_assoc,←pow_succ']
    rw [show (62:ℕ)+1=63 by decide]
    rw [Nat.mul_add] at hu hv
    rw [Nat.mul_comm (w^63) 3,Nat.mul_left_comm (w^63) 4] at hv
    omega

  have large_index {N w : ℕ} (s : Scale N w) :
      N ≤ w^1152*N ∧ w^1152*N ≤ N^2 := by
    have := (scale_wp s)
    exact ⟨Nat.le_mul_of_pos_left _ (by positivity),by
      rw [sq];exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (scale_wp s) (by decide)).trans s.2.2.2.2.2.2)⟩

  have few_prime_values {N w : ℕ} (s : Scale N w) :
      w^62*(Nat.primesLE (w^1152*N)).card ≤ N := by
    have hu := prime_bound s (large_index s).1
    have hx : w^5000*(Nat.primesLE (w^1152*N)).card ≤ 7*(w^1152*N) := by
      rw [Nat.mul_comm]
      apply (Nat.cast_le (α:=ℝ)).mp
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left s.2.2.1 (by positivity)).trans hu
    have hw := (scale_wp s)
    have hl : 7*w^1152*w^62 ≤ w^5000 := calc
      _ ≤ w*w^1152*w^62 := by gcongr;have := s.1;omega
      _ = w^1215 := by rw [←pow_succ',←pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (scale_wp s) (by decide)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 7*w^1152)
    rw [←Nat.mul_assoc,Nat.mul_assoc 7 (w^1152) N]
    exact (Nat.mul_le_mul_right _ hl).trans hx

  have pay_cap {m X : ℕ} (hm : 1 ≤ m) (hu : m ≤ X) :
      m.primeFactors.card < pay X :=
    Nat.lt_two_pow_self.trans_le (le_sup (f:=fun m : ℕ => 2^m.primeFactors.card)
      (mem_Icc.mpr ⟨hm,hu⟩))

  have pay_four {X : ℕ} (hX : 1 ≤ X) : (pay X)^4 ≤ 16^16 * X := by
    obtain ⟨m,hm,h⟩ := exists_mem_eq_sup (Icc 1 X) (nonempty_Icc.mpr hX)
      (fun m : ℕ => 2^m.primeFactors.card)
    unfold pay
    rw [h]
    exact (mask_card (mem_Icc.mp hm).1).trans
      (Nat.mul_le_mul_left _ (mem_Icc.mp hm).2)

  have routes_card {X : ℕ} (hX : 1 ≤ X) : (routes X).card ≤ 2*X.sqrt := by
    have ha : Nat.primesLE X.sqrt ⊆ Icc 1 X.sqrt := fun _ h =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h⟩
    have hh : (Nat.primesLE X.sqrt).card ≤ X.sqrt := (card_le_card ha).trans (by simp)
    have ht := card_insert_le 1 (Nat.primesLE X.sqrt)
    have hs : 1 ≤ X.sqrt := (Nat.le_sqrt).mpr (by simpa)
    unfold routes
    omega

  have routes_inv {N w : ℕ} (s : Scale N w) :
      (∑ r ∈ routes (w^1152*N), 1 / (r:ℝ)) ≤ 3*w := by
    have hd : Nat.primesLE (w^1152*N).sqrt ⊆ Nat.primesLE N := by
      intro r hr
      have hu : (w^1152*N).sqrt ≤ N :=
        (Nat.sqrt_le_sqrt (large_index s).2).trans_eq (Nat.sqrt_eq' _)
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hr).trans hu,Nat.prime_of_mem_primesLE hr⟩
    have hne : 1 ∉ Nat.primesLE (w^1152*N).sqrt :=
      fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)
    unfold routes; rw [sum_insert hne,Nat.cast_one,div_one]
    linarith only [inv_sum s hd,(scale_w1 s)]

  have budget_error {N w : ℕ} (s : Scale N w) :
      w^62*(raster w*(routes (w^1152*N)).card*(3*pay (w^1152*N))) ≤ N := by
    let X := w^1152*N
    let Q := raster w
    have hn := (scale_pn s)
    have hw := (scale_wp s)
    have hx : 1 ≤ X := hn.trans_le (large_index s).1
    have hQ : 1 ≤ Q := raster_pos w
    have he : w^4000*Q^4 ≤ N := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le N)
      rw [mul_pow,←pow_mul,←pow_mul,sq N]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right hw (by decide : 4000*2 ≤ 50000)).trans
        (log_power_bound s)) ((Nat.pow_le_pow_right hQ (by decide : 4*2 ≤ 100)).trans (raster_bound s))
    have hc : 6^4*16^16 ≤ w^4 := (by decide : 6^4*16^16 ≤ (100000000:ℕ)^4).trans
      (Nat.pow_le_pow_left s.1 _)
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le N)
    have hh : X.sqrt^4 ≤ X^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    calc
      _ ≤ (w^62*(Q*(2*X.sqrt)*(3*pay X)))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (routes_card hx)))) _
      _ = 6^4*(w^62)^4*Q^4*X.sqrt^4*(pay X)^4 := by ring
      _ ≤ 6^4*(w^62)^4*Q^4*X^2*(16^16*X) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hh) (pay_four hx)
      _ = 6^4*16^16*w^3704*Q^4*N^3 := by unfold X;ring
      _ ≤ w^4*w^3704*Q^4*N^3 := by gcongr
      _ ≤ w^4000*Q^4*N^3 := by
        rw [←pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by decide)))
      _ ≤ N^4 := by rw [pow_succ' N 3];exact Nat.mul_le_mul_right _ he

  have budget_main {N w : ℕ} (s : Scale N w) :
      (w:ℝ)^62*(2*((w^1152*N:ℕ):ℝ) * ((w:ℝ)^320 / √((w^3200:ℕ):ℝ)) *
        (∑ r ∈ routes (w^1152*N), 1/(r:ℝ))) ≤ N := by
    have hw : 0 < (w:ℝ) := zero_lt_one.trans (scale_w1 s)
    have hs : √((w^3200:ℕ):ℝ) = (w:ℝ)^1600 := by
      rw [Nat.cast_pow,show (3200:ℕ)=1600*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
    rw [hs,Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ (w:ℝ)^62*(2*((w:ℝ)^1152*(N:ℝ)) * ((w:ℝ)^320 / (w:ℝ)^1600) * (3*w)) := by
        have h1 : 0 ≤ 2*((w:ℝ)^1152*(N:ℝ)) * ((w:ℝ)^320 / (w:ℝ)^1600) :=
          mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hw.le _) (Nat.cast_nonneg _)))
            (div_nonneg (pow_nonneg hw.le _) (pow_nonneg hw.le _))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (routes_inv s) h1)
          (pow_nonneg hw.le 62)
      _ = 6*(w:ℝ)^1535 / (w:ℝ)^1600 * N := by ring
      _ ≤ 1*(N:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one (by positivity)]
        calc
          _ ≤ (w:ℝ) * (w:ℝ)^1535 := by gcongr;linarith only [(scale_wr s)]
          _ ≤ _ := by rw [←pow_succ'];exact pow_le_pow_right₀ (scale_w1 s).le (by decide)
      _ = _ := one_mul _

  exact ⟨@poly_bound, @scaled_tail, @few_prime_values, @pay_cap, @budget_error, @budget_main⟩

/- While a prime p has not appeared as a divisor, there are few crossings of any threshold at or above p. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem ascendingCuts :
    let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
    let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
    let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
    let val (n:ℕ) := a (n+1)
    let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
    let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
    let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
    let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
    let Scale (p w : ℕ) : Prop :=
      (100000000 ≤ w) ∧
      (10 ≤ p) ∧
      ((w:ℝ)^5000 ≤ Real.log p) ∧
      ((Real.log (Real.log p))^200 ≤ w) ∧
      (10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)) ∧
      ((Real.log p)^10 ≤ p) ∧
      (w^5000 ≤ p)
    let aboveClean (B N : ℕ) := ∀ n, n+3 < N → B < val (n+3) → conflict n = 0
    let ascent (B N : ℕ) :=
      (range N).filter fun i => 1 ≤ i ∧ val (i-1) ≤ B ∧ B < val i
    (∀ {n k : ℕ} (_hc : conflict n = 0) (_hl : n ≤ k) (_hr : k < n+2), (val k).Coprime (val (n+2))) ∧
    (∀ {N w : ℕ} (_s : Scale N w)
        (_ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N) {B : ℕ} (_hc : aboveClean B N), w^60*(ascent B N).card ≤ N) := by
  intro J edge tri val conflict touched hot outliers Scale aboveClean ascent

  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let used (N : ℕ) := (range N).image val
  let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
  let mask (n : ℕ) := val n * val (n+1) * val (n+2)
  let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
  let Tight : Prop := ∀ A : ℕ, ∃ K B : ℕ, 1 ≤ K ∧ ∀ N ≥ B, A*(excess K N).card ≤ N
  let Normal (K Y N i : ℕ) : Prop :=
    3 ≤ i ∧ i < N ∧ ∀ j, j ≤ i → i ≤ j+3 → val j ≤ K*N ∧ J (val j) ≤ Y
  let slides (p Q t N : ℕ) :=
    (used N).filter fun x => p ∣ x ∧ p*Q < x ∧ x - t*Q ∉ used N
  let SlideLaw : Prop :=
    ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ,
      ∃ Q B : ℕ, 0 < Q ∧ d ∣ Q ∧ ¬ p ∣ Q ∧ ∀ N ≥ B, ∀ t : ℕ,
        1 ≤ t → t < p → A*(slides p Q t N).card ≤ N
  let census (d N : ℕ) :=
    ((used N).filter fun v => v.Coprime d).card
  let ValueLaw : Prop :=
    ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ, ∃ B : ℕ, ∀ N ≥ B,
      A*(p-1)*census d N ≤ A*p*census (d*p) N + N
  let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
  let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
  let level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊
  let raster (w : ℕ) := ∏ q ∈ Nat.primesLE (w^3200), q
  let pay (X : ℕ) := (Icc 1 X).sup fun m => 2^m.primeFactors.card
  let routes (X : ℕ) := insert 1 (Nat.primesLE X.sqrt)
  let tag (w v : ℕ) := if v.minFac ≤ w^3200 then 1 else v.minFac
  let classCost (X w r : ℕ) : ℝ :=
    2*(X:ℝ)/((raster w:ℕ):ℝ)*((w:ℝ)^320/√((w^3200:ℕ):ℝ))*(1/(r:ℝ)) + 3*pay X

  obtain ⟨_, _, _, _, _, residue_exact, _⟩ :
      (∀ {p : ℕ} (_hp : Nat.Prime p), 0 < 1 - 1 / Real.sqrt p) ∧
      (∀ (m : ℕ), 1 ≤ J m) ∧
      (∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b), J (a*b) ≤ J a * J b) ∧
      (∀ {m : ℕ} (_hm : 0 < m) (T : ℕ), (T:ℝ) ≤ J m ^ 2 * (((Icc 1 T).filter fun v => v.Coprime m).card:ℝ)) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ,
          (∑ v ∈ Icc 1 X, (∏ p ∈ v.primeFactors, (1 - 1 / Real.sqrt p)⁻¹) ^ (24:ℕ)) ≤ C * X) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + m.primeFactors.card) ∧
      (∀ {X Q r m b : ℕ} (_hQ : 1 ≤ Q) (_hr : 1 ≤ r) (_hm : 1 ≤ m)
          (_hqr : Q.Coprime r) (L : ℕ) (_hL : 1 ≤ L) (T : Finset ℕ)
          (_hs : ∀ u ∈ T, 1 ≤ u ∧ u ≤ X ∧ u % Q = b ∧ r ∣ u ∧
            ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ m ∧ q ∣ u ∧ (Q*r).Coprime q), (T.card:ℝ) ≤ (X:ℝ) / ((Q:ℝ)*r) * (J m / Real.sqrt L) + 2 * Real.sqrt m) := primeSieve

  obtain ⟨_, _, cop_edge, edge_cop, _, _, pos, val_inj, _, selection, _, used_iff, _, _, _, _, common_edge, _, _, _, _, _, _, _, _, _, _, _, val_gt_one, _, _, _⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  obtain ⟨normal_of, _, _, _, _⟩ :
      (∀ {K Y N i : ℕ} (_hi : i < N) (_ho : i ∉ outliers K Y N), Normal K Y N i) ∧
      (∀ (_s : Tight) (A : ℕ), ∃ K Y B : ℕ, 1 ≤ K ∧ 1 ≤ Y ∧ ∀ N ≥ B, A*(outliers K Y N).card ≤ N) ∧
      (∀ {p Q t u x y : ℕ} (_hp : p.Prime) (_hn : ¬p ∣ Q)
          (_ht : t < p) (_hu : u < p) (_hx : p ∣ x) (_hy : p ∣ y)
          (_hl : p*Q < x) (_hr : p*Q < y) (_he : x - t*Q = y - u*Q), t = u ∧ x = y) ∧
      (∀ (_s : Tight), SlideLaw) ∧
      (ValueLaw) := shifting

  obtain ⟨scale_wp, _, _, _, _, _, _, _, _, _, _, _, _, _, raster_pos, raster_dvd, _⟩ :
      (∀ {p w : ℕ} (_s : Scale p w), 0 < w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 0 < p) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < (w:ℝ)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), (100000000:ℝ) ≤ w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < Real.log p) ∧
      (Filter.Tendsto level Filter.atTop Filter.atTop) ∧
      (∀ᶠ p : ℕ in Filter.atTop, Scale p (level p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1000000 ≤ log (log p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {j : ℕ} (_hj : j ≤ 200), log (log p) ^ j ≤ w) ∧
      (∀ {X : ℕ} {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r) (_hu : ∀ r ∈ D, r ≤ X), wt D ≤ 2 * log X * (1 + log X)) ∧
      (∀ {p w m : ℕ} (_s : Scale p w) (_hm : 0 < m) (_hu : m ≤ p^30), 1 ≤ 50 * log (log p)^2 * den m.primeFactors) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^50000 ≤ N) ∧
      (∀ {N w : ℕ} {X : ℕ} (_s : Scale N w) (_hx : N ≤ X), ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {B : Finset ℕ}
          (_hb : B ⊆ Nat.primesLE p), (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w) ∧
      (∀ (w : ℕ), 1 ≤ raster w) ∧
      (∀ {w : ℕ} {q : ℕ} (_hp : q.Prime), q ∣ raster w ↔ q ≤ w^3200) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (raster w)^100 ≤ N) := numberScale

  obtain ⟨_, _, few_prime_values, pay_cap, budget_error, budget_main⟩ :
      (∃ B : ℕ, ∀ N ≥ B, ∀ i ≤ N, val i ≤ N^6) ∧
      (∃ B : ℕ, ∀ N w : ℕ, Scale N w → B ≤ w →
          w^62*(outliers (w^1152) (w^320) N).card ≤ N ∧ w*(excess (w^36) N).card ≤ N) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^62*(Nat.primesLE (w^1152*N)).card ≤ N) ∧
      (∀ {m X : ℕ} (_hm : 1 ≤ m) (_hu : m ≤ X), m.primeFactors.card < pay X) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^62*(raster w*(routes (w^1152*N)).card*(3*pay (w^1152*N))) ≤ N) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (w:ℝ)^62*(2*((w^1152*N:ℕ):ℝ) * ((w:ℝ)^320 / √((w^3200:ℕ):ℝ)) *
            (∑ r ∈ routes (w^1152*N), 1/(r:ℝ))) ≤ N) := earlyBounds

  have tag_dvd (w v : ℕ) : tag w v ∣ v := by
    unfold tag
    split
    · exact one_dvd _
    · exact Nat.minFac_dvd _

  have tag_cop (w v : ℕ) (hv : 1 < v) : (raster w).Coprime (tag w v) := by
    unfold tag
    split
    · exact Nat.coprime_one_right _
    rename_i h
    have hp := Nat.minFac_prime hv.ne'
    exact (hp.coprime_iff_not_dvd.mpr (fun hh => h ((raster_dvd hp).mp hh))).symm

  have tag_mem {X w v : ℕ} (hv : 1 < v) (hm : v ≤ X) (hc : ¬v.Prime) :
      tag w v ∈ routes X := by
    unfold tag routes
    split
    · exact mem_insert_self ..
    exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr
      ((Nat.minFac_sq_le_self (by omega) hc).trans hm),Nat.minFac_prime hv.ne'⟩)

  have tag_hit {w v y : ℕ} (hv : 1 < v) (he : y % raster w = v % raster w)
      (hd : tag w v ∣ y) : edge v y = 1 := by
    have hp := Nat.minFac_prime hv.ne'
    apply common_edge hp.one_lt (Nat.minFac_dvd _) _ (by omega)
    unfold tag at hd
    split at hd
    · rename_i hl
      exact ((show Nat.ModEq (raster w) y v from he).dvd_iff ((raster_dvd hp).mpr hl)).mpr
        (Nat.minFac_dvd _)
    exact hd

  have clean_last {n k : ℕ} (hc : conflict n = 0) (hl : n ≤ k) (hr : k < n+2) :
      (val k).Coprime (val (n+2)) := by
    unfold conflict tri at hc
    apply edge_cop (pos _)
    rcases (by omega : k=n ∨ k=n+1) with rfl|rfl <;> omega

  have rejected {n y w : ℕ} (hc : conflict n = 0) (hy : 0 < y)
      (hu : y < val (n+3)) (hn : y ∉ used (n+3))
      (he : y % raster w = val (n+2) % raster w) (hd : tag w (val (n+2)) ∣ y) :
      ∃ k ∈ Ico n (n+2), ∃ q : ℕ, q.Prime ∧ w^3200 < q ∧
        q ∣ val k ∧ q ∣ y ∧ (raster w*tag w (val (n+2))).Coprime q := by
    have hh := tag_hit (val_gt_one (by omega)) he hd
    have h : ∃ k ∈ Ico n (n+2), ¬(val k).Coprime y := by
      by_contra! hc'
      have ht := selection hy (n:=n) (fun i hi e => hn (used_iff.mpr ⟨i,hi,e⟩))
      apply not_le.mpr hu (ht ?_)
      unfold quad
      unfold conflict at hc
      rw [hc,hh,cop_edge (hc' n (by simp)),cop_edge (hc' (n+1) (by simp))]
    obtain ⟨k,hk,hnc⟩ := h
    obtain ⟨q,hq,hqv,hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hnq : ¬q ∣ val (n+2) := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqv h
      (clean_last hc (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    have hqQ : ¬q ∣ raster w := fun d =>
      hnq (((show Nat.ModEq (raster w) y (val (n+2)) from he).dvd_iff d).mp hqy)
    exact ⟨k,hk,q,hq,lt_of_not_ge (fun h => hqQ ((raster_dvd hq).mpr h)),hqv,hqy,
      (hq.coprime_iff_not_dvd.mpr (hq.not_dvd_mul hqQ (fun d => hnq (d.trans (tag_dvd ..))))).symm⟩

  have class_loss {K w N n : ℕ} (hw : 0 < w)
      (hi : Normal K (w^320) N (n+3)) (hc : conflict n = 0) (T : Finset ℕ)
      (ht : ∀ y ∈ T, 0 < y ∧ y ∉ used (n+3) ∧ y < val (n+3) ∧
        y % raster w = val (n+2) % raster w ∧ tag w (val (n+2)) ∣ y) :
      (T.card:ℝ) + 1 ≤ classCost (K*N) w (tag w (val (n+2))) := by
    let Q := raster w
    let r := tag w (val (n+2))
    let L := w^3200
    let G (k : ℕ) := T.filter fun u => ∃ q : ℕ, q.Prime ∧ L < q ∧
      q ∣ val k ∧ q ∣ u ∧ (Q*r).Coprime q
    have hs : T ⊆ (Ico n (n+2)).biUnion G := by
      intro y hy
      obtain ⟨h1,h2,h3,h4,h5⟩ := ht y hy
      obtain ⟨k,hk,hq⟩ := rejected hc h1 h3 h2 h4 h5
      exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hy,hq⟩⟩
    have hv := val_gt_one (show 1 ≤ n+2 by omega)
    have hr : 0 < r := Nat.pos_of_dvd_of_pos (tag_dvd ..) (pos _)
    have hqr : Q.Coprime r := tag_cop w _ hv
    have hL : 1 ≤ L := Nat.pow_pos hw
    have bound (k : ℕ) (hk : k ∈ Ico n (n+2)) :
        ((G k).card:ℝ) ≤ ((K*N:ℕ):ℝ)/((Q:ℝ)*r)*((w:ℝ)^320/√(L:ℝ)) + pay (K*N) := by
      obtain ⟨h1,h2⟩ := mem_Ico.mp hk
      obtain ⟨hx,hy⟩ := hi.2.2 k (by omega) (by omega)
      refine (residue_exact (X:=K*N) (b:=val (n+2) % Q) (raster_pos _) hr (pos k)
        hqr L hL (G k) ?_).trans ?_
      · intro u hu
        obtain ⟨hu,hq⟩ := mem_filter.mp hu
        obtain ⟨h0,_,hu',he,hd⟩ := ht u hu
        exact ⟨h0,hu'.le.trans (hi.2.2 _ le_rfl (by omega)).1,he,hd,hq⟩
      rw [Nat.cast_pow] at hy
      exact add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hy (by positivity)) (by positivity))
        (Nat.cast_le.mpr (pay_cap (pos k) hx).le)
    have hu : T.card ≤ ∑ k ∈ Ico n (n+2), (G k).card := (card_le_card hs).trans card_biUnion_le
    have h : (T.card:ℝ) ≤ ∑ k ∈ Ico n (n+2), ((G k).card:ℝ) := by exact_mod_cast hu
    have hh := h.trans (sum_le_sum bound)
    have he : (Ico n (n+2)).card = 2 := by simp
    rw [sum_const,nsmul_eq_mul,he,Nat.cast_ofNat] at hh
    have hp : (1:ℝ) ≤ pay (K*N) := by
      have := pay_cap (pos (n+3)) (hi.2.2 _ le_rfl (by omega)).1
      exact_mod_cast (show 1 ≤ pay (K*N) by omega)
    calc
      _ ≤ 2*(((K*N:ℕ):ℝ)/((Q:ℝ)*r)*((w:ℝ)^320/√(L:ℝ)) + pay (K*N)) + pay (K*N) :=
        add_le_add hh hp
      _ = _ := by unfold classCost; dsimp only [Q,r,L];ring

  have class_bound {K w N B r b : ℕ} (hw : 0 < w) (hc : aboveClean B N)
      (I : Finset ℕ) (hI : ∀ i ∈ I, i ∈ ascent B N ∧ Normal K (w^320) N i ∧
        tag w (val (i-1)) = r ∧ val (i-1) % raster w = b) :
      (I.card:ℝ) ≤ classCost (K*N) w r := by
    by_cases he : I.Nonempty
    · obtain ⟨i,hii,hmin⟩ := exists_min_image I id he
      obtain ⟨ha,hi,hr,hb⟩ := hI i hii
      have hi3 := hi.1
      obtain ⟨n,rfl⟩ : ∃ n, i=n+3 := ⟨i-3,by omega⟩
      have hx := (mem_filter.mp ha).2.2.2
      have ho := hc n hi.2.1 hx
      let T := (I.erase (n+3)).image fun j => val (j-1)
      have ht : T.card+1 = I.card := by
        unfold T
        rw [card_image_of_injOn,card_erase_add_one hii]
        intro j hj k hk h
        have := val_inj h
        have := (hI j (mem_erase.mp hj).2).2.1.1
        have := (hI k (mem_erase.mp hk).2).2.1.1
        omega
      rw [←ht, Nat.cast_add,Nat.cast_one,←hr]
      apply class_loss hw hi ho T
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨hj0,hj⟩ := mem_erase.mp hj
      obtain ⟨ha',_,hr',hb'⟩ := hI j hj
      have hlt : n+3 ≤ j := hmin j hj
      refine ⟨pos _,?_,lt_of_le_of_lt (mem_filter.mp ha').2.2.1 hx,hb'.trans hb.symm,?_⟩
      · intro h
        obtain ⟨k,hk,hke⟩ := used_iff.mp h
        have := val_inj hke
        omega
      rw [←show n+3-1=n+2 by omega,hr,←hr']
      exact tag_dvd ..
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    unfold classCost
    positivity

  have full_budget {N w : ℕ} (s : Scale N w) :
      (w:ℝ)^62 * ((raster w:ℝ)*∑ r ∈ routes (w^1152*N), classCost (w^1152*N) w r)
        ≤ 2*N := by
    let X := w^1152*N
    have hQ : (0:ℝ) < raster w := Nat.cast_pos.mpr (raster_pos _)
    have he : (w:ℝ)^62*((raster w:ℝ)*(routes X).card*(3*pay X)) ≤ N := by
      exact_mod_cast budget_error s
    have hm := budget_main s
    simp only [classCost,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    refine le_trans ?_ (show (N:ℝ)+N ≤ 2*N by linarith)
    apply le_trans _ (add_le_add hm he)
    unfold X
    rw [mul_add (raster w:ℝ),mul_add ((w:ℝ)^62)]
    apply add_le_add
    · rw [←mul_assoc (raster w:ℝ),←mul_assoc (raster w:ℝ),mul_div_cancel₀ _ hQ.ne']
    · rw [mul_assoc (raster w:ℝ),mul_left_comm (3:ℝ)]

  have trimmed_ascent {B N w : ℕ} (s : Scale N w) (hc : aboveClean B N)
      (S : Finset ℕ) (hs : ∀ i ∈ S, i ∈ ascent B N ∧ Normal (w^1152) (w^320) N i ∧
        ¬(val (i-1)).Prime) : w^62*S.card ≤ 2*N := by
    let X := w^1152*N
    let Q := raster w
    let f (i : ℕ) := tag w (val (i-1))
    let g (i : ℕ) := val (i-1) % Q
    have hmem (i : ℕ) (h : i ∈ S) : f i ∈ routes X := by
      obtain ⟨_,hi,hp⟩ := hs i h
      have := hi.1
      exact tag_mem (val_gt_one (by omega)) (hi.2.2 _ (by omega) (by omega)).1 hp
    let F (r : ℕ) := S.filter fun i => f i = r
    have bound (r : ℕ) (_hr : r ∈ routes X) :
        ((F r).card:ℝ) ≤ (Q:ℝ)*classCost X w r := by
      have hh : (F r).card = ∑ b ∈ range Q, ((F r).filter (fun i => g i = b)).card := by
        rw [sum_card_fiberwise_eq_card_filter (F r) (range Q) g,
          filter_true_of_mem (fun i _ => mem_range.mpr (Nat.mod_lt (val (i-1)) (raster_pos w)))]
      rw [hh,Nat.cast_sum]
      calc
        _ ≤ ∑ _ ∈ range Q, classCost X w r := by
          apply sum_le_sum
          intro b _
          apply class_bound (scale_wp s) hc
          intro i hi
          obtain ⟨hi,hb⟩ := mem_filter.mp hi
          obtain ⟨hi,hr⟩ := mem_filter.mp hi
          exact ⟨(hs i hi).1,(hs i hi).2.1,hr,hb⟩
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
    have hh : S.card = ∑ r ∈ routes X, (F r).card := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter S (routes X) f,filter_true_of_mem hmem]
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow,hh,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
    have hb := sum_le_sum bound
    rw [←mul_sum] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (w:ℝ)^62)).trans (full_budget s)

  have few_ascents {N w : ℕ} (s : Scale N w)
      (ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N) {B : ℕ} (hc : aboveClean B N) :
      w^60*(ascent B N).card ≤ N := by
    let E := outliers (w^1152) (w^320) N
    let D := (ascent B N \ E)
    let S := D.filter fun i => ¬(val (i-1)).Prime
    let T := D.filter fun i => (val (i-1)).Prime
    have regu (i : ℕ) (hi : i ∈ D) : Normal (w^1152) (w^320) N i :=
      normal_of (mem_range.mp (mem_filter.mp (mem_sdiff.mp hi).1).1) (mem_sdiff.mp hi).2
    have hs := trimmed_ascent s hc S (by
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      exact ⟨(mem_sdiff.mp hi).1,regu i hi,hp⟩)
    have ht : T.card ≤ (Nat.primesLE (w^1152*N)).card := by
      apply card_le_card_of_injOn (fun i => val (i-1))
      · intro i hi
        obtain ⟨hi,hp⟩ := mem_filter.mp hi
        have hu := (regu i hi).1
        exact Nat.mem_primesLE.mpr ⟨((regu i hi).2.2 _ (by omega) (by omega)).1,hp⟩
      intro i hi j hj he
      have := (regu i (mem_filter.mp hi).1).1
      have := (regu j (mem_filter.mp hj).1).1
      have := val_inj he
      omega
    have hf := (Nat.mul_le_mul_left (w^62) ht).trans (few_prime_values s)
    have hde : (ascent B N).card ≤ D.card + E.card := card_le_card_sdiff_add_card
    have hd : T.card + S.card = D.card := card_filter_add_card_filter_not ..
    rw [←hd] at hde
    have ha := Nat.mul_le_mul_left (w^62) hde
    rw [Nat.mul_add,Nat.mul_add] at ha
    change w^62*E.card ≤ N at ho
    have hb : 4*w^60 ≤ w^62 := by
      rw [show w^62=w^2*w^60 by rw [←pow_add]]
      exact Nat.mul_le_mul_right _ ((show 4 ≤ 2^2 by decide).trans
        (Nat.pow_le_pow_left (show 2 ≤ w by have := s.1;omega) _))
    have hl := Nat.mul_le_mul_right (ascent B N).card hb
    rw [Nat.mul_assoc] at hl
    omega

  exact ⟨@clean_last, @few_ascents⟩

/- Group high even values by size. Each interior even start is followed by two odd values. Their cost controls how many smaller evens were used. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem slicePairs :
    let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
    let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
    let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
    let val (n:ℕ) := a (n+1)
    let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
    let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
    let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
    let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
    let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
    let Scale (p w : ℕ) : Prop :=
      (100000000 ≤ w) ∧
      (10 ≤ p) ∧
      ((w:ℝ)^5000 ≤ Real.log p) ∧
      ((Real.log (Real.log p))^200 ≤ w) ∧
      (10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)) ∧
      ((Real.log p)^10 ≤ p) ∧
      (w^5000 ≤ p)
    let cost (v : ℕ) : ℝ := (den v.primeFactors)⁻¹ ^ 2 - 1
    let aboveClean (B N : ℕ) := ∀ n, n+3 < N → B < val (n+3) → conflict n = 0
    let ascent (B N : ℕ) :=
      (range N).filter fun i => 1 ≤ i ∧ val (i-1) ≤ B ∧ B < val i
    let descent (B N : ℕ) :=
      (range N).filter fun i => 1 ≤ i ∧ B < val (i-1) ∧ val i ≤ B
    let endsAt (B U N : ℕ) := insert N (descent B N ∪ ascent U N)
    let boundary (B U N : ℕ) := (endsAt B U N).biUnion fun j => Ico (j-3) j
    let evens (B W N : ℕ) := (range N).filter fun i => val i ∈ Ioc B (B+2*W) ∧ 2 ∣ val i
    let starts (B W N : ℕ) := evens B W N \ boundary B (B+2*W) N
    (∀ {B U N w : ℕ} (_s : Scale N w)
        (_ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N)
        (_hb : 1 ≤ B) (_hu : B ≤ U) (_hc : aboveClean B N), w^58*(boundary B U N).card ≤ N) ∧
    (∀ (B W N : ℕ), (evens B W N).card ≤ W) ∧
    (∀ {B W N Z : ℕ} (_hc : aboveClean B N)
        (_hb : 1 ≤ B) (_hw : 1 ≤ W) (_hz : B+2*W ≤ Z), 2*(starts B W N).card ≤ W ∧
        (∑ i ∈ starts B W N, (cost (val (i+1)) + cost (val (i+2)))) ≤
          0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2) ∧
    (∀ {B W N C Z : ℕ}
        (_hs : ∀ m A : ℕ, 1 ≤ m → m ≤ N^30 →
          (W:ℝ) * den m.primeFactors ≤
            (((Ioc A (A+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt N)
        (_hpoly : ∀ i ≤ N, val i ≤ N^6)
        (_hc : aboveClean (2*(B+W)) N) (_hw : 1 ≤ W)
        (_hz : 2*(B+W)+2*W ≤ Z), 2*(W:ℝ)*(starts (2*(B+W)) W N).card ≤
          ((evens (2*B) W N).card + (C:ℝ)*Real.sqrt N) *
          (2*(starts (2*(B+W)) W N).card + (0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2))) := by
  intro J edge tri val conflict touched hot outliers den Scale cost aboveClean ascent descent endsAt boundary evens starts

  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let used (N : ℕ) := (range N).image val
  let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
  let mask (n : ℕ) := val n * val (n+1) * val (n+2)
  let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
  let level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊
  let raster (w : ℕ) := ∏ q ∈ Nat.primesLE (w^3200), q

  obtain ⟨_, _, cop_edge, _, _, initial, pos, val_inj, _, _, _, used_iff, _, _, force, _, common_edge, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  obtain ⟨den_pos, _, _, _, _, _, _⟩ :
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 < den D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), den D ≤ 1) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 ≤ wt D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 1 ≤ (4+4*wt D)*den D) ∧
      (∀ {m : ℕ} (_hm : 0 < m), (2 ^ m.primeFactors.card)^4 ≤ 16^16*m) ∧
      (∀ (A : ℕ), ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
            (W:ℝ) * den m.primeFactors ≤
              (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X) := densityProducts

  obtain ⟨scale_wp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :
      (∀ {p w : ℕ} (_s : Scale p w), 0 < w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 0 < p) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < (w:ℝ)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), (100000000:ℝ) ≤ w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < Real.log p) ∧
      (Filter.Tendsto level Filter.atTop Filter.atTop) ∧
      (∀ᶠ p : ℕ in Filter.atTop, Scale p (level p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1000000 ≤ log (log p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {j : ℕ} (_hj : j ≤ 200), log (log p) ^ j ≤ w) ∧
      (∀ {X : ℕ} {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r) (_hu : ∀ r ∈ D, r ≤ X), wt D ≤ 2 * log X * (1 + log X)) ∧
      (∀ {p w m : ℕ} (_s : Scale p w) (_hm : 0 < m) (_hu : m ≤ p^30), 1 ≤ 50 * log (log p)^2 * den m.primeFactors) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^50000 ≤ N) ∧
      (∀ {N w : ℕ} {X : ℕ} (_s : Scale N w) (_hx : N ≤ X), ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {B : Finset ℕ}
          (_hb : B ⊆ Nat.primesLE p), (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w) ∧
      (∀ (w : ℕ), 1 ≤ raster w) ∧
      (∀ {w : ℕ} {q : ℕ} (_hp : q.Prime), q ∣ raster w ↔ q ≤ w^3200) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (raster w)^100 ≤ N) := numberScale

  obtain ⟨cost_nonneg, odd_cost⟩ :
      (∀ (v : ℕ), 0 ≤ cost v) ∧
      (∀ {X W Z : ℕ} (_hx : 1 ≤ X) (_hw : 1 ≤ W) (_h : X+2*W ≤ Z), (∑ v ∈ (Ioc X (X+2*W)).filter (fun v => ¬2 ∣ v), cost v) ≤
            0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2) := oddCosts

  obtain ⟨clean_last, few_ascents⟩ :
      (∀ {n k : ℕ} (_hc : conflict n = 0) (_hl : n ≤ k) (_hr : k < n+2), (val k).Coprime (val (n+2))) ∧
      (∀ {N w : ℕ} (_s : Scale N w)
          (_ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N) {B : ℕ} (_hc : aboveClean B N), w^60*(ascent B N).card ≤ N) := ascendingCuts

  have balance {B : ℕ} (hb : 1 ≤ B) (n : ℕ) :
      (descent B (n+1)).card + (if B < val n then 1 else 0) = (ascent B (n+1)).card := by
    induction n with
    | zero => simp [descent,ascent,initial.1,not_lt.mpr hb,filter_singleton]
    | succ n ih =>
      unfold descent ascent at ih ⊢
      rw [range_add_one,filter_insert,filter_insert]
      have hu : n+1 ∉ (range (n+1)).filter (fun i => 1 ≤ i ∧ B < val (i-1) ∧ val i ≤ B) := by simp
      have hv : n+1 ∉ (range (n+1)).filter (fun i => 1 ≤ i ∧ val (i-1) ≤ B ∧ B < val i) := by simp
      rw [Nat.add_sub_cancel]
      split_ifs at ih ⊢ <;> (try simp only [card_insert_of_notMem hu,card_insert_of_notMem hv]) <;> omega

  have down_count {B : ℕ} (hb : 1 ≤ B) (N : ℕ) :
      (descent B N).card ≤ (ascent B N).card := by
    cases N with
    | zero => simp [descent]
    | succ n => exact (Nat.le_add_right ..).trans (balance hb n).le

  have boundary_size {B U N w : ℕ} (s : Scale N w)
      (ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N)
      (hb : 1 ≤ B) (hu : B ≤ U) (hc : aboveClean B N) :
      w^58*(boundary B U N).card ≤ N := by
    have hl := few_ascents s ho (B:=U) (fun n h h' => hc n h (hu.trans_lt h'))
    have hr := (Nat.mul_le_mul_left (w^60) (down_count hb N)).trans (few_ascents s ho hc)
    have he : (endsAt B U N).card ≤ (descent B N).card + (ascent U N).card + 1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    have hf : (boundary B U N).card ≤ 3*(endsAt B U N).card := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum (g:=fun _ => 3) (fun _ _ => ?_)).trans ?_
      · rw [Nat.card_Ico];omega
      simp [mul_comm]
    have hm := Nat.mul_le_mul_left (w^60) he
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hm
    have hx := Nat.mul_le_mul_left (w^60) hf
    rw [Nat.mul_left_comm] at hx
    have h0 := (Nat.pow_le_pow_right (scale_wp s) (by decide : 60 ≤ 5000)).trans s.2.2.2.2.2.2
    have h1 : 9*w^58 ≤ w^60 := by
      rw [show w^60 = w^2*w^58 by rw [←pow_add]]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 3 ≤ w by have := s.1;omega) 2)
    have h2 := Nat.mul_le_mul_right (boundary B U N).card h1
    rw [Nat.mul_assoc] at h2
    omega

  have inside {B W N i : ℕ} (hi : i ∈ starts B W N) :
      ∀ j, i ≤ j → j ≤ i+3 → j < N ∧ val j ∈ Ioc B (B+2*W) := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hi,hv,_⟩ := mem_filter.mp he
    have he' (j : ℕ) (hj : i < j) (hl : j ≤ i+3) : j ∉ endsAt B (B+2*W) N :=
      fun h => hn (mem_biUnion.mpr ⟨j,h,mem_Ico.mpr ⟨by omega,hj⟩⟩)
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨mem_range.mp hi,hv⟩
    | succ j hj ih =>
      intro hl
      obtain ⟨hjN,hjv⟩ := ih (by omega)
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hjv
      have hn' := he' (j+1) (by omega) hl
      have hu : j+1 < N := lt_of_le_of_ne hjN (fun e => hn' (mem_insert.mpr (.inl e)))
      refine ⟨hu,mem_Ioc.mpr ⟨?_,?_⟩⟩
      · by_contra! h
        exact hn' (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr
          ⟨mem_range.mpr hu,by omega,by simpa using ha,h⟩)))
      by_contra! h
      exact hn' (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr hu,by omega,by simpa using hb,h⟩)))

  have cut_clean {B W N i : ℕ} (hc : aboveClean B N) (hi : i ∈ starts B W N) :
      conflict i = 0 :=
    hc i (inside hi _ (by omega) le_rfl).1 (mem_Ioc.mp (inside hi _ (by omega) le_rfl).2).1

  have start_even {B W N i : ℕ} (hi : i ∈ starts B W N) : 2 ∣ val i :=
    (mem_filter.mp (mem_sdiff.mp hi).1).2.2

  have neighbor_odd {B W N i : ℕ} (hc : aboveClean B N) (hi : i ∈ starts B W N) :
      ∀ j, i < j → j ≤ i+2 → ¬ 2 ∣ val j := by
    have h := cut_clean hc hi
    unfold conflict tri at h
    intro j hj hl hd
    have he := common_edge (by decide : 1 < 2) (start_even hi) hd (pos i)
    rcases (by omega : j=i+1 ∨ j=i+2) with rfl|rfl <;> omega

  have odd_slots (B W : ℕ) :
      ((Ioc B (B+2*W)).filter fun v => ¬2 ∣ v).card ≤ W := by
    let M := (B+1)/2
    have hh : (Ioc M (M+W)).card = W := by simp
    refine le_trans ?_ hh.le
    apply card_le_card_of_injOn (fun v => (v+1)/2)
    · intro v hv
      obtain ⟨hi,ho⟩ := mem_filter.mp hv
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
      unfold M
      change (v+1)/2 ∈ Ioc _ _
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    intro u hu v hv he
    have := (mem_filter.mp hu).2
    have := (mem_filter.mp hv).2
    change (u+1)/2 = (v+1)/2 at he
    omega

  have evens_bound (B W N : ℕ) : (evens B W N).card ≤ W := by
    have hh : (Ioc (B/2) (B/2+W)).card = W := by simp
    refine le_trans ?_ hh.le
    apply card_le_card_of_injOn (fun i => val i/2)
    · intro i hi
      obtain ⟨_,hu,he⟩ := mem_filter.mp hi
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hu
      change val i/2 ∈ Ioc _ _
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    intro i hi j hj he
    have := (mem_filter.mp hi).2.2
    have := (mem_filter.mp hj).2.2
    apply val_inj
    change val i/2 = val j/2 at he
    omega

  have blocker_pair {B W N Z : ℕ} (hc : aboveClean B N)
      (hb : 1 ≤ B) (hw : 1 ≤ W) (hz : B+2*W ≤ Z) :
      2*(starts B W N).card ≤ W ∧
      (∑ i ∈ starts B W N, (cost (val (i+1)) + cost (val (i+2)))) ≤
        0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2 := by
    let S := starts B W N
    let J (d : ℕ) (i : ℕ) := val (i+d)
    let D := (Ioc B (B+2*W)).filter fun v => ¬2 ∣ v
    have inj (d : ℕ) : Function.Injective (J d) :=
      fun _ _ e => Nat.add_right_cancel (val_inj e)
    have hd : Disjoint (S.image (J 1)) (S.image (J 2)) := by
      refine disjoint_left.mpr ?_
      intro v hv hv'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      obtain ⟨j,hj,he⟩ := mem_image.mp hv'
      have e : j+2 = i+1 := val_inj he
      exact neighbor_odd hc hj i (by omega) (by omega) (start_even hi)
    have hin (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) : S.image (J d) ⊆ D := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨(inside hi (i+d) (by omega) (by omega)).2,
        neighbor_odd hc hi (i+d) (by omega) (by omega)⟩
    have hs := union_subset (hin 1 (by decide) (by decide)) (hin 2 (by decide) (by decide))
    constructor
    · have hh := (card_le_card hs).trans (odd_slots B W)
      rw [card_union_of_disjoint hd,card_image_of_injective _ (inj 1),
        card_image_of_injective _ (inj 2),←two_mul] at hh
      exact hh
    have hh := (sum_le_sum_of_subset_of_nonneg (f:=cost) hs
      (fun v _ _ => cost_nonneg v)).trans (odd_cost hb hw hz)
    rw [sum_union hd,sum_image (inj 1).injOn,sum_image (inj 2).injOn] at hh
    rw [sum_add_distrib]
    exact hh

  have pair_cost {u v : ℕ} (huv : u.Coprime v) {D W : ℝ} (hD : 0 ≤ D)
      (h : W * den (u*v).primeFactors ≤ D) : 2*W ≤ D*(2+ (cost u+cost v)) := by
    let x := den u.primeFactors
    let y := den v.primeFactors
    have hx : 0 < x := den_pos (fun _ => Nat.prime_of_mem_primeFactors)
    have hy : 0 < y := den_pos (fun _ => Nat.prime_of_mem_primeFactors)
    have he : den (u*v).primeFactors = x*y := by
      unfold den; rw [huv.primeFactors_mul,prod_union huv.disjoint_primeFactors]
    rw [he] at h
    have hl : W ≤ D*(x⁻¹*y⁻¹) := by
      rw [←mul_inv,←div_eq_mul_inv]
      exact (le_div_iff₀ (mul_pos hx hy)).mpr h
    change 2*W ≤ D*(2+(x⁻¹^2 - 1 + (y⁻¹^2-1)))
    linarith only [hl,mul_nonneg hD (sq_nonneg (x⁻¹-y⁻¹))]

  have lower_slice {B W N i : ℕ} (hc : aboveClean (2*(B+W)) N)
      (hi : i ∈ starts (2*(B+W)) W N) :
      ((Ioc B (B+W)).filter fun k => k.Coprime (val (i+1)*val (i+2))).card ≤
        (evens (2*B) W N).card := by
    apply le_trans _ (card_image_le (f:=val))
    apply card_le_card_of_injOn (fun k => 2*k)
    · intro k hk
      obtain ⟨hk,hg⟩ := mem_filter.mp hk
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hk
      obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_right.mp hg
      have hu' := Nat.prime_two.coprime_iff_not_dvd.mpr
        (neighbor_odd hc hi (i+1) (by omega) (by omega))
      have hv' := Nat.prime_two.coprime_iff_not_dvd.mpr
        (neighbor_odd hc hi (i+2) (by omega) (by omega))
      obtain ⟨hiN,hx⟩ := inside hi (i+3) (by omega) le_rfl
      have hl := (mem_Ioc.mp hx).1
      have hf : 2*k ∈ used N := by
        apply force hiN (by omega) (by omega)
        have ho := cut_clean hc hi
        unfold conflict at ho
        unfold quad
        rw [ho,common_edge Nat.prime_two.one_lt (start_even hi) (dvd_mul_right 2 k) (pos _),
          cop_edge (Nat.coprime_mul_iff_left.mpr ⟨hu',hu⟩).symm,
          cop_edge (Nat.coprime_mul_iff_left.mpr ⟨hv',hv⟩).symm]
      obtain ⟨j,hj,he⟩ := used_iff.mp hf
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,mem_Ioc.mpr
        ⟨by omega,by omega⟩,by rw [he];exact dvd_mul_right ..⟩,he⟩
    intro u _ v _ he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he

  have slice_inequality {B W N C Z : ℕ}
      (hs : ∀ m A : ℕ, 1 ≤ m → m ≤ N^30 →
        (W:ℝ) * den m.primeFactors ≤
          (((Ioc A (A+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt N)
      (hpoly : ∀ i ≤ N, val i ≤ N^6)
      (hc : aboveClean (2*(B+W)) N) (hw : 1 ≤ W)
      (hz : 2*(B+W)+2*W ≤ Z) :
      2*(W:ℝ)*(starts (2*(B+W)) W N).card ≤
        ((evens (2*B) W N).card + (C:ℝ)*Real.sqrt N) *
        (2*(starts (2*(B+W)) W N).card + (0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2)) := by
    let S := starts (2*(B+W)) W N
    let D := ((evens (2*B) W N).card:ℝ) + C*Real.sqrt N
    have hd : 0 ≤ D := by unfold D;positivity
    have hpair := blocker_pair hc (by omega) hw hz
    have low (i : ℕ) (hi : i ∈ S) :
        2*(W:ℝ) ≤ D*(2+(cost (val (i+1))+cost (val (i+2)))) := by
      have h1 := cut_clean hc hi
      have hcop : (val (i+1)).Coprime (val (i+2)) := clean_last h1 (by omega) (by omega)
      have hiN := (inside hi _ (by omega) le_rfl).1
      have hN : 1 ≤ N := by omega
      have hu : val (i+1)*val (i+2) ≤ N^30 := by
        apply le_trans (Nat.mul_le_mul (hpoly _ (show i+1 ≤ N by omega)) (hpoly _ (show i+2 ≤ N by omega)))
        rw [←pow_add];exact Nat.pow_le_pow_right hN (by decide)
      refine pair_cost hcop hd ?_
      exact (hs _ B (Nat.mul_pos (pos _) (pos _)) hu).trans
        (add_le_add (Nat.cast_le.mpr (lower_slice hc hi)) le_rfl)
    have h := sum_le_sum low
    rw [sum_const,nsmul_eq_mul,←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
      mul_comm _ (2*(W:ℝ)),mul_comm _ (2:ℝ)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpair.2) hd)

  exact ⟨@boundary_size, @evens_bound, @blocker_pair, @slice_inequality⟩

/- The number of even entries contracts from one interval to the next. Summing yields few even entries above the missing prime. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem evenTail :
    let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
    let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
    let val (n:ℕ) := a (n+1)
    let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
    let Scale (p w : ℕ) : Prop :=
      (100000000 ≤ w) ∧
      (10 ≤ p) ∧
      ((w:ℝ)^5000 ≤ Real.log p) ∧
      ((Real.log (Real.log p))^200 ≤ w) ∧
      (10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)) ∧
      ((Real.log p)^10 ≤ p) ∧
      (w^5000 ≤ p)
    let aboveClean (B N : ℕ) := ∀ n, n+3 < N → B < val (n+3) → conflict n = 0
    let highEvens (B N : ℕ) :=
      (range N).filter fun i => B < val i ∧ 2 ∣ val i
    (∀ {N w C : ℕ} (_s : Scale N w) (_hc : C ≤ w), (C:ℝ)*√(N:ℝ) ≤ ((N/w^56:ℕ):ℝ)) ∧
    (∃ T : ℕ, ∀ N w B : ℕ, Scale N w → T ≤ w →
          (∀ i ≤ N, val i ≤ N^6) → 1 ≤ B → B ≤ N^6+1 → aboveClean (2*B) N →
          w*(highEvens (2*B) N).card ≤ 2*N) := by
  intro edge tri val conflict Scale aboveClean highEvens

  let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
  let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
  let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
  let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
  let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
  let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
  let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
  let level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊
  let raster (w : ℕ) := ∏ q ∈ Nat.primesLE (w^3200), q
  let cost (v : ℕ) : ℝ := (den v.primeFactors)⁻¹ ^ 2 - 1
  let pay (X : ℕ) := (Icc 1 X).sup fun m => 2^m.primeFactors.card
  let routes (X : ℕ) := insert 1 (Nat.primesLE X.sqrt)
  let ascent (B N : ℕ) :=
    (range N).filter fun i => 1 ≤ i ∧ val (i-1) ≤ B ∧ B < val i
  let descent (B N : ℕ) :=
    (range N).filter fun i => 1 ≤ i ∧ B < val (i-1) ∧ val i ≤ B
  let endsAt (B U N : ℕ) := insert N (descent B N ∪ ascent U N)
  let boundary (B U N : ℕ) := (endsAt B U N).biUnion fun j => Ico (j-3) j
  let evens (B W N : ℕ) := (range N).filter fun i => val i ∈ Ioc B (B+2*W) ∧ 2 ∣ val i
  let starts (B W N : ℕ) := evens B W N \ boundary B (B+2*W) N

  obtain ⟨_, _, _, _, _, _, gap_sieve⟩ :
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 < den D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), den D ≤ 1) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 ≤ wt D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 1 ≤ (4+4*wt D)*den D) ∧
      (∀ {m : ℕ} (_hm : 0 < m), (2 ^ m.primeFactors.card)^4 ≤ 16^16*m) ∧
      (∀ (A : ℕ), ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
            (W:ℝ) * den m.primeFactors ≤
              (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X) := densityProducts

  obtain ⟨scale_wp, scale_pn, scale_w1, scale_wr, scale_lp, _, _, _, _, _, _, _, _, _, _, _, _⟩ :
      (∀ {p w : ℕ} (_s : Scale p w), 0 < w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 0 < p) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < (w:ℝ)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), (100000000:ℝ) ≤ w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < Real.log p) ∧
      (Filter.Tendsto level Filter.atTop Filter.atTop) ∧
      (∀ᶠ p : ℕ in Filter.atTop, Scale p (level p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1000000 ≤ log (log p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {j : ℕ} (_hj : j ≤ 200), log (log p) ^ j ≤ w) ∧
      (∀ {X : ℕ} {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r) (_hu : ∀ r ∈ D, r ≤ X), wt D ≤ 2 * log X * (1 + log X)) ∧
      (∀ {p w m : ℕ} (_s : Scale p w) (_hm : 0 < m) (_hu : m ≤ p^30), 1 ≤ 50 * log (log p)^2 * den m.primeFactors) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^50000 ≤ N) ∧
      (∀ {N w : ℕ} {X : ℕ} (_s : Scale N w) (_hx : N ≤ X), ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {B : Finset ℕ}
          (_hb : B ⊆ Nat.primesLE p), (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w) ∧
      (∀ (w : ℕ), 1 ≤ raster w) ∧
      (∀ {w : ℕ} {q : ℕ} (_hp : q.Prime), q ∣ raster w ↔ q ≤ w^3200) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (raster w)^100 ≤ N) := numberScale

  obtain ⟨_, scaled_tail, _, _, _, _⟩ :
      (∃ B : ℕ, ∀ N ≥ B, ∀ i ≤ N, val i ≤ N^6) ∧
      (∃ B : ℕ, ∀ N w : ℕ, Scale N w → B ≤ w →
          w^62*(outliers (w^1152) (w^320) N).card ≤ N ∧ w*(excess (w^36) N).card ≤ N) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^62*(Nat.primesLE (w^1152*N)).card ≤ N) ∧
      (∀ {m X : ℕ} (_hm : 1 ≤ m) (_hu : m ≤ X), m.primeFactors.card < pay X) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^62*(raster w*(routes (w^1152*N)).card*(3*pay (w^1152*N))) ≤ N) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (w:ℝ)^62*(2*((w^1152*N:ℕ):ℝ) * ((w:ℝ)^320 / √((w^3200:ℕ):ℝ)) *
            (∑ r ∈ routes (w^1152*N), 1/(r:ℝ))) ≤ N) := earlyBounds

  obtain ⟨boundary_size, evens_bound, blocker_pair, slice_inequality⟩ :
      (∀ {B U N w : ℕ} (_s : Scale N w)
          (_ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N)
          (_hb : 1 ≤ B) (_hu : B ≤ U) (_hc : aboveClean B N), w^58*(boundary B U N).card ≤ N) ∧
      (∀ (B W N : ℕ), (evens B W N).card ≤ W) ∧
      (∀ {B W N Z : ℕ} (_hc : aboveClean B N)
          (_hb : 1 ≤ B) (_hw : 1 ≤ W) (_hz : B+2*W ≤ Z), 2*(starts B W N).card ≤ W ∧
          (∑ i ∈ starts B W N, (cost (val (i+1)) + cost (val (i+2)))) ≤
            0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2) ∧
      (∀ {B W N C Z : ℕ}
          (_hs : ∀ m A : ℕ, 1 ≤ m → m ≤ N^30 →
            (W:ℝ) * den m.primeFactors ≤
              (((Ioc A (A+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt N)
          (_hpoly : ∀ i ≤ N, val i ≤ N^6)
          (_hc : aboveClean (2*(B+W)) N) (_hw : 1 ≤ W)
          (_hz : 2*(B+W)+2*W ≤ Z), 2*(W:ℝ)*(starts (2*(B+W)) W N).card ≤
            ((evens (2*B) W N).card + (C:ℝ)*Real.sqrt N) *
            (2*(starts (2*(B+W)) W N).card + (0.96 * W + (10+10*Real.log Z*(1+Real.log Z))^2))) := slicePairs

  have floor_scale {N w : ℕ} (s : Scale N w) {k : ℕ} (hk : k ≤ 5000) :
      1 ≤ N / w^k ∧ w^k * (N / w^k) ≤ N ∧ N ≤ 2*w^k*(N / w^k) := by
    have hw := (scale_wp s)
    have hx : w^k ≤ N := (Nat.pow_le_pow_right hw hk).trans s.2.2.2.2.2.2
    have hpos : 0 < w^k := Nat.pow_pos hw
    have h1 : 1 ≤ N / w^k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa)
    have h2 := Nat.lt_mul_div_succ N hpos
    refine ⟨h1,Nat.mul_div_le _ _,h2.le.trans ?_⟩
    rw [mul_right_comm 2, mul_comm _ (w^k)]
    exact Nat.mul_le_mul_left _ (by omega)

  have square_loss {N w C : ℕ} (s : Scale N w) (hc : C ≤ w) :
      (C:ℝ)*√(N:ℝ) ≤ ((N/w^56:ℕ):ℝ) := by
    have hw := (scale_wp s)
    have hn := (scale_pn s)
    have hp : w^58 ≤ (N:ℝ).sqrt := by
      apply Real.le_sqrt_of_sq_le
      rw [←pow_mul]
      exact_mod_cast (Nat.pow_le_pow_right hw (by decide : 58*2 ≤ 5000)).trans s.2.2.2.2.2.2
    have hh : 2*w^56*C ≤ w^58 :=
      calc
        _ ≤ w*w^56*w := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by have := s.1;omega)) hc
        _ = _ := by rw [←pow_succ',←pow_succ]
    have hl : ((2*w^56*C:ℕ):ℝ) ≤ √(N:ℝ) := (Nat.cast_le.mpr hh).trans (by rwa [Nat.cast_pow])
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by positivity : 0 < 2*w^56) : (0:ℝ)<↑(2*w^56:ℕ))
    rw [←mul_assoc,←Nat.cast_mul,←Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    rw [Real.mul_self_sqrt (by positivity)]
    exact Nat.cast_le.mpr (floor_scale s (by decide)).2.2

  have log_loss {N w : ℕ} (s : Scale N w) :
      (10+10*Real.log ((N^12:ℕ):ℝ)*(1+Real.log ((N^12:ℕ):ℝ)))^2 ≤ ((N/w^56:ℕ):ℝ) := by
    let L := Real.log N
    have hl : 1 < L := (scale_lp s)
    have h0 : 0 < L := zero_lt_one.trans hl
    have hw := (scale_wp s)
    have h1 : (10+10*Real.log ((N^12:ℕ):ℝ)*(1+Real.log ((N^12:ℕ):ℝ)))^2 ≤ (2000*L^2)^2 := by
      rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
      apply pow_le_pow_left₀
      · have : 0 < Real.log N := h0
        positivity
      change 10+10*(12*L)*(1+12*L) ≤ _
      nlinarith only [hl]
    apply le_trans h1
    apply le_of_mul_le_mul_left _ (show 0 < 2*(w:ℝ)^56 by positivity)
    calc
      _ = 8000000*(w:ℝ)^56 * L^4 := by ring
      _ ≤ (w:ℝ)^57 * L^4 := by
        rw [pow_succ' (w:ℝ) 56]
        gcongr
        linarith only [(scale_wr s)]
      _ ≤ L * L^4 := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (scale_w1 s).le (by decide : 57 ≤ 5000)).trans s.2.2.1) (by positivity)
      _ ≤ N := by rw [←pow_succ'];exact (pow_le_pow_right₀ hl.le (by decide : 5 ≤ 10)).trans s.2.2.2.2.2.1
      _ ≤ _ := by exact_mod_cast (floor_scale s (by decide : 56 ≤ 5000)).2.2

  have width_loss {N w : ℕ} (s : Scale N w) :
      10000*(N/w^56) ≤ N/w^5 := by
    have hw := (scale_wp s)
    rw [Nat.le_div_iff_mul_le (by positivity)]
    rw [Nat.mul_right_comm]
    refine (Nat.mul_le_mul_right _ ?_).trans (Nat.mul_div_le N (w^56))
    apply le_trans (Nat.mul_le_mul_right _ (show 10000 ≤ w by have := s.1;omega))
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hw (by decide)

  have contract_cost {W R e g f j : ℕ} {u v : ℝ}
      (hw : 1 ≤ W) (hr : 10000*R ≤ W) (hg : 2*g ≤ W)
      (he : e ≤ g+R) (hf : f ≤ j+R)
      (hu : 0 ≤ u) (hu' : u ≤ R) (hv : v ≤ R)
      (h : 2*(W:ℝ)*j ≤ ((e:ℝ)+u)*(2*j+(0.96*W+v))) :
      100*f ≤ 98*e+200*R := by
    let d := (e:ℝ)+u
    have hd : 0 ≤ d := by unfold d;positivity
    have hp : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
    have hr' : 10000*(R:ℝ) ≤ W := by exact_mod_cast hr
    have hg' : 2*(g:ℝ) ≤ W := by exact_mod_cast hg
    have he' : (e:ℝ) ≤ g+R := by exact_mod_cast he
    have hf' : (f:ℝ) ≤ j+R := by exact_mod_cast hf
    have hd' : 1000*d ≤ 501*W := by unfold d;linarith only [hr',he',hg',hu',Nat.cast_nonneg (α:=ℝ) R]
    have hv' : 0.96*W+v ≤ 0.961*W := by linarith only [hv,hr',hp]
    have h1 : 100*(j:ℝ) ≤ 98*d := by
      apply le_of_mul_le_mul_left _ hp
      change 2*(W:ℝ)*j ≤ d * _ at h
      linarith only [h,mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) j),
        mul_le_mul_of_nonneg_left hv' hd, mul_nonneg hp.le hd]
    have h2 : 100*(f:ℝ) ≤ 98*e+200*R := by
      unfold d at h1
      linarith only [h1,hf',hu',Nat.cast_nonneg (α:=ℝ) R]
    exact_mod_cast h2

  have few_exits {N w B W : ℕ} (s : Scale N w)
      (ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N)
      (hb : 1 ≤ B) (hc : aboveClean B N) :
      (evens B W N).card ≤ (starts B W N).card + N/w^56 := by
    have hw := (scale_wp s)
    refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ?_ _)
    rw [Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by decide : 56 ≤ 58))).trans
      (boundary_size s ho hb (Nat.le_add_right ..) hc)

  have e_step {B w N C : ℕ} (s : Scale N w) (hC : C ≤ w)
      (hs : ∀ m A W : ℕ, 1 ≤ m → m ≤ N^30 →
        (W:ℝ) * den m.primeFactors ≤
          (((Ioc A (A+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt N)
      (hpoly : ∀ i ≤ N, val i ≤ N^6)
      (ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N)
      (hb : 1 ≤ B) (hc : aboveClean (2*B) N)
      (hz : 2*(B+N/w^5)+2*(N/w^5) ≤ N^12) :
      100*(evens (2*(B+N/w^5)) (N/w^5) N).card ≤
        98*(evens (2*B) (N/w^5) N).card + 200*(N/w^56) := by
    have hw := (floor_scale s (by decide : 5 ≤ 5000)).1
    have hc' : aboveClean (2*(B+N/w^5)) N := fun i hi hx => hc i hi (by omega)
    have h := slice_inequality (C:=C) (fun m A => hs m A _) hpoly hc' hw hz
    exact contract_cost hw (width_loss s)
      (blocker_pair hc (by omega) hw (le_refl _)).1
      (few_exits s ho (by omega) hc) (few_exits s ho (by omega) hc')
      (by positivity) (square_loss s hC) (log_loss s) h

  have telescoped (f : ℕ → ℕ) (W R m : ℕ) (hf : f 0 ≤ W)
      (h : ∀ j < m, 100*f (j+1) ≤ 98*f j + 200*R) :
      (∑ j ∈ range m, f j) ≤ 50*W+100*m*R := by
    have hg := sum_le_sum (s:=range m) (fun j hj => h j (mem_range.mp hj))
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at hg
    have hh := sum_range_succ' f m
    rw [sum_range_succ f m] at hh
    linarith only [hh,hg,hf,Nat.zero_le (f m)]

  have band_cover (B W N m : ℕ) :
      evens (2*B) (m*W) N ⊆ (range m).biUnion (fun j => evens (2*(B+j*W)) W N) := by
    induction m with
    | zero => simp [evens]
    | succ m ih =>
      intro i hi
      obtain ⟨hi,hv,hd⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hv
      rw [Nat.succ_mul m W] at hu
      rw [range_add_one,biUnion_insert]
      rcases le_or_gt (val i) (2*(B+m*W)) with h|h
      · exact mem_union_right _ (ih (mem_filter.mpr ⟨hi,mem_Ioc.mpr ⟨hl,by omega⟩,hd⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hi,mem_Ioc.mpr ⟨h,by omega⟩,hd⟩)

  have slab_end {B N w j : ℕ} (s : Scale N w) (hb : B ≤ N^6+1) (hj : j < w^42) :
      2*(B+j*(N/w^5)+N/w^5)+2*(N/w^5) ≤ N^12 := by
    have hN : 10 ≤ N := s.2.1
    have hn : 1 ≤ N := (scale_pn s)
    have hw : w^42 ≤ N := (Nat.pow_le_pow_right (scale_wp s) (by decide : 42 ≤ 5000)).trans s.2.2.2.2.2.2
    have hl : N ≤ N^6 := Nat.le_self_pow (by decide) _
    have hm : (j+1)*(N/w^5) ≤ N^6 := by
      refine (Nat.mul_le_mul (le_trans hj hw) (Nat.div_le_self ..)).trans ?_
      rw [←sq];exact Nat.pow_le_pow_right hn (by decide)
    have hx : 10*N^6 ≤ N^12 := by
      rw [show N^12=N^6*N^6 by rw [←pow_add]]
      exact Nat.mul_le_mul_right _ (hN.trans hl)
    rw [Nat.succ_mul] at hm
    have := Nat.div_le_self N (w^5)
    omega

  have slab_sum {B N w C : ℕ} (s : Scale N w) (hC : C ≤ w)
      (hs : ∀ m A W : ℕ, 1 ≤ m → m ≤ N^30 →
        (W:ℝ) * den m.primeFactors ≤
          (((Ioc A (A+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt N)
      (hpoly : ∀ i ≤ N, val i ≤ N^6)
      (ho : w^62*(outliers (w^1152) (w^320) N).card ≤ N)
      (hb : 1 ≤ B) (hm : B ≤ N^6+1) (hc : aboveClean (2*B) N) :
      w*(evens (2*B) (w^42*(N/w^5)) N).card ≤ N := by
    let W := N / w^5
    let R := N / w^56
    let m := w^42
    let f (j : ℕ) := (evens (2*(B+j*W)) W N).card
    have hf : f 0 ≤ W := by simpa [f] using evens_bound (2*B) W N
    have hstep (j : ℕ) (hj : j < m) : 100*f (j+1) ≤ 98*f j+200*R := by
      unfold f
      rw [Nat.succ_mul j W,←Nat.add_assoc B]
      exact e_step s hC hs hpoly ho (by omega) (fun n hn hx => hc n hn (by omega)) (slab_end s hm hj)
    have h := (card_le_card (band_cover B W N m)).trans
      (card_biUnion_le.trans (telescoped f W R m hf hstep))
    have hw := (scale_wp s)
    have h1 : w^5*W ≤ N := Nat.mul_div_le _ _
    have h2 : w^5*(m*R) ≤ N := by
      unfold m R
      rw [←mul_assoc,←pow_add]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by decide : 5+42 ≤ 56))).trans
        (Nat.mul_div_le _ _)
    have h3 : 200*w ≤ w^5 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (le_trans (show 200 ≤ w by have := s.1;omega)
        (Nat.le_self_pow (by decide) _))
    change w*(evens (2*B) (m*W) N).card ≤ N
    refine (Nat.mul_le_mul_left _ h).trans ?_
    linarith only [h1,h2,Nat.mul_le_mul_right W h3,Nat.mul_le_mul_right (m*R) h3,
      Nat.zero_le (w*W),Nat.zero_le (w*(m*R))]

  have sparse_high :
      ∃ T : ℕ, ∀ N w B : ℕ, Scale N w → T ≤ w →
        (∀ i ≤ N, val i ≤ N^6) → 1 ≤ B → B ≤ N^6+1 → aboveClean (2*B) N →
        w*(highEvens (2*B) N).card ≤ 2*N := by
    obtain ⟨C,_,hc⟩ := gap_sieve
    obtain ⟨P,hp⟩ := scaled_tail
    refine ⟨C+P,?_⟩
    intro N w B s hT hpoly hb hm hclean
    obtain ⟨ho,ht⟩ := hp N w s (by omega)
    have h := slab_sum s (show C ≤ w by omega) (fun m a v => hc N m a v (scale_pn s)) hpoly ho hb hm hclean
    have hw := (scale_wp s)
    have he : w^36*N ≤ 2*(w^42*(N/w^5)) := by
      have hh := Nat.mul_le_mul_left (w^36) (floor_scale s (by decide : 5 ≤ 5000)).2.2
      refine hh.trans ?_
      rw [show w^36*(2*w^5*(N/w^5))=2*(w^41*(N/w^5)) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by decide)))
    have hs : highEvens (2*B) N ⊆ evens (2*B) (w^42*(N/w^5)) N ∪ excess (w^36) N := by
      intro i hi
      obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
      rcases le_or_gt (val i) (w^36*N) with hl|hl
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,mem_Ioc.mpr ⟨h1,by omega⟩,h2⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hi,hl⟩)
    refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..))).trans ?_
    rw [Nat.mul_add,two_mul N]
    exact Nat.add_le_add h ht

  exact ⟨@square_loss, @sparse_high⟩

open Filter in
/- A mixed first appearance would force many such even values. Consequently only finitely many prime inversions are possible. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem firstAppearing :
    let val (n:ℕ) := a (n+1)
    (∃ B : ℕ, ∀ N ≥ B, ∀ p : ℕ, p.Prime →
        p ∣ val N → (∀ i < N, ¬p ∣ val i) → val N = p) ∧
    (∃ B : ℕ, ∀ p ≥ B, p.Prime →
        ∃ i, val i = p ∧ ∀ j < i, ¬ p ∣ val j) ∧
    (∃ T : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → T ≤ j →
          (a i).Prime → (a j).Prime → a i < a j) ∧
    (∃ B : ℕ, ∀ n ≥ B, ∀ p : ℕ, p.Prime →
        a (n+4) = p*(a (n+1)*a (n+2)*a (n+3)).minFac → ∃ i < n+3, p ∣ a (i+1)) := by
  intro val

  let J (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / Real.sqrt p)⁻¹
  let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0
  let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c
  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d
  let Missing (m : ℕ) : Prop := 0 < m ∧ ∀ i, val i ≠ m
  let used (N : ℕ) := (range N).image val
  let Supports (m b : ℕ) := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ b
  let mask (n : ℕ) := val n * val (n+1) * val (n+2)
  let conflict (n : ℕ) := tri (val n) (val (n+1)) (val (n+2))
  let Fits (n x : ℕ) : Prop := quad (val n) (val (n+1)) (val (n+2)) x = 1
  let Small (n M : ℕ) := ∃ r, 0 < r ∧ r ≤ M ∧ Fits n r
  let Entry : Prop :=
    ∀ i p : ℕ, p.Prime → p ∣ val i → (∀ j < i, ¬ p ∣ val j) →
      (3 ≤ i → conflict (i-3) = 1)
  let excess (K N : ℕ) := (range N).filter fun i => K*N < val i
  let spikes (X t : ℕ) := (Icc 1 X).filter fun v => (t:ℝ) < J v ^ 6
  let touched (D : Finset ℕ) (r : ℕ) := D.biUnion fun i => (Icc (i+1) (i+r))
  let hot (K t N : ℕ) := (range N).filter fun i => K*N < val i ∨ (t:ℝ) < J (val i)^6
  let Tight : Prop := ∀ A : ℕ, ∃ K B : ℕ, 1 ≤ K ∧ ∀ N ≥ B, A*(excess K N).card ≤ N
  let outliers (K Y N : ℕ) := range 3 ∪ hot K Y N ∪ touched (hot K Y N) 3
  let slides (p Q t N : ℕ) :=
    (used N).filter fun x => p ∣ x ∧ p*Q < x ∧ x - t*Q ∉ used N
  let SlideLaw : Prop :=
    ∀ d p : ℕ, 0 < d → p.Prime → ¬ p ∣ d → ∀ A : ℕ,
      ∃ Q B : ℕ, 0 < Q ∧ d ∣ Q ∧ ¬ p ∣ Q ∧ ∀ N ≥ B, ∀ t : ℕ,
        1 ≤ t → t < p → A*(slides p Q t N).card ≤ N
  let multiples (d N : ℕ) := ((used N).filter fun x => d ∣ x).card
  let den (D : Finset ℕ) := ∏ r ∈ D, (1 - 1 / (r:ℝ))
  let wt (D : Finset ℕ) := ∑ r ∈ D, Real.log r / ((r:ℝ)-1)
  let Scale (p w : ℕ) : Prop :=
    (100000000 ≤ w) ∧
    (10 ≤ p) ∧
    ((w:ℝ)^5000 ≤ Real.log p) ∧
    ((Real.log (Real.log p))^200 ≤ w) ∧
    (10^16 * (Real.log w)^2 ≤ Real.log (Real.log p)) ∧
    ((Real.log p)^10 ≤ p) ∧
    (w^5000 ≤ p)
  let level (p : ℕ) : ℕ := ⌊(log (log p))^201⌋₊
  let raster (w : ℕ) := ∏ q ∈ Nat.primesLE (w^3200), q
  let pay (X : ℕ) := (Icc 1 X).sup fun m => 2^m.primeFactors.card
  let routes (X : ℕ) := insert 1 (Nat.primesLE X.sqrt)
  let aboveClean (B N : ℕ) := ∀ n, n+3 < N → B < val (n+3) → conflict n = 0
  let highEvens (B N : ℕ) :=
    (range N).filter fun i => B < val i ∧ 2 ∣ val i

  obtain ⟨_, _, _, _, _, _, pos, val_inj, _, selection, eventually_large, used_iff, _, _, _, edge_mono, _, _, support_edge, _, _, mask_pos, _, fits_scale, clash_le, _, hit_fits, index_dvd, val_gt_one, entry_le, _, mixed⟩ :
      (∀ (x y : ℕ), edge x y=edge y x) ∧
      (∀ (x y : ℕ), edge x y≤1) ∧
      (∀ {x y : ℕ} (_h : x.Coprime y), edge x y=0) ∧
      (∀ {x y : ℕ} (_hx : 0< x) (_h : edge x y=0), x.Coprime y) ∧
      (∀ (p y:ℕ) (_hp:p.Prime), edge p y=if p∣y then 1 else 0) ∧
      (val 0=1 ∧ val 1=2 ∧ val 2=3) ∧
      (∀ (n:ℕ), 0< val n) ∧
      (Function.Injective val) ∧
      (∀ (n:ℕ), quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1) ∧
      (∀ {n x:ℕ} (_xp:0< x) (_nu:∀i< n+3,val i≠x)
          (_rule:quad (val n) (val (n+1)) (val (n+2)) x=1), val (n+3)≤ x) ∧
      (∀ (B:ℕ), ∃N,∀n≥ N,B< val n) ∧
      (∀ {x N : ℕ}, x ∈ used N ↔ ∃ i < N, val i = x) ∧
      (∀ (N : ℕ), (used N).card = N) ∧
      (∀ {x N : ℕ} (_h : x ∈ used N), 0 < x) ∧
      (∀ {n x N : ℕ} (_hn : n+3 < N) (_hx : 0 < x) (_hl : x < val (n+3))
          (_h : quad (val n) (val (n+1)) (val (n+2)) x = 1), x ∈ used N) ∧
      (∀ {a b : ℕ} (_h : a ∣ b) (v : ℕ) (_hv : 0 < v), edge v a ≤ edge v b) ∧
      (∀ {p v m : ℕ} (_hp : 1 < p) (_h : p ∣ v) (_g : p ∣ m) (_hv : 0 < v), edge v m = 1) ∧
      (∀ {m : ℕ} (_hm : Missing m) (n : ℕ) (_h : m < val (n+3)), quad (val n) (val (n+1)) (val (n+2)) m ≠ 1) ∧
      (∀ {m b : ℕ} (_h : Supports m b) (v : ℕ) (_hv : 0 < v), edge v m ≤ edge v b) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬ Supports m (val j)) ∧
      (∀ {m : ℕ} (_hm : Missing m), ∃ i, ∀ j ≥ i, ¬m ∣ val j) ∧
      (∀ (n : ℕ), 0 < mask n) ∧
      (∀ {p n : ℕ} (_hp : p.Prime), p ∣ mask n ↔
          p ∣ val n ∨ p ∣ val (n+1) ∨ p ∣ val (n+2)) ∧
      (∀ {n r z : ℕ} (_hr : Fits n r) (_hz : z.Coprime (mask n)), Fits n (z*r)) ∧
      (∀ (n : ℕ), conflict n ≤ 1) ∧
      (∀ {n : ℕ} (_h : conflict n = 1), Fits n 1) ∧
      (∀ {p n : ℕ} (_hc : conflict n = 0) (_hp : p.Prime) (_hd : p ∣ mask n), Fits n p) ∧
      (∀ {i n : ℕ} (_hi : n ≤ i) (_hj : i ≤ n+2), val i ∣ mask n) ∧
      (∀ {j : ℕ} (_hj : 1 ≤ j), 1 < val j) ∧
      (∀ {i p : ℕ} (_hp : p.Prime) (_he : ∀ j < i, ¬ p ∣ val j)
          (_hc : 3 ≤ i → conflict (i-3) = 1), val i ≤ p) ∧
      (∀ (_h : Entry), ∀ i j : ℕ, i < j → (val i).Prime → (val j).Prime → val i < val j) ∧
      (∀ {n p : ℕ} (_hp : p.Prime) (_hd : p ∣ val (n+3))
          (_he : ∀ j < n+3, ¬ p ∣ val j) (_h0 : conflict n = 0), ∃ r, Nat.Prime r ∧ r ∣ mask n ∧ val (n+3) = p*r ∧
            ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) := greedyWindows

  obtain ⟨_, _, _, _, _, _, tight⟩ :
      (∀ {n t : ℕ} (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), J (mask n)^2 ≤ (t:ℝ)) ∧
      (∀ {n M t N : ℕ} (_hn : n+3 < N) (_hs : Small n M)
          (_h : ∀ i, n ≤ i → i < n+3 → J (val i)^6 ≤ t), val (n+3) ≤ M*(t*N+1)) ∧
      (∀ (D : Finset ℕ) (r : ℕ), (touched D r).card ≤ r * D.card) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X t : ℕ, t^4*(spikes X t).card ≤ C*X) ∧
      (∀ (K t N : ℕ), (hot K t N).card ≤ (excess K N).card + (spikes (K*N) t).card) ∧
      (∀ {N C : ℕ} (_hn : 1 ≤ N) (_hc : ∀ X u, u^4*(spikes X u).card ≤ C*X)
          (t : ℕ) (_ht : 12^9 ≤ t), t*(excess (t^18) N).card ≤ 2*(6*C+20)*N) ∧
      (Tight) := tailBound

  obtain ⟨_, _, _, _, single_support⟩ :
      (∀ {m : ℕ} (_h : m < 2*m.totient), ∃ i, val i = m) ∧
      (∀ {m p d : ℕ} (_hm : 0 < m) (_hp : p.Prime)
          (_hd : 0 < d) (_hf : 4*d < 5*d.totient)
          (_h : ∀ i, edge (val i) m ≤ edge (val i) p + edge (val i) d), ∃ i, val i = m) ∧
      (∀ {m p q : ℕ} (_hm : 0 < m) (_hp : p.Prime) (_hq : q.Prime)
          (_h5 : 5 ≤ q) (_hs : Supports m (p*q)), ∃ i, val i = m) ∧
      (∀ (K A : ℕ) (_hk : 1 ≤ K) (_ha : 1 ≤ A), ∃ L N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ, S ⊆ Icc 1 (K*N) →
            (∀ v ∈ S, ∀ p : ℕ, p.Prime → p ≤ L → ¬p ∣ v) → A*S.card < N) ∧
      (∀ {m p : ℕ} (_hm : 0 < m) (_hp : p.Prime) (_hs : Supports m p), ∃ i, val i = m) := supportCoverage

  obtain ⟨positive_prime, _, _, _⟩ :
      (∀ (_s : Tight) {p : ℕ} (_hp : p.Prime), ∃ C B : ℕ, 1 ≤ C ∧ ∀ N ≥ B, N ≤ C*multiples p N) ∧
      (∀ (_hs : SlideLaw) {p d : ℕ} (_hd : 0 < d) (_hp : p.Prime) (_hpd : ¬ p ∣ d)
          (A : ℕ), ∃ B : ℕ, ∀ N ≥ B,
            A*p*multiples p N + A*multiples d N ≤ A*N + A*p*multiples (d*p) N + N) ∧
      (∀ (_h : H1), Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) ∧
      (∀ (_h : H2), ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j) := primeCounts

  obtain ⟨_, _, _, _, _, _, gap_sieve⟩ :
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 < den D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), den D ≤ 1) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 0 ≤ wt D) ∧
      (∀ {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r), 1 ≤ (4+4*wt D)*den D) ∧
      (∀ {m : ℕ} (_hm : 0 < m), (2 ^ m.primeFactors.card)^4 ≤ 16^16*m) ∧
      (∀ (A : ℕ), ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → (2^m.primeFactors.card)^A ≤ C*m) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ X m B W : ℕ, 1 ≤ X → 1 ≤ m → m ≤ X^30 →
            (W:ℝ) * den m.primeFactors ≤
              (((Ioc B (B+W)).filter (fun k => k.Coprime m)).card:ℝ) + C * Real.sqrt X) := densityProducts

  obtain ⟨scale_wp, scale_pn, _, _, _, level_top, scale_eventually, llarge, lpow, _, den_poly, _, _, _, _, _, _⟩ :
      (∀ {p w : ℕ} (_s : Scale p w), 0 < w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 0 < p) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < (w:ℝ)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), (100000000:ℝ) ≤ w) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1 < Real.log p) ∧
      (Filter.Tendsto level Filter.atTop Filter.atTop) ∧
      (∀ᶠ p : ℕ in Filter.atTop, Scale p (level p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w), 1000000 ≤ log (log p)) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {j : ℕ} (_hj : j ≤ 200), log (log p) ^ j ≤ w) ∧
      (∀ {X : ℕ} {D : Finset ℕ} (_h : ∀ r ∈ D, Nat.Prime r) (_hu : ∀ r ∈ D, r ≤ X), wt D ≤ 2 * log X * (1 + log X)) ∧
      (∀ {p w m : ℕ} (_s : Scale p w) (_hm : 0 < m) (_hu : m ≤ p^30), 1 ≤ 50 * log (log p)^2 * den m.primeFactors) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^50000 ≤ N) ∧
      (∀ {N w : ℕ} {X : ℕ} (_s : Scale N w) (_hx : N ≤ X), ((Nat.primesLE X).card : ℝ) * log N ≤ 7 * X) ∧
      (∀ {p w : ℕ} (_s : Scale p w) {B : Finset ℕ}
          (_hb : B ⊆ Nat.primesLE p), (∑ r ∈ B, 1/(r:ℝ)) ≤ 2*w) ∧
      (∀ (w : ℕ), 1 ≤ raster w) ∧
      (∀ {w : ℕ} {q : ℕ} (_hp : q.Prime), q ∣ raster w ↔ q ≤ w^3200) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (raster w)^100 ≤ N) := numberScale

  obtain ⟨poly_bound, _, _, _, _, _⟩ :
      (∃ B : ℕ, ∀ N ≥ B, ∀ i ≤ N, val i ≤ N^6) ∧
      (∃ B : ℕ, ∀ N w : ℕ, Scale N w → B ≤ w →
          w^62*(outliers (w^1152) (w^320) N).card ≤ N ∧ w*(excess (w^36) N).card ≤ N) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^62*(Nat.primesLE (w^1152*N)).card ≤ N) ∧
      (∀ {m X : ℕ} (_hm : 1 ≤ m) (_hu : m ≤ X), m.primeFactors.card < pay X) ∧
      (∀ {N w : ℕ} (_s : Scale N w), w^62*(raster w*(routes (w^1152*N)).card*(3*pay (w^1152*N))) ≤ N) ∧
      (∀ {N w : ℕ} (_s : Scale N w), (w:ℝ)^62*(2*((w^1152*N:ℕ):ℝ) * ((w:ℝ)^320 / √((w^3200:ℕ):ℝ)) *
            (∑ r ∈ routes (w^1152*N), 1/(r:ℝ))) ≤ N) := earlyBounds

  obtain ⟨square_loss, sparse_high⟩ :
      (∀ {N w C : ℕ} (_s : Scale N w) (_hc : C ≤ w), (C:ℝ)*√(N:ℝ) ≤ ((N/w^56:ℕ):ℝ)) ∧
      (∃ T : ℕ, ∀ N w B : ℕ, Scale N w → T ≤ w →
            (∀ i ≤ N, val i ≤ N^6) → 1 ≤ B → B ≤ N^6+1 → aboveClean (2*B) N →
            w*(highEvens (2*B) N).card ≤ 2*N) := evenTail

  have even_before {B N : ℕ} :
      multiples 2 N ≤ B+(highEvens B N).card := by
    let E := (range N).filter fun i => 2 ∣ val i
    have he : multiples 2 N = E.card := by
      unfold multiples used; rw [filter_image,card_image_of_injective _ val_inj]
    let D := (range N).filter fun i => val i ≤ B
    have hd : D.card ≤ B := by
      have hh := card_le_card_of_injOn val (show Set.MapsTo val ↑D ↑(Icc 1 B) from
        fun i hi => mem_Icc.mpr ⟨pos _,(mem_filter.mp hi).2⟩) val_inj.injOn
      simpa using hh
    have hs : E ⊆ D ∪ highEvens B N := by
      intro i hi
      obtain ⟨h0,h1⟩ := mem_filter.mp hi
      rcases le_or_gt (val i) B with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h0,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨h0,h,h1⟩)
    rw [he]
    exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right hd _))

  have fresh_clean {N p B : ℕ} (hp : p.Prime) (hB : p ≤ B)
      (he : ∀ i < N, ¬ p ∣ val i) : aboveClean B N := by
    intro n hn hx
    by_contra ht
    have hh := entry_le (i:=n+3) hp (fun i hi => he i (hi.trans hn)) (by
      intro _
      rw [Nat.add_sub_cancel]
      have := clash_le n
      omega)
    omega

  have double_fits {r n : ℕ} (hc : conflict n = 0)
      (hr : r.Prime) (hd : r ∣ mask n)
      (hl : ∀ s, Nat.Prime s → s ∣ mask n → r ≤ s) : Fits n (2*r) := by
    have ho := hit_fits hc hr hd
    by_cases h : 2 ∣ mask n
    · have hr2 : r=2 := Nat.le_antisymm (hl 2 Nat.prime_two h) hr.two_le
      subst r
      have eq (i : ℕ) : edge (val i) (2*2) = edge (val i) 2 :=
        Nat.le_antisymm (support_edge (fun _ hq hv => (hq.dvd_mul.mp hv).elim id id) _ (pos _))
          (edge_mono (dvd_mul_right ..) _ (pos _))
      unfold Fits quad
      rw [eq,eq,eq]
      exact ho
    exact fits_scale ho (Nat.prime_two.coprime_iff_not_dvd.mpr h)

  have forced_high {n p : ℕ} (hp : p.Prime) (hl : 16 ≤ p)
      (hd : p ∣ val (n+3)) (he : ∀ i < n+3, ¬ p ∣ val i) (hc : conflict n = 0) :
      ((Ioc (p/3) (p/3+p/8)).filter fun k => k.Coprime (mask n)).card ≤
        (highEvens (2*(p/2+1)) (n+3)).card := by
    obtain ⟨r,hr,hrd,hv,hmin⟩ := mixed hp hd he hc
    have hf := double_fits hc hr hrd hmin
    apply le_trans _ (card_image_le (f:=val))
    apply card_le_card_of_injOn (fun k => k*(2*r))
    · intro k hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      obtain ⟨h0,h1⟩ := mem_Ioc.mp hk
      have hl' : 2*(p/2+1) < k*(2*r) := by
        have hu := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 hr.two_le)
        omega
      have hh : k*(2*r) < val (n+3) := by
        rw [hv,←Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hr.pos
      have hu : k*(2*r) ∈ used (n+3) := by
        by_contra h
        exact not_le.mpr hh (selection (by omega)
          (fun j hj eq => h (used_iff.mpr ⟨j,hj,eq⟩)) (fits_scale hf hk'))
      obtain ⟨j,hj,hk⟩ := used_iff.mp hu
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,
        hl'.trans_eq hk.symm,by rw [hk];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _⟩,hk⟩
    intro u _ v _ e
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by decide) hr.pos) e

  have prefix_control {N p C w : ℕ} (s : Scale N w) (hp : p.Prime)
      (hc : 100*C ≤ w) (h1 : N ≤ C*multiples 2 N)
      (h2 : w*(highEvens (2*(p/2+1)) N).card ≤ 2*N) :
      16 ≤ p ∧ N ≤ 64*C*(p/8) := by
    let F := (highEvens (2*(p/2+1)) N).card
    have hh : N ≤ C*(2*p+F) := by
      refine h1.trans (Nat.mul_le_mul_left C ((even_before (B:=2*(p/2+1))).trans ?_))
      change 2*(p/2+1)+F ≤ _
      have := hp.two_le
      omega
    have h3 := Nat.mul_le_mul_right F hc
    change w*F ≤ 2*N at h2
    have h4 : N ≤ 4*C*p := by linarith only [hh,h2,h3,Nat.zero_le N]
    have h5 : 16 ≤ p := by
      by_contra! hlt
      have hm := Nat.mul_le_mul_left (4*C) (show p ≤ 15 by omega)
      have hw := (Nat.le_self_pow (by decide : 5000 ≠ 0) w).trans s.2.2.2.2.2.2
      linarith only [hm,h4,hw,hc,(scale_pn s)]
    refine ⟨h5,h4.trans ?_⟩
    linarith only [Nat.mul_le_mul_left C (show p ≤ 16*(p/8) by omega)]

  have capacity_gap {N F H C w : ℕ} {d : ℝ} (s : Scale N w)
      (hw : (10000*C)^2 < w) (hc : N ≤ 64*C*F) (hh : w*H ≤ 2*N)
      (hd : 1 ≤ 50*Real.log (Real.log N)^2*d)
      (he : (F:ℝ)*d ≤ (H:ℝ) + ((N/w^56:ℕ):ℝ)) : False := by
    let L := Real.log (Real.log N)
    have hL : 0 ≤ L := by unfold L;linarith only [llarge s]
    have hp := (scale_wp s)
    have hw' : (10000*(C:ℝ))^2 < w := by exact_mod_cast hw
    have h0 : 0 < (w:ℝ) := by exact_mod_cast hp
    have h1 : 9600*(C:ℝ)*L^2 < w := by
      apply lt_of_pow_lt_pow_left₀ (n:=2) h0.le
      calc
        _ ≤ (10000*(C:ℝ))^2*w := by
          rw [mul_pow,←pow_mul]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr;norm_num) 2)
            (lpow s (by decide : 2*2 ≤ 200)) (by positivity) (by positivity)
        _ < (w:ℝ)*w := mul_lt_mul_of_pos_right hw' h0
        _ = _ := (sq _).symm
    have h2 : (w:ℝ)*(F*d) ≤ 3*N := by
      have ha : w*(N/w^56) ≤ N := (Nat.mul_le_mul_right _
        (Nat.le_self_pow (by decide : 56 ≠ 0) w)).trans (Nat.mul_div_le ..)
      have h3 : (w:ℝ)*H ≤ 2*N := by exact_mod_cast hh
      have h4 : (w:ℝ)*((N/w^56:ℕ):ℝ) ≤ N := by exact_mod_cast ha
      linarith only [h3,h4,mul_le_mul_of_nonneg_left he h0.le]
    have h3 : (N:ℝ) ≤ 64*C*F := by exact_mod_cast hc
    have h4 : 1 ≤ 50*L^2*d := hd
    have hn : (0:ℝ) < N := Nat.cast_pos.mpr (scale_pn s)
    linarith only [mul_lt_mul_of_pos_right h1 hn,mul_le_mul_of_nonneg_left h3 h0.le,
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ 64*(w:ℝ)*C*F by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3200*(C:ℝ)*L^2 by positivity)]

  have eventually_singleton : ∃ B : ℕ, ∀ N ≥ B, ∀ p : ℕ, p.Prime →
      p ∣ val N → (∀ i < N, ¬p ∣ val i) → val N = p := by
    obtain ⟨T,ht⟩ := sparse_high
    obtain ⟨U,hu⟩ := poly_bound
    obtain ⟨C,P,_,hP⟩ := positive_prime tight Nat.prime_two
    obtain ⟨D,_,hd⟩ := gap_sieve
    obtain ⟨B,hB⟩ := eventually_atTop.1 (scale_eventually.and
      (level_top.eventually (eventually_ge_atTop (T+D+100*C+(10000*C)^2+1))))
    refine ⟨B+U+P+3,?_⟩
    intro N hN p hp hpv he
    obtain ⟨n,rfl⟩ : ∃ n, N = n+3 := ⟨N-3,by omega⟩
    obtain ⟨s,hw⟩ := hB (n+3) (by omega)
    have hpoly := hu (n+3) (by omega)
    have hb := (Nat.le_of_dvd (pos _) hpv).trans (hpoly _ le_rfl)
    have hs := ht (n+3) _ (p/2+1) s (by omega) hpoly (by omega) (by omega)
      (fresh_clean hp (by omega) he)
    have ⟨hl,hc⟩ := prefix_control (C:=C) s hp (by omega) (hP (n+3) (by omega)) hs
    have hn : conflict n ≠ 0 := by
      intro ho
      have hm : mask n ≤ (n+3)^30 := by
        unfold mask
        refine (Nat.mul_le_mul (Nat.mul_le_mul (hpoly _ (show n ≤ n+3 by omega))
          (hpoly _ (show n+1 ≤ n+3 by omega))) (hpoly _ (show n+2 ≤ n+3 by omega))).trans ?_
        rw [←pow_add,←pow_add]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      have hq := forced_high hp hl hpv he ho
      have h0 := hd (n+3) (mask n) (p/3) (p/8) (by omega) (mask_pos n) hm
      exact capacity_gap s (by omega) hc hs (den_poly s (mask_pos n) hm)
        (h0.trans (add_le_add (Nat.cast_le.mpr hq) (square_loss (C:=D) s (by omega))))
    have h1 : conflict n = 1 := by have := clash_le n;omega
    exact Nat.le_antisymm (entry_le hp he (by simp [h1])) (Nat.le_of_dvd (pos _) hpv)

  have prime_begins : ∃ B : ℕ, ∀ p ≥ B, p.Prime →
      ∃ i, val i = p ∧ ∀ j < i, ¬ p ∣ val j := by
    obtain ⟨B,hB⟩ := eventually_singleton
    refine ⟨(range B).sup val + 1,?_⟩
    intro p hp hq
    obtain ⟨i,hi⟩ := single_support hq.pos hq (fun _ _ hd => hd)
    have ex : ∃ j, p ∣ val j := ⟨i,by rw [hi]⟩
    have hd := Nat.find_spec ex
    have hl : B ≤ Nat.find ex := by
      by_contra! hlt
      exact Nat.not_succ_le_self _ (hp.trans ((Nat.le_of_dvd (pos _) hd).trans
        (le_sup (mem_range.mpr hlt))))
    have he : ∀ j < Nat.find ex, ¬ p ∣ val j := fun j hj => Nat.find_min ex hj
    exact ⟨Nat.find ex,hB _ hl p hq hd he,he⟩

  have finite_inversions :
      ∃ T : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → T ≤ j →
        (a i).Prime → (a j).Prime → a i < a j := by
    obtain ⟨B,hB⟩ := prime_begins
    obtain ⟨T,hT⟩ := eventually_large B
    have hf (i : ℕ) (h : B ≤ val i) (hp : (val i).Prime) :
        ∀ j < i, ¬ val i ∣ val j := by
      obtain ⟨j,hj,he⟩ := hB _ h hp
      rwa [val_inj hj] at he
    refine ⟨T+1,?_⟩
    intro i j hi hij ht hpi hpj
    obtain ⟨u,rfl⟩ : ∃ u, i=u+1 := ⟨i-1,by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v, j=v+1 := ⟨j-1,by omega⟩
    change (val u).Prime at hpi
    change (val v).Prime at hpj
    change val u < val v
    have huv : u < v := by omega
    have hv := hT v (by omega)
    by_contra! h
    have he := hf u (hv.le.trans h) hpi
    have hg := hf v hv.le hpj
    have hc : 3 ≤ u → conflict (u-3) = 1 := by
      intro h3
      obtain ⟨n,rfl⟩ : ∃ n, u=n+3 := ⟨u-3,by omega⟩
      rw [Nat.add_sub_cancel]
      by_contra ht'
      obtain ⟨r,hr,_,hrv,_⟩ := mixed hpi (dvd_refl _) he (by have := clash_le n;omega)
      exact (show val (n+3) < val (n+3)*r by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hpi.pos).ne hrv
    have hl := entry_le hpj (i:=u) (fun j hj => hg _ (hj.trans huv)) hc
    exact huv.ne (val_inj (Nat.le_antisymm hl h))

  have late_test : ∃ B : ℕ, ∀ n ≥ B, ∀ p : ℕ, p.Prime →
      a (n+4) = p*(a (n+1)*a (n+2)*a (n+3)).minFac → ∃ i < n+3, p ∣ a (i+1) := by
    obtain ⟨B,hB⟩ := eventually_singleton
    refine ⟨B,?_⟩
    intro n hn p hp hx
    change val (n+3) = p*(mask n).minFac at hx
    by_contra! he
    have hd : p ∣ val (n+3) := by rw [hx];exact dvd_mul_right ..
    have hh := hB (n+3) (by omega) p hp hd he
    have hu := (val_gt_one (show 1 ≤ n+2 by omega)).trans_le (Nat.le_of_dvd (mask_pos n)
      (index_dvd (by omega) le_rfl))
    have h1 := (Nat.minFac_prime hu.ne').one_lt
    exact (show p < p*(mask n).minFac by simpa using Nat.mul_lt_mul_of_pos_left h1 hp.pos).ne (hh.symm.trans hx)

  exact ⟨@eventually_singleton, @prime_begins, @finite_inversions, @late_test⟩

/- Standalone consequences. All except the final two implications and main
are unconditional results about the sequence. -/

/-- Every sufficiently late first occurrence of a prime divisor is the prime itself. -/
theorem eventually_singleton : ∃ B : ℕ, ∀ N ≥ B, ∀ p : ℕ, p.Prime →
    p ∣ a (N+1) → (∀ i < N, ¬p ∣ a (i+1)) → a (N+1) = p :=
  firstAppearing.1

/-- Every sufficiently large prime occurs as itself before it divides any other term. -/
theorem prime_begins : ∃ B : ℕ, ∀ p ≥ B, p.Prime →
    ∃ i, a (i+1) = p ∧ ∀ j < i, ¬ p ∣ a (j+1) :=
  firstAppearing.2.1

/-- Only finitely many ordered pairs of indices can violate prime order. -/
theorem finite_inversions : ∃ T : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → T ≤ j →
    (a i).Prime → (a j).Prime → a i < a j :=
  firstAppearing.2.2.1

/-- The test in H2 holds outside a finite initial segment. -/
theorem late_test : ∃ B : ℕ, ∀ n ≥ B, ∀ p : ℕ, p.Prime →
    a (n+4) = p*(a (n+1)*a (n+2)*a (n+3)).minFac → ∃ i < n+3, p ∣ a (i+1) :=
  firstAppearing.2.2.2

/-- Every integer with more than half its residue classes coprime occurs. -/
theorem occurs_high_totient {m : ℕ} (h : m < 2*m.totient) : ∃ i, a (i+1) = m :=
  supportCoverage.1 h

/-- Every positive integer having at most one distinct prime divisor occurs. -/
theorem occurs_single {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hs : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ p) : ∃ i, a (i+1) = m :=
  supportCoverage.2.2.2.2 hm hp hs

/-- Among pairs of primes only the pair 2, 3 is left by this criterion. -/
theorem occurs_two {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ q) (hs : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ p*q) : ∃ i, a (i+1) = m :=
  supportCoverage.2.2.1 hm hp hq h5 hs

/-- Every prime divides a positive lower proportion of the terms. -/
theorem positive_prime_density {p : ℕ} (hp : p.Prime) :
    ∃ C B : ℕ, 1 ≤ C ∧ ∀ N ≥ B,
      N ≤ C*(((range N).image (fun i => a (i+1))).filter fun x => p ∣ x).card :=
  primeCounts.1 tailBound.2.2.2.2.2.2 hp

/-- H1 on its own gives the permutation assertion. -/
theorem permutation_of_frequency (h : H1) : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  primeCounts.2.2.1 h

/-- H2 on its own gives the prime order assertion. -/
theorem ordered_of_test (h : H2) :
    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j :=
  primeCounts.2.2.2 h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354732.main :=
  fun h1 h2 => ⟨permutation_of_frequency h1,ordered_of_test h2⟩

end OMA.R_oeis_a354732_R2
