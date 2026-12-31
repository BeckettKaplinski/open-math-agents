import OMAReductions.R_oeis_a397826_R1_H1_R1_H1_R1

-- Reduction oeis-a397826.R1.H1.R1.H1.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A397826
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a397826.R1.H1.R1.H1.R1.lean

namespace OMA.R_oeis_a397826_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a397826 OMA.R_oeis_a397826_R1_H1_R1_H1_R1 Finset
open scoped BigOperators
open scoped Classical

lemma remap {s t : Finset ℕ} {f g : ℕ → ℝ} (e : ℕ → ℕ)
    (hi : Set.InjOn e s) (hm : Set.MapsTo e s t)
    (hn : ∀ j ∈ t, 0 ≤ g j) (h : ∀ i ∈ s, f i ≤ g (e i)) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  have sub : s.image e ⊆ t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hm hi
  calc
    _ ≤ ∑ i ∈ s, g (e i) := sum_le_sum h
    _ = ∑ j ∈ s.image e, g j := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hn j hj)

lemma divInj {s : Finset ℕ} {p : ℕ} (hd : ∀ a ∈ s, p ∣ a) :
    Set.InjOn (fun a => a/p) s := by
  intro a ha b hb eq
  exact (Nat.div_mul_cancel (hd a ha)).symm.trans
    ((congrArg (fun k => k*p) eq).trans (Nat.div_mul_cancel (hd b hb)))

lemma wone (p : ℕ) : (1:ℝ) ≤ 1 + 4 / Real.sqrt p := by
  exact le_add_of_nonneg_right (by positivity)

lemma wstep {p : ℕ} (hp : p.Prime) :
    (1:ℝ) ≤ (1+4/Real.sqrt p)*(1-1/Real.sqrt p) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have a : 4/3 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hs : 0 < Real.sqrt p := by positivity
  field_simp
  nlinarith

/- Removing a prime from the forbidden set increases the weighted
count by a factor of at most 1+4/√p. -/
lemma sieve (X : ℕ) (A : Finset ℕ) (ha : ∀ p ∈ A, Nat.Prime p) :
    (∑ t ∈ Icc 1 X, (1:ℝ)/Real.sqrt t) ≤
      (∏ p ∈ A, (1+4/Real.sqrt p)) *
      ∑ t ∈ (Icc 1 X).filter (fun t => ∀ p ∈ A, ¬ p ∣ t), (1:ℝ)/Real.sqrt t := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have prime := ha p (mem_insert_self p A)
    let S := (Icc 1 X).filter (fun t => ∀ q ∈ A, ¬ q ∣ t)
    let f := fun t : ℕ => (1:ℝ)/Real.sqrt t
    let U := S.filter (fun n => p ∣ n)
    let V := S.filter (fun n => ¬p ∣ n)
    have hd (a : ℕ) (h : a ∈ U) : p ∣ a := (mem_filter.mp h).2
    have hm : Set.MapsTo (fun a => a/p) U S := by
      intro a h
      obtain ⟨hS,d⟩ := mem_filter.mp h
      obtain ⟨hX,free⟩ := mem_filter.mp hS
      obtain ⟨lo,hi⟩ := mem_Icc.mp hX
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo d) prime.pos,
        (Nat.div_le_self _ _).trans hi⟩,fun q hq h' => free q hq (h'.trans (Nat.div_dvd_of_dvd d))⟩
    have small : ∑ i ∈ U, f i ≤ (1 / Real.sqrt p) * ∑ j ∈ S, f j := by
      rw [mul_sum]
      refine remap _ (divInj hd) hm (fun j _ => by unfold f; positivity) ?_
      intro i hi
      have eq : Real.sqrt (i:ℝ) = Real.sqrt p * Real.sqrt ((i/p:ℕ):ℝ) := by
        rw [← Real.sqrt_mul (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' (hd i hi)]
      unfold f
      rw [eq, ← mul_div_mul_comm, one_mul]
    have split : ∑ i ∈ U, f i + ∑ i ∈ V, f i = ∑ i ∈ S, f i :=
      sum_filter_add_sum_filter_not S (fun a => p ∣ a) f
    have hs : ∑ i ∈ S, f i ≤ (1+4/Real.sqrt p)*∑ i ∈ V, f i := by
      have hpos : 0 ≤ ∑ i ∈ S, f i := sum_nonneg (fun _ _ => by unfold f; positivity)
      have z : (1-1/Real.sqrt p)*(∑ i ∈ S, f i) ≤ ∑ i ∈ V, f i := by linarith
      calc
        _ ≤ ((1+4/Real.sqrt p)*(1-1/Real.sqrt p))*∑ i ∈ S, f i :=
          le_mul_of_one_le_left hpos (wstep prime)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left z (by positivity)
    have eqV : (Icc 1 X).filter (fun t => ∀ q ∈ insert p A, ¬ q ∣ t) = V := by
      ext t
      simp [V,S,and_left_comm,and_assoc,and_comm]
    refine (ih (fun q hq => ha q (mem_insert_of_mem hq))).trans ?_
    rw [eqV, prod_insert hp, mul_comm (1+4/Real.sqrt p), mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (prod_nonneg (fun _ _ => by positivity))

lemma averageProd (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (w : ℕ → ℝ) (hw : ∀ p, 1 ≤ w p) (X : ℕ) :
    (∑ m ∈ Icc 1 X, ∏ p ∈ A, if p ∣ m then w p else 1) ≤
      X * ∏ p ∈ A, (1+(w p-1)/p) := by
  induction A using Finset.induction_on generalizing X with
  | empty => simp [Nat.card_Icc]
  | @insert p A hp ih =>
    have prime := hA p (mem_insert_self p A)
    have hq (q : ℕ) (h : q ∈ A) : q.Prime := hA q (mem_insert_of_mem h)
    let f := fun m : ℕ => ∏ q ∈ A, if q ∣ m then w q else 1
    let Z := ∏ q ∈ A, (1+(w q-1)/q)
    have hZ : 0 ≤ Z := by
      exact prod_nonneg fun q _ => add_nonneg zero_le_one
        (div_nonneg (sub_nonneg.mpr (hw q)) (Nat.cast_nonneg q))
    let U := (Icc 1 X).filter fun m => p ∣ m
    have hd (a : ℕ) (h : a ∈ U) : p ∣ a := (mem_filter.mp h).2
    have hm : Set.MapsTo (fun a => a/p) U (Icc 1 (X/p)) := by
      intro a h
      obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp h).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo (hd _ h)) prime.pos,
        Nat.div_le_div_right hi⟩
    have mulPart : ∑ m ∈ U, f m ≤ (X:ℝ) / p * Z := by
      refine le_trans (b := ∑ m ∈ Icc 1 (X/p), f m) ?_
        ((ih hq (X/p)).trans (mul_le_mul_of_nonneg_right Nat.cast_div_le hZ))
      refine remap _ (divInj hd) hm (fun j _ => prod_nonneg fun q _ => ?_) ?_
      · split
        · exact zero_le_one.trans (hw q)
        · exact zero_le_one
      intro i hi
      apply le_of_eq
      refine prod_congr rfl ?_
      intro q h
      have nd : ¬ q ∣ p := fun d => hp (((Nat.prime_dvd_prime_iff_eq (hq q h) prime).mp d) ▸ h)
      have eq : q ∣ i ↔ q ∣ i/p := by
        have e := (hq q h).dvd_mul (m := p) (n := i/p)
        rwa [Nat.mul_div_cancel' (hd _ hi), or_iff_right nd] at e
      simp only [eq]
    have eq : (∑ m ∈ Icc 1 X, ∏ q ∈ insert p A, if q ∣ m then w q else 1) =
        (∑ m ∈ Icc 1 X, f m) + (w p - 1)*(∑ m ∈ U, f m) := by
      unfold U
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i _
      rw [prod_insert hp]
      change (if p ∣ i then w p else 1) * f i = _
      split <;> ring
    rw [eq, prod_insert hp]
    refine (add_le_add (ih hq X) (mul_le_mul_of_nonneg_left mulPart (sub_nonneg.mpr (hw p)))).trans ?_
    change (X:ℝ)*Z + _ ≤ (X:ℝ)*((1+(w p-1)/p)*Z)
    exact le_of_eq (by ring)

lemma weightsMoment (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (∑ m ∈ Icc 1 X, (∏ p ∈ m.primeFactors, (1+4/Real.sqrt p))^h) ≤ X*C := by
  let w := fun p : ℕ => (1+4/Real.sqrt p)^h
  let e := fun m : ℕ => 1 / ((m:ℝ) ^ (1+1/2 : ℝ))
  have he : Summable e := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  let D := (5:ℝ)^h
  refine ⟨Real.exp (D * ∑' m, e m),Real.exp_pos _,?_⟩
  intro X
  let A := (Icc 1 X).filter Nat.Prime
  have hA (p : ℕ) (hp : p ∈ A) := (mem_filter.mp hp).2
  have eq (m : ℕ) (hm : m ∈ Icc 1 X) :
      (∏ p ∈ m.primeFactors, (1+4/Real.sqrt p))^h = ∏ p ∈ A, if p ∣ m then w p else 1 := by
    have eq' : m.primeFactors = A.filter (fun p => p ∣ m) := by
      obtain ⟨lo,hi⟩ := mem_Icc.mp hm
      ext p
      simp only [A,mem_filter,mem_Icc,Nat.mem_primeFactors]
      exact ⟨fun ⟨hp,d,_⟩ => ⟨⟨⟨hp.pos,(Nat.le_of_dvd lo d).trans hi⟩,hp⟩,d⟩,
        fun ⟨⟨_,hp⟩,d⟩ => ⟨hp,d,by omega⟩⟩
    rw [eq',← prod_pow, prod_filter]
  rw [sum_congr rfl eq]
  refine (averageProd A hA w (fun p => one_le_pow₀ (wone p)) X).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have cmp (p : ℕ) (hp : p ∈ A) : (w p - 1)/p ≤ D * e p := by
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hA p hp).pos
    have h2 : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt h1
    have h3 : 0 < (p:ℝ) := by linarith
    have aux (a : ℕ) : ((1+4/Real.sqrt p)^a-1)*Real.sqrt p ≤ (5:ℝ)^a-1 := by
      induction a with
      | zero => simp
      | succ a ih =>
        have up : 1+4/Real.sqrt p ≤ 5 := by
          have := div_le_self (by norm_num : (0:ℝ) ≤ 4) h2
          linarith
        have b := pow_le_pow_left₀ (by positivity) up a
        rw [pow_succ,pow_succ]
        have hh : 4/Real.sqrt p * Real.sqrt p = 4 := div_mul_cancel₀ _ (by positivity)
        nlinarith [congrArg (fun z : ℝ => (1+4/Real.sqrt p)^a*z) hh]
    unfold e
    rw [Real.rpow_add h3,Real.rpow_one,← Real.sqrt_eq_rpow]
    have e' : (w p-1)*Real.sqrt p ≤ D := (aux h).trans (sub_le_self _ zero_le_one)
    field_simp
    exact e'
  calc
    _ ≤ ∏ p ∈ A, Real.exp (D * e p) := by
      refine prod_le_prod ?_ ?_
      · intro p hp
        have v : 1 ≤ w p := one_le_pow₀ (wone p)
        exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr v) (Nat.cast_nonneg _))
      · intro p hp
        rw [add_comm]
        exact (add_le_add_left (cmp p hp) _).trans (Real.add_one_le_exp _)
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (he.sum_le_tsum A (fun i _ => by unfold e; positivity))
        (by unfold D; positivity)

lemma harmonic (n : ℕ) :
    (∑ t ∈ Icc 1 n, (1:ℝ)/Real.sqrt t) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    rw [eq,sum_insert (by simp)]
    have hs : Real.sqrt n ≤ Real.sqrt ((n+1:ℕ):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have e : Real.sqrt ((n+1:ℕ):ℝ)^2 = (n:ℝ)+1 := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    have hh : (1:ℝ)/Real.sqrt ((n+1:ℕ):ℝ) ≤
        2*Real.sqrt ((n+1:ℕ):ℝ)-2*Real.sqrt n := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
        sq_nonneg (Real.sqrt ((n+1:ℕ):ℝ) - Real.sqrt n)]
    linarith

lemma sieveBound (A : Finset ℕ) (ha : ∀ p ∈ A, Nat.Prime p)
    (n X : ℕ) (hn : 0 < n) (hx : 0 < X)
    (count : ((Icc 1 X).filter fun t => ∀ p ∈ A, ¬ p ∣ t).card ≤ 2*n) :
    (X:ℝ) ≤ 16*n*(∏ p ∈ A, (1+4/Real.sqrt p))^2 := by
  let S := (Icc 1 X).filter fun t => ∀ p ∈ A, ¬p ∣ t
  let f := fun t : ℕ => (1:ℝ)/Real.sqrt t
  let W := ∏ p ∈ A, (1+4/Real.sqrt p)
  have wn : 0 ≤ W := prod_nonneg fun p _ => by positivity
  have h₁ : (∑ t ∈ S.filter (fun t => t ≤ n), f t) ≤ 2 * Real.sqrt n := by
    refine le_trans ?_ (harmonic n)
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨hs,h⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hs).1).1,h⟩
    · intro i _ _
      positivity
  have h₂ : (∑ t ∈ S.filter (fun t => ¬t ≤ n), f t) ≤ 2 * Real.sqrt n := by
    calc
      _ ≤ ∑ _t ∈ S.filter (fun t => ¬t ≤ n), 1/Real.sqrt n := by
        refine sum_le_sum fun i h => one_div_le_one_div_of_le (by positivity)
          (Real.sqrt_le_sqrt ?_)
        exact_mod_cast (lt_of_not_ge (mem_filter.mp h).2).le
      _ ≤ (2*n:ℕ) * (1/Real.sqrt n) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans count)
          (by positivity)
      _ = _ := by
        push_cast
        field_simp
        rw [Real.sq_sqrt (by positivity)]
  have small : ∑ t ∈ S, f t ≤ 4*Real.sqrt n := by
    rw [← sum_filter_add_sum_filter_not S (fun t => t ≤ n)]
    linarith
  have low : Real.sqrt X ≤ ∑ t ∈ Icc 1 X, f t := by
    calc
      _ = ∑ _t ∈ Icc 1 X, 1/Real.sqrt X := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
        field_simp
        rw [Real.sq_sqrt (by positivity)]
      _ ≤ _ := by
        refine sum_le_sum fun t ht => one_div_le_one_div_of_le
          (Real.sqrt_pos.mpr (by exact_mod_cast (mem_Icc.mp ht).1 : (0:ℝ) < t))
          (Real.sqrt_le_sqrt ?_)
        exact_mod_cast (mem_Icc.mp ht).2
  have bound : Real.sqrt X ≤ W*(4*Real.sqrt n) :=
    low.trans ((sieve X A ha).trans (mul_le_mul_of_nonneg_left small wn))
  have sq := (Real.sqrt_le_iff.mp bound).2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at sq
  change _ ≤ 16*(n:ℝ)*W^2
  linarith

lemma neighbours (i : ℕ) :
    ((range i).filter fun j => Adj (pos j) (pos i)).card ≤ 6 := by
  let D : Finset (ℤ × ℤ) := {(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}
  have h : Set.MapsTo (fun j => pos i - pos j)
      ((range i).filter fun j => Adj (pos j) (pos i) : Finset ℕ) D := by
    intro j hj
    change ((pos i).1-(pos j).1,(pos i).2-(pos j).2) ∈ D
    simpa [Adj,D] using (mem_filter.mp hj).2
  have inj : Function.Injective (fun j => pos i - pos j) :=
    fun j k e => spiral_inj (sub_right_inj.mp e)
  exact (card_le_card_of_injOn _ h inj.injOn).trans (by decide)

lemma blockedCount (S U : Finset ℕ)
    (cover : ∀ i ∈ S, ∃ j ∈ U, Adj (pos j) (pos i)) : S.card ≤ 6 * U.card := by
  let D : Finset (ℤ × ℤ) := {(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)}
  let B := (U ×ˢ D).image (fun z => pos z.1 + z.2)
  have h : Set.MapsTo pos S B := by
    intro i hi
    obtain ⟨j,hj,adj⟩ := cover i hi
    have step : pos i - pos j ∈ D := by
      change ((pos i).1-(pos j).1,(pos i).2-(pos j).2) ∈ D
      simpa [D,Adj] using adj
    exact mem_image.mpr ⟨(j,pos i-pos j),mem_product.mpr ⟨hj,step⟩,
      show pos j + (pos i-pos j) = pos i by abel⟩
  have le := (card_le_card_of_injOn pos h spiral_inj.injOn).trans
    (show B.card ≤ (U ×ˢ D).card from card_image_le)
  rwa [card_product, show D.card = 6 by decide,mul_comm] at le

lemma prior (i m : ℕ) (lo : 2 ≤ m) (hi : m ≤ b i)
    (free : ∀ j < i, Adj (pos j) (pos i) → m.Coprime (b j)) :
    ∃ j ≤ i, b j = m := by
  by_cases two : m = 2
  · exact ⟨0,Nat.zero_le _,two.symm⟩
  by_cases eq : b i = m
  · exact ⟨i,le_rfl,eq⟩
  have ni : i ≠ 0 := by
    intro e
    subst i
    change m ≤ 2 at hi
    omega
  by_contra! miss
  have le : b i ≤ m := by
    rw [greedy ni]
    exact Nat.sInf_le ⟨by omega,fun j h => miss j h.le,free⟩
  omega

lemma unionProd (J : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 1 ≤ w p) :
    (∏ p ∈ J.biUnion F, w p) ≤ ∏ i ∈ J, ∏ p ∈ F i, w p := by
  have hn (p) : 0 ≤ w p := zero_le_one.trans (hw p)
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.biUnion_insert,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (prod_nonneg fun p _ => hn p))
    rw [← prod_union_inter]
    exact le_mul_of_one_le_right (prod_nonneg fun p _ => hn p) (one_le_prod (fun p _ => hw p))

lemma witnessHeavy (n i t : ℕ) (hi : i < n) (ht : 1 ≤ t) (big : 16*n*t < b i) :
    ∃ j < i, Adj (pos j) (pos i) ∧
      (t:ℝ) < (∏ p ∈ (b j).primeFactors, (1+4/Real.sqrt p))^12 := by
  let J := (range i).filter fun j => Adj (pos j) (pos i)
  let A := J.biUnion fun j => (b j).primeFactors
  let w := fun p : ℕ => (1+4/Real.sqrt p)
  let W := fun j : ℕ => ∏ p ∈ (b j).primeFactors, w p
  have ha (p : ℕ) (hp : p ∈ A) : p.Prime := by
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp h).1
  have cnt : ((Icc 1 (b i)).filter fun m => ∀ p ∈ A, ¬ p ∣ m).card ≤ 2*n := by
    have sub : ((Icc 1 (b i)).filter fun m => ∀ p ∈ A, ¬ p ∣ m) ⊆
        insert 1 ((range n).image b) := by
      intro m hm
      obtain ⟨h,clear⟩ := mem_filter.mp hm
      obtain ⟨lo,up⟩ := mem_Icc.mp h
      by_cases one : m = 1
      · exact mem_insert.mpr (.inl one)
      have cop (j) (hji : j < i) (adj : Adj (pos j) (pos i)) : m.Coprime (b j) := by
        by_contra bad
        obtain ⟨p,hp,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        exact clear p (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hji,adj⟩,
          Nat.mem_primeFactors.mpr ⟨hp,e,by have := (legal j).1; omega⟩⟩) d
      obtain ⟨j,hj,rfl⟩ := prior i m (by omega) up cop
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))
    have c := (card_le_card sub).trans (card_insert_le _ _)
    have z : ((range n).image b).card ≤ n := card_image_le.trans (card_range _).le
    omega
  have hpos : 0 < b i := by omega
  have bound := sieveBound A ha n (b i) (by omega) hpos cnt
  have hu : (∏ p ∈ A, w p) ≤ ∏ j ∈ J, W j :=
    unionProd J (fun j => (b j).primeFactors) w wone
  have hw (p) : 0 ≤ w p := zero_le_one.trans (wone p)
  have hW (j) : 0 ≤ W j := prod_nonneg (fun _ _ => hw _)
  by_contra! small
  have prod : (∏ j ∈ J, W j)^2 ≤ (t:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (6:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul,← prod_pow]
    calc
      _ ≤ ∏ _j ∈ J, (t:ℝ) := by
        refine prod_le_prod (fun j _ => pow_nonneg (hW j) _) ?_
        intro j hj
        obtain ⟨hr,h⟩ := mem_filter.mp hj
        exact small j (mem_range.mp hr) h
      _ ≤ (t:ℝ)^6 := by
        rw [prod_const]
        exact pow_le_pow_right₀ (by exact_mod_cast ht) (neighbours i)
  have hh := (pow_le_pow_left₀ (prod_nonneg fun p _ => hw p) hu 2).trans prod
  have eq : (b i : ℝ) ≤ 16*n*t := bound.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  exact (not_lt_of_ge (by exact_mod_cast eq : b i ≤ 16*n*t)) big

/- Count large weights among distinct labels truncated at X. -/
lemma fewHeavy (n X t a : ℕ) (C : ℝ)
    (av : ∀ Y : ℕ, (∑ m ∈ Icc 1 Y,
      (∏ p ∈ m.primeFactors, (1+4/Real.sqrt p))^(12*(a+2))) ≤ Y*C)
    (U : Finset ℕ) (hu : ∀ i ∈ U, i < n ∧ b i ≤ X ∧
      (t:ℝ) < (∏ p ∈ (b i).primeFactors, (1+4/Real.sqrt p))^12) :
    (U.card:ℝ)*t^(a+2) ≤ X*C := by
  have hm : Set.MapsTo b U (Icc 1 X) := by
    intro i hi
    exact mem_Icc.mpr ⟨by have := (legal i).1;omega,(hu _ hi).2.1⟩
  calc
    _ = ∑ _i ∈ U, (t:ℝ)^(a+2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine le_trans ?_ (av X)
      refine remap b distinct.injOn hm (fun j _ => by positivity) ?_
      intro i hi
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (hu i hi).2.2.le _

lemma tailStep (n t a : ℕ) (ht : 12 ≤ t) (C : ℝ)
    (av : ∀ Y : ℕ, (∑ m ∈ Icc 1 Y,
      (∏ p ∈ m.primeFactors, (1+4/Real.sqrt p))^(12*(a+2))) ≤ Y*C) :
    let F := fun x : ℕ => (((range n).filter fun i => 16*n*x < b i).card : ℝ)
    F t * (t:ℝ)^a ≤ 6 * F (t^2) * (t:ℝ)^a + 96*n*C := by
  let X := 16*n*t^2
  let S := fun x : ℕ => (range n).filter fun i => 16*n*x < b i
  let U := (range n).filter fun j => b j ≤ X ∧
    (t:ℝ) < (∏ p ∈ (b j).primeFactors, (1+4/Real.sqrt p))^12
  have hu := fewHeavy n X t a C av U (by
    intro i hi
    exact ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have bound : (U.card:ℝ) * (t:ℝ)^a ≤ 16*n*C := by
    simp only [X, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,pow_add] at hu
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (t:ℝ)^2)
    linarith
  have cover : ∀ i ∈ S t, ∃ j ∈ S (t^2) ∪ U, Adj (pos j) (pos i) := by
    intro i hi
    obtain ⟨h,large⟩ := mem_filter.mp hi
    obtain ⟨j,hj,adj,heavy⟩ := witnessHeavy n i t (mem_range.mp h) (by omega) large
    have mem := mem_range.mpr (hj.trans (mem_range.mp h))
    refine ⟨j,mem_union.mpr ?_,adj⟩
    rcases lt_or_ge X (b j) with gt|le
    · exact .inl (mem_filter.mpr ⟨mem,gt⟩)
    · exact .inr (mem_filter.mpr ⟨mem,le,heavy⟩)
  have size : ((S t).card:ℝ) ≤ 6*(((S (t^2)).card:ℝ) + U.card) := by
    exact_mod_cast (blockedCount _ _ cover).trans (Nat.mul_le_mul_left 6 (card_union_le _ _))
  change ((S t).card:ℝ) * (t:ℝ)^a ≤ 6 * ((S (t^2)).card:ℝ) * (t:ℝ)^a + 96*n*C
  linarith [mul_le_mul_of_nonneg_right size (pow_nonneg (Nat.cast_nonneg (α := ℝ) t) a)]

/- The recursive bound closes backwards, starting beyond the largest
label of the prefix. The constant may depend on the desired power,
but does not depend on the prefix. -/
theorem tails (a : ℕ) (ha : 1 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ n t : ℕ, 12 ≤ t →
      (((range n).filter fun i => 16*n*t < b i).card : ℝ) * (t:ℝ)^a ≤ K*n := by
  obtain ⟨C,hC,av⟩ := weightsMoment (12*(a+2))
  refine ⟨192*C,by positivity,?_⟩
  intro n
  let M := (range n).sup b
  let F := fun x : ℕ => (((range n).filter fun i => 16*n*x < b i).card : ℝ)
  suffices go : ∀ k t : ℕ, 12 ≤ t → M ≤ t+k → F t * (t:ℝ)^a ≤ 192*C*n from
    fun t ht => go M t ht (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht hm
    have empty : ((range n).filter fun i => 16*n*t < b i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨h,l⟩ := mem_filter.mp hi
      have le : b i ≤ M := le_sup h
      have one : 1 ≤ 16*n := by have := mem_range.mp h; omega
      have := Nat.le_mul_of_pos_left t one
      omega
    unfold F
    rw [empty,card_empty,Nat.cast_zero,zero_mul]
    positivity
  | succ k ih =>
    intro t ht hm
    have big : t+1 ≤ t^2 := by nlinarith
    have aux := ih (t^2) (by omega) (by omega)
    rw [Nat.cast_pow,← pow_mul,mul_comm 2, pow_mul] at aux
    have ge : (12:ℝ) ≤ (t:ℝ)^a := by
      have t12 : (12:ℝ) ≤ t := by exact_mod_cast ht
      simpa using (show (12:ℝ)^1 ≤ (t:ℝ)^a from
        (pow_le_pow_left₀ (by norm_num) t12 1).trans
          (pow_le_pow_right₀ (by linarith) ha))
    have fn : 0 ≤ F (t^2) := Nat.cast_nonneg _
    have help := mul_le_mul_of_nonneg_left ge
      (mul_nonneg fn (pow_nonneg (Nat.cast_nonneg (α := ℝ) t) a))
    have step : F t*(t:ℝ)^a ≤ 6*F (t^2)*(t:ℝ)^a + 96*n*C := tailStep n t a ht C av
    linarith

lemma cutoff :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ n : ℕ, 168*((range n).filter fun i => A*n < b i).card ≤ n := by
  obtain ⟨K,hK,tail⟩ := tails 1 (by decide)
  obtain ⟨t,ht⟩ := exists_nat_gt (168*K+12)
  have t12 : 12 ≤ t := by exact_mod_cast (show (12:ℝ) ≤ t by linarith)
  refine ⟨16*t,by omega,?_⟩
  intro n
  have h := tail n t t12
  rw [pow_one, mul_right_comm 16 n t] at h
  let z := ((range n).filter fun i => 16*t*n < b i).card
  have h' : (z:ℝ)*t ≤ K*n := h
  have u := mul_le_mul_of_nonneg_left (show 168*K ≤ (t:ℝ) by linarith)
    (Nat.cast_nonneg (α := ℝ) z)
  have v : (168:ℝ)*z ≤ n := by
    apply le_of_mul_le_mul_left _ hK
    linarith
  exact_mod_cast v

lemma lightBlockers (A n : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (thin : 168*(A:ℝ)*(∑ q ∈ P, (1:ℝ)/q) ≤ 1) :
    ∃ U : Finset ℕ, 168*U.card ≤ n ∧
      ∀ j < n, b j ≤ A*n → ∀ q ∈ P, q ∣ b j → j ∈ U := by
  let D := fun q : ℕ => (range n).filter fun j => b j ≤ A*n ∧ q ∣ b j
  have div (q : ℕ) (hq : q ∈ P) : ((D q).card:ℝ) ≤ (A:ℝ)*n*(1/q) := by
    have hm : Set.MapsTo (fun j => b j/q) (D q) (Icc 1 (A*n/q)) := by
      intro j hj
      obtain ⟨up,d⟩ := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := (legal j).1; omega) d)
        (hp _ hq).pos,Nat.div_le_div_right up⟩
    have inj : Set.InjOn (fun j => b j/q) (D q) := by
      intro j hj k hk eq
      apply distinct
      have dj := (mem_filter.mp hj).2.2
      have dk := (mem_filter.mp hk).2.2
      exact (Nat.div_mul_cancel dj).symm.trans
        ((congrArg (fun t => t*q) eq).trans (Nat.div_mul_cancel dk))
    have le := card_le_card_of_injOn _ hm inj
    rw [Nat.card_Icc,Nat.add_sub_cancel] at le
    calc
      _ ≤ ((A*n/q : ℕ):ℝ) := by exact_mod_cast le
      _ ≤ ((A*n : ℕ):ℝ)/q := Nat.cast_div_le
      _ = _ := by rw [Nat.cast_mul]; ring
  refine ⟨P.biUnion D,?_,?_⟩
  · have h : ((P.biUnion D).card:ℝ) ≤ (A:ℝ)*n*∑ q ∈ P, (1:ℝ)/q := by
      rw [mul_sum]
      have c : ((P.biUnion D).card:ℝ) ≤ ∑ q ∈ P, ((D q).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := P) (t := D))
      exact c.trans (sum_le_sum div)
    have l : (168:ℝ)*(P.biUnion D).card ≤ n := by
      linarith [mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast l
  · exact fun j hj up q hq d => mem_biUnion.mpr
      ⟨q,hq,mem_filter.mpr ⟨mem_range.mpr hj,up,d⟩⟩

/-- At least one cell in fourteen avoids every prime in the given set
on all its earlier neighbors. The prime p has no size restriction. -/
lemma density {A : ℕ}
    (tail : ∀ n : ℕ, 168*((range n).filter fun i => A*n < b i).card ≤ n)
    {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (thin : 168*(A:ℝ)*(∑ q ∈ P, (1:ℝ)/q) ≤ 1) (n : ℕ) :
    ∃ S : Finset ℕ, n ≤ 14*S.card ∧ ∀ i ∈ S, i < n ∧
      ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ insert p P, ¬q ∣ b j := by
  obtain ⟨S,hs,good⟩ := single_density p n hp
  obtain ⟨U,hu,light⟩ := lightBlockers A n P hP thin
  let V := (range n).filter fun i => A*n < b i
  have hv : 168*V.card ≤ n := tail n
  let bad := fun i => ∃ j ∈ U ∪ V, Adj (pos j) (pos i)
  have count := blockedCount (S.filter bad) (U ∪ V) (fun _ h => (mem_filter.mp h).2)
  have split := card_filter_add_card_filter_not (s := S) bad
  refine ⟨S.filter (fun i => ¬bad i),by have := card_union_le U V; omega,?_⟩
  intro i hi
  obtain ⟨mem,free⟩ := mem_filter.mp hi
  obtain ⟨lt,ok⟩ := good _ mem
  refine ⟨lt,?_⟩
  intro j hj adj q hq d
  rcases mem_insert.mp hq with rfl | hq
  · exact ok j hj adj d
  apply free
  refine ⟨j,mem_union.mpr ?_,adj⟩
  rcases lt_or_ge (A*n) (b j) with h|h
  · exact .inr (mem_filter.mpr ⟨mem_range.mpr (hj.trans lt),h⟩)
  · exact .inl (light j (hj.trans lt) h q hq d)

theorem occurrence {A : ℕ}
    (tail : ∀ n : ℕ, 168*((range n).filter fun i => A*n < b i).card ≤ n)
    {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (thin : 168*(A:ℝ)*(∑ q ∈ P, (1:ℝ)/q) ≤ 1)
    (m : ℕ) (hm : 2 ≤ m) (support : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ insert p P) :
    ∃ j < 14*m, b j = m := by
  obtain ⟨S,c,h⟩ := density tail hp P hP thin (14*m)
  by_contra! miss
  have small : Set.MapsTo b S (Icc 1 (m-1)) := by
    intro i hi
    have low := (legal i).1
    obtain ⟨bound,clear⟩ := h i hi
    apply mem_Icc.mpr
    refine ⟨by omega,?_⟩
    by_contra! big
    have free (j) (hj : j < i) (adj : Adj (pos j) (pos i)) : m.Coprime (b j) := by
      by_contra fail
      obtain ⟨q,hq,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
      exact clear j hj adj q (support q hq d) e
    obtain ⟨j,hj,eq⟩ := prior i m hm (by omega) free
    exact miss j (by omega) eq
  have := card_le_card_of_injOn b small distinct.injOn
  rw [Nat.card_Icc] at this
  omega

lemma pairThin {A q : ℕ} (hq : q.Prime) (large : 168*A ≤ q) :
    168*(A:ℝ)*(∑ r ∈ ({q} : Finset ℕ), (1:ℝ)/r) ≤ 1 := by
  rw [sum_singleton, ← mul_div_assoc, mul_one, div_le_iff₀
    (by exact_mod_cast hq.pos : (0:ℝ) < q), one_mul]
  exact_mod_cast large

/-- A single threshold for all exponent pairs. -/
theorem mixedPowers :
    ∃ B : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → B ≤ q → ∀ a c : ℕ, 0 < a → 0 < c →
      ∃ j < 14*(p^a*q^c), b j = p^a*q^c := by
  obtain ⟨A,_,tail⟩ := cutoff
  refine ⟨168*A,?_⟩
  intro p q hp hq hlarge a c ha hc
  have hm : 2 ≤ p^a*q^c := hp.two_le.trans ((Nat.le_self_pow ha.ne' p).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)))
  apply occurrence tail hp {q} (by simpa) (pairThin hq hlarge) _ hm
  intro r hr d
  rcases hr.dvd_mul.mp d with d | d
  · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow d)))
  · exact mem_insert.mpr (.inr (mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow d))))

lemma largeWindow {A : ℕ}
    (tail : ∀ n : ℕ, 168*((range n).filter fun i => A*n < b i).card ≤ n)
    {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (thin : 168*(A:ℝ)*(∑ q ∈ P, (1:ℝ)/q) ≤ 1) (cut : ℕ) :
    ∃ i ≥ cut, ∀ j < i, Adj (pos j) (pos i) → ∀ q ∈ insert p P, ¬q ∣ b j := by
  obtain ⟨S,sz,ok⟩ := density tail hp P hP thin (14*cut+1)
  by_contra! h
  have sub : S ⊆ range cut := by
    intro i hi
    rw [mem_range]
    by_contra! big
    obtain ⟨j,lt,adj,q,hq,d⟩ := h i big
    exact (ok i hi).2 j lt adj q hq d
  have := card_le_card sub
  rw [card_range] at this
  omega

/- A is the least positive uniform cutoff, whose existence was proved
above. The first question therefore concerns only finitely many pairs
of primes. It asks for recurrence of clear cells, with no exponent
parameter or bound on the waiting time. -/
def H1 : Prop :=
  let A := sInf {K : ℕ | 1 ≤ K ∧ ∀ n : ℕ,
    168*((range n).filter fun i => K*n < b i).card ≤ n}
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p < 168*A → q < 168*A →
    ∀ cut : ℕ, ∃ i ≥ cut, ∀ j < i, Adj (pos j) (pos i) →
      ∀ r ∈ ({p,q} : Finset ℕ), ¬r ∣ b j

/- The second question concerns a minimal collection of three or more
primes whose multiples block every sufficiently late cell. Is such a
collection impossible when each single deletion leaves arbitrarily
late clear cells? The sparse cases have already been removed. -/
def H2 : Prop :=
  let A := sInf {K : ℕ | 1 ≤ K ∧ ∀ n : ℕ,
    168*((range n).filter fun i => K*n < b i).card ≤ n}
  let clear := fun P : Finset ℕ => ∀ cut : ℕ, ∃ i ≥ cut,
    ∀ j < i, Adj (pos j) (pos i) → ∀ r ∈ P, ¬r ∣ b j
  ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → 3 ≤ P.card →
    (∀ p ∈ P, 1 < 168*(A:ℝ)*(∑ q ∈ P.erase p, (1:ℝ)/q)) →
    (∀ p ∈ P, clear (P.erase p)) → clear P

theorem main : H1 → H2 → OMA.R_oeis_a397826_R1_H1_R1_H1_R1.H2 := by
  intro h₁ h₂
  let A := sInf {K : ℕ | 1 ≤ K ∧ ∀ n : ℕ,
    168*((range n).filter fun i => K*n < b i).card ≤ n}
  have good : 1 ≤ A ∧ ∀ n : ℕ, 168*((range n).filter fun i => A*n < b i).card ≤ n :=
    Nat.sInf_mem (s := {K : ℕ | 1 ≤ K ∧ ∀ n : ℕ,
      168*((range n).filter fun i => K*n < b i).card ≤ n}) cutoff
  let clear := fun P : Finset ℕ => ∀ cut : ℕ, ∃ i ≥ cut,
    ∀ j < i, Adj (pos j) (pos i) → ∀ r ∈ P, ¬r ∣ b j
  have all (P : Finset ℕ) : (∀ p ∈ P, Nat.Prime p) → clear P := by
    induction P using Finset.strongInductionOn with
    | _ P ih =>
      intro primes
      by_cases sparse : ∃ p ∈ P, 168*(A:ℝ)*(∑ q ∈ P.erase p, (1:ℝ)/q) ≤ 1
      · obtain ⟨p,hp,thin⟩ := sparse
        have go := largeWindow good.2 (primes p hp) (P.erase p)
          (fun q h => primes q (mem_of_mem_erase h)) thin
        rw [insert_erase hp] at go
        exact go
      push Not at sparse
      by_cases big : 3 ≤ P.card
      · refine h₂ P primes big sparse ?_
        exact fun p hp => ih (P.erase p) (erase_ssubset hp)
          (fun q h => primes q (mem_of_mem_erase h))
      by_cases two : P.card = 2
      · obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp two
        have hp : p ∈ ({p,q} : Finset ℕ) := by simp
        have hq : q ∈ ({p,q} : Finset ℕ) := by simp
        have pp := primes p hp
        have pq := primes q hq
        apply h₁ p q pp pq ne
        · by_contra! large
          have e := sparse q hq
          rw [erase_insert_of_ne ne, erase_singleton] at e
          exact (not_lt_of_ge (pairThin pp large)) e
        · by_contra! large
          have e := sparse p hp
          rw [erase_insert (by simpa using ne)] at e
          exact (not_lt_of_ge (pairThin pq large)) e
      by_cases one : P.card = 1
      · obtain ⟨p,rfl⟩ := card_eq_one.mp one
        have := sparse p (by simp)
        norm_num at this
      have empty : P = ∅ := card_eq_zero.mp (by omega)
      subst P
      exact fun cut => ⟨cut,le_rfl,by simp⟩
  apply OMA.R_oeis_a397826_R1_H1_R1_H1_R1.exact_split.mp
  intro bound cut
  obtain ⟨i,hi,ok⟩ := all ((range (bound+1)).filter Nat.Prime) (fun _ h => (mem_filter.mp h).2) cut
  exact ⟨i,hi,fun j hj adj p hp le => ok j hj adj p
    (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)⟩

end OMA.R_oeis_a397826_R1_H1_R1_H1_R1_H2_R1
