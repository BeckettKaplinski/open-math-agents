import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset

/- Use the descending factors of the parent reduction by @MonMothma1ABY.
   If their product exceeds the vertex, they comprise the entire prime
   support. At the first child only the largest eligible successor matters.
   The allowance ends in four, so division by five gives a local test on
   the two numbers of distinct prime factors. U bounds any later charge. -/
def H1 : Prop :=
  ∀ m q : ℕ,
    let h (p : ℕ) : ℕ := (p^2+p+1)/3
    let K (p : ℕ) : Finset ℕ := (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let A := fun p => (K p).card - 1
    let G (p : ℕ) : Prop := 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let B (p : ℕ) : ℕ := Nat.log 3 p - 5
    let U := fun p => min (5*(Nat.log 3 p+7)/6)
      (min (5*(Nat.log 3 p+469)/9) (5*(Nat.log 3 p+11747)/12))
    let L := Nat.log 9 m
    let k := 3*(L-1)/4
    let J := if q < (∏ t ∈ K q, t) ∧ (L < 1252 ∨ ((K q).filter (fun t : ℕ => G t)).Nonempty) then
        (h q).primeFactors.card - 1 + ((K q).filter (fun t : ℕ => G t)).sup B / 5
      else 0
    G m → G q → q ∈ K m → m < (∏ t ∈ K m, t) →
    3*(L-Nat.log 9 q) < 4*A m → L < 117474 →
    5*(k+1) ≤ 5*A m + B q + U q →
    (h m).primeFactors.card + max (B q / 5) J ≤ k + 1

/- For a later charge, j is the first value that would exceed the allowance.
   Keep only eligible children with zero charge whose U still reaches j.
   Starting one edge below q, mark a vertex if it can supply j or has a
   marked child. At the depth limit mark every surviving vertex, even if
   no charge has yet been found. This finite test can stop as soon as a
   whole level disappears. The proof works for paths of any length. -/
def H2 : Prop :=
  ∀ m q : ℕ,
    let h (p : ℕ) : ℕ := (p^2+p+1)/3
    let K (p : ℕ) : Finset ℕ := (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
    let A := fun p => (K p).card - 1
    let G (p : ℕ) : Prop := 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
    let B (p : ℕ) : ℕ := Nat.log 3 p - 5
    let U := fun p => min (5*(Nat.log 3 p+7)/6)
      (min (5*(Nat.log 3 p+469)/9) (5*(Nat.log 3 p+11747)/12))
    let L := Nat.log 9 m
    let k := 3*(L-1)/4
    let j := 5*(k+1) - (5*A m + B q)
    let D := fun p => (K p).filter fun t => G t ∧ 5*A p + B t ≤ B p
    let hit := fun p => p < (∏ t ∈ K p, t) ∧
      (L < 1252 ∨ ((K p).filter (fun t : ℕ => G t)).Nonempty) ∧ B p + j ≤ 5*A p + ((K p).filter (fun t : ℕ => G t)).sup B
    let mark := fun (f : ℕ → Prop) p => j ≤ U p ∧ (hit p ∨ ∃ t ∈ D p, f t)
    G m → G q → q ∈ K m → m < (∏ t ∈ K m, t) →
    3*(L-Nat.log 9 q) < 4*A m → L < 117474 →
    0 < j → ∀ u ∈ D q, j ≤ U u →
    ¬ (mark^[Nat.log 9 q] (fun p => j ≤ U p)) u

-- Evaluate the seven finite sums in blocks to bound recursion depth.
lemma count_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) = Nat.rec (motive := fun _ => ℕ) 0 (fun i u => u + f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]

lemma grid_count (f : ℕ → ℕ) (n b : ℕ) :
    (∑ i ∈ range (b*n), f i) = Nat.rec (motive := fun _ => ℕ) 0 (fun i u =>
      u + Nat.rec (motive := fun _ => ℕ) 0 (fun j v => v + f (b*i+j)) b) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,count_sum (fun j => f (b*n+j)) b]

-- Raising the truncation level from d to d+1 loses at most one unit
-- for each child below the new power of three.
lemma inc_deficit {S : Finset ℕ} {d c x : ℕ}
    (hc : d*S.card ≤ (∑ t ∈ S, min d (Nat.log 3 t)) + c)
    (hf : (S.filter fun t => t < 3^(d+1)).card ≤ x) :
    (d+1)*S.card ≤ (∑ t ∈ S, min (d+1) (Nat.log 3 t)) + (c+x) := by
  have hv : (∑ t ∈ S, min d (Nat.log 3 t)) + S.card ≤
      (∑ t ∈ S, min (d+1) (Nat.log 3 t)) + (S.filter fun t => t < 3^(d+1)).card := by
    have help := sum_boole (R := ℕ) (fun t : ℕ => t < 3^(d+1)) S
    rw [Nat.cast_id] at help
    have hc1 : (∑ _t ∈ S, 1 : ℕ) = S.card := by simp
    rw [← help,← hc1,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    split
    · omega
    · have : d+1 ≤ Nat.log 3 t := Nat.le_log_of_pow_le (by decide) (by omega)
      omega
  rw [add_mul,one_mul]
  omega

-- A candidate t must be 247+6i and both t and its output must be
-- coprime to 242 factorial. Integer division by the gcd counts survivors.
lemma factorial_value : Nat.factorial 242 = 237247210178623723703426334892958125059854373538060844813080307628770480085577974436018772759216742553963081960919635893998780435259246134547881589622620340072453148700826284168688557330915141203869262518766461469500859307795985863510728745569813658376580246332477245306547596895933639183197194036647794011478918338745708588469364573875187793821870649157970481220900578387759868682970073562573845836078777030011781120000000000000000000000000000000000000000000000000000000000 := by decide +kernel

set_option maxRecDepth 4096 in
lemma tab6 :
    (∑ i ∈ range (81*1), let t := 247+6*i; 1 / Nat.gcd (t * ((t^2+t+1)/3)) (Nat.factorial 242)) = 7 := by
  rw [grid_count, factorial_value]
  decide +kernel

set_option maxRecDepth 4096 in
lemma tab7 :
    (∑ i ∈ range (81*4), let t := 247+6*i; 1 / Nat.gcd (t * ((t^2+t+1)/3)) (Nat.factorial 242)) = 35 := by
  rw [grid_count, factorial_value]
  decide +kernel

set_option maxRecDepth 4096 in
lemma tab8 :
    (∑ i ∈ range (81*13), let t := 247+6*i; 1 / Nat.gcd (t * ((t^2+t+1)/3)) (Nat.factorial 242)) = 116 := by
  rw [grid_count, factorial_value]
  decide +kernel

set_option maxRecDepth 4096 in
lemma tab9 :
    (∑ i ∈ range (81*40), let t := 247+6*i; 1 / Nat.gcd (t * ((t^2+t+1)/3)) (Nat.factorial 242)) = 311 := by
  rw [grid_count, factorial_value]
  decide +kernel

set_option maxRecDepth 4096 in
lemma tab10 :
    (∑ i ∈ range (81*121), let t := 247+6*i; 1 / Nat.gcd (t * ((t^2+t+1)/3)) (Nat.factorial 242)) = 872 := by
  rw [grid_count, factorial_value]
  decide +kernel

set_option maxRecDepth 4096 in
lemma tab11 :
    (∑ i ∈ range (81*364), let t := 247+6*i; 1 / Nat.gcd (t * ((t^2+t+1)/3)) (Nat.factorial 242)) = 2571 := by
  rw [grid_count, factorial_value]
  decide +kernel

set_option maxRecDepth 4096 in
lemma tab12 :
    (∑ i ∈ range (81*1093), let t := 247+6*i; 1 / Nat.gcd (t * ((t^2+t+1)/3)) (Nat.factorial 242)) = 7835 := by
  rw [grid_count, factorial_value]
  decide +kernel

set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  let h (p : ℕ) := (p^2+p+1)/3
  let K (p : ℕ) := (h p).primeFactors.filter fun q => 3*q ≤ 2*p+1
  let A (p : ℕ) := (K p).card - 1
  let G (p : ℕ) := 729 ≤ p ∧ p.Prime ∧ p%3 = 1 ∧ (K p).Nonempty ∧
      ∀ x ∈ insert p (K p ∪ (K p).biUnion K), ∀ t ∈ (h x).primeFactors, 243 ≤ t
  let B (p : ℕ) := Nat.log 3 p - 5
  let Z (p q : ℕ) := 5*A p + B q - B p
  let F := Relation.ReflTransGen (fun p q => G p ∧ q ∈ K p ∧ Z p q = 0)

  have edge {p q : ℕ} (gp : G p) (hq : q ∈ K p) :
      q.Prime ∧ 243 ≤ q ∧ q % 3 = 1 ∧ 3*q ≤ 2*p+1 ∧ q < p := by
    obtain ⟨hm,hle⟩ := mem_filter.mp hq
    have hb := gp.2.2.2.2 p (mem_insert_self ..) q hm
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hd : q ∣ (p^2+p+1) := by
      rw [(OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq gp.2.2.1).1]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hm) 3
    exact ⟨hpr,hb,OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.split_prime hpr (by omega) hd,hle,by omega⟩

  have path_le {q r : ℕ} (f : F q r) : r ≤ q := by
    induction f with
    | refl => exact le_rfl
    | tail _ e ih => exact (edge e.1 e.2.1).2.2.2.2.le.trans ih

  -- An omitted prime times the child product would exceed h p.
  have support {p : ℕ} (gp : G p) (hp : p < ∏ t ∈ K p, t) :
      K p = (h p).primeFactors := by
    have hmul : p^2+p+1 = 3*h p := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq gp.2.2.1).1
    have hpos : 0 < h p := by omega
    apply Subset.antisymm (filter_subset _ _)
    intro t ht
    change t ∈ K p
    by_contra hnot
    have hh : 2*p+1 < 3*t := lt_of_not_ge fun he => hnot (mem_filter.mpr ⟨ht,he⟩)
    have hdiv := (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i)
      (insert_subset ht (show K p ⊆ (h p).primeFactors from filter_subset _ _))).trans
        (Nat.prod_primeFactors_dvd _)
    rw [prod_insert hnot] at hdiv
    have hl := Nat.le_of_dvd hpos hdiv
    nlinarith [Nat.mul_le_mul hh.le hp.le, gp.1]

  have b_eq {p : ℕ} (hp : 243 ≤ p) : B p + 5 = Nat.log 3 p := by
    have hh := (show 5 ≤ Nat.log 3 243 by decide).trans (Nat.log_mono_right hp)
    unfold B
    omega

  have power_bound {p : ℕ} (gp : G p) :
      h p < 3^(2*Nat.log 3 p + 1) := by
    have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    have hh := Nat.pow_le_pow_left (show p+1 ≤ 3^(Nat.log 3 p+1) from hl) 2
    rw [← pow_mul,show (Nat.log 3 p + 1)*2 = 2*Nat.log 3 p + 1 + 1 by omega,pow_succ 3] at hh
    have hmul : p^2+p+1 = 3*h p := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq gp.2.2.1).1
    nlinarith [gp.1]

  have size_bound {p : ℕ} (gp : G p) :
      ∑ t ∈ K p, Nat.log 3 t ≤ 2*Nat.log 3 p := by
    have hpos : 0 < h p := by
      have : p^2+p+1 = 3*h p := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq gp.2.2.1).1
      omega
    have hv : (∏ t ∈ K p, t) ∣ h p := (prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
      (show K p ⊆ (h p).primeFactors from filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
    have hs : 3^(∑ t ∈ K p, Nat.log 3 t) ≤ ∏ t ∈ K p, t := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact prod_le_prod' fun t ht => Nat.pow_log_le_self 3 (edge gp ht).1.ne_zero
    have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
      ((hs.trans (Nat.le_of_dvd hpos hv)).trans_lt (power_bound gp))
    omega

  have log_bound {p : ℕ} (gp : G p) :
      Nat.log 3 p ≤ 2*Nat.log 9 p + 1 := by
    have hu : 3^(Nat.log 3 p) < 3^(2 * (Nat.log 9 p+1)) := by
      rw [pow_mul]
      exact (Nat.pow_log_le_self 3 gp.2.1.ne_zero).trans_lt
        (Nat.lt_pow_succ_log_self (by decide : 1 < 9) p)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hu
    omega

  -- For endpoint zero, reserve any one child and charge it five units.
  have budget_aux {p t : ℕ} (gp : G p) (ht : t = 0 ∨ t ∈ K p) :
      ∃ S ⊆ K p, S.card = A p ∧ (∑ q ∈ S, Nat.log 3 q) + (B t + 5) ≤ 2*Nat.log 3 p := by
    have aux (q : ℕ) (hq : q ∈ K p) (hle : B t ≤ B q) :
        ∃ S ⊆ K p, S.card = A p ∧ (∑ q ∈ S, Nat.log 3 q) + (B t + 5) ≤ 2*Nat.log 3 p := by
      refine ⟨(K p).erase q, erase_subset _ _, card_erase_of_mem hq, ?_⟩
      have hh := size_bound gp
      rw [← sum_erase_add _ _ hq] at hh
      have := b_eq (edge gp hq).2.1
      omega
    rcases ht with rfl|ht
    · obtain ⟨q,hq⟩ := gp.2.2.2.1
      exact aux q hq (by rw [show B 0 = 0 by change Nat.log 3 0 - 5 = 0; decide]; omega)
    · exact aux t ht le_rfl

  have edge_bound {p t C D : ℕ} (gp : G p) (ht : t = 0 ∨ t ∈ K p)
      (hd : 5 ≤ D) (hC : ∀ S ⊆ K p, D*S.card ≤ (∑ q ∈ S, Nat.log 3 q) + C) :
      D*Z p t ≤ 5*(Nat.log 3 p + C) := by
    obtain ⟨S,hS,he,hv⟩ := budget_aux gp ht
    have hc := hC S hS
    rw [he] at hc
    have hbt : B t ≤ B p := Nat.sub_le_sub_right (Nat.log_mono_right
      (show t ≤ p by rcases ht with rfl|ht; exact Nat.zero_le _; exact (edge gp ht).2.2.2.2.le)) _
    have hb := b_eq (show 243 ≤ p by have := gp.1; omega)
    by_cases hz : Z p t = 0
    · rw [hz,mul_zero]; omega
    have hzz : Z p t + (B p - B t) = 5*A p := by unfold Z at *; omega
    have hm := Nat.mul_le_mul_right (B p-B t) hd
    have hzz' := congrArg (fun n => D*n) hzz
    simp only [mul_add,mul_left_comm D 5] at hzz'
    omega

  have screen_gcd {p t : ℕ} (gp : G p) (ht : t ∈ K p) :
      Nat.gcd (t * h t) (Nat.factorial 242) = 1 := by
    obtain ⟨hp,hlo,h3,_⟩ := edge gp ht
    by_contra he
    obtain ⟨u,hu,hd⟩ := Nat.exists_prime_and_dvd he
    have hl := (hu.dvd_factorial).mp (hd.trans (Nat.gcd_dvd_right _ _))
    rcases hu.dvd_mul.mp (hd.trans (Nat.gcd_dvd_left _ _)) with hs|hs
    · have := (Nat.prime_dvd_prime_iff_eq hu hp).mp hs
      omega
    · have ht0 : h t ≠ 0 := by have : t^2+t+1 = 3*h t := (OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1.small_eq h3).1; omega
      have hx : t ∈ insert p (K p ∪ (K p).biUnion K) :=
        mem_insert_of_mem (mem_union_left _ ht)
      have := gp.2.2.2.2 t hx u (Nat.mem_primeFactors.mpr ⟨hu,hs,ht0⟩)
      omega

  have filter_bound {p : ℕ} (gp : G p) {S : Finset ℕ} (hs : S ⊆ K p) {d n : ℕ}
      (hlim : 3^d ≤ 247 + 6*n) :
      (S.filter fun t => t < 3^d).card ≤
      ∑ i ∈ range n, let t := 247+6*i
                     1 / Nat.gcd (t * h t) (Nat.factorial 242) := by
    let test (i : ℕ) := Nat.gcd ((247+6*i)*h (247+6*i)) (Nat.factorial 242) = 1
    apply le_trans (b := ((range n).filter test).card)
    · apply card_le_card_of_injOn (fun t => t / 6 - 41)
      · intro t ht
        obtain ⟨hm,hb⟩ := mem_filter.mp ht
        obtain ⟨hp,hlo,h3,_⟩ := edge gp (hs hm)
        have ho := hp.eq_two_or_odd.resolve_left (by omega)
        refine mem_filter.mpr ⟨mem_range.mpr (show t / 6 - 41 < n by omega),?_⟩
        unfold test
        rw [show 247 + 6 * (t / 6 - 41) = t by omega]
        exact screen_gcd gp (hs hm)
      · intro t ht u hu he
        obtain ⟨hp,hlo,h3,_⟩ := edge gp (hs (mem_filter.mp ht).1)
        obtain ⟨hp',hlo',h3',_⟩ := edge gp (hs (mem_filter.mp hu).1)
        have ho := hp.eq_two_or_odd.resolve_left (by omega)
        have ho' := hp'.eq_two_or_odd.resolve_left (by omega)
        change t / 6 - 41 = u / 6 - 41 at he
        omega
    · have help := sum_boole (R := ℕ) test (range n)
      rw [Nat.cast_id] at help
      rw [← help]
      apply sum_le_sum
      intro i hi
      split
      · rename_i he
        unfold test at he
        dsimp only
        rw [he, Nat.div_one]
      · exact Nat.zero_le _

  have base_deficit {p : ℕ} (gp : G p) {S : Finset ℕ} (hs : S ⊆ K p) :
      5*S.card ≤ (∑ t ∈ S, min 5 (Nat.log 3 t)) + 0 := by
    rw [add_zero,mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun t ht => le_min le_rfl ((show 5 ≤ Nat.log 3 243 by decide).trans
      (Nat.log_mono_right (edge gp (hs ht)).2.1))

  have all_deficits {p : ℕ} (gp : G p) {S : Finset ℕ} (hs : S ⊆ K p) :
      6*S.card ≤ (∑ t ∈ S, Nat.log 3 t) + 7 ∧
      9*S.card ≤ (∑ t ∈ S, Nat.log 3 t) + 469 ∧
      12*S.card ≤ (∑ t ∈ S, Nat.log 3 t) + 11747 := by
    have h5 := base_deficit gp hs
    have h6 := inc_deficit h5 ((filter_bound gp hs (d := 6) (n := 81*1) (by decide)).trans_eq tab6)
    have h7 := inc_deficit h6 ((filter_bound gp hs (d := 7) (n := 81*4) (by decide)).trans_eq tab7)
    have h8 := inc_deficit h7 ((filter_bound gp hs (d := 8) (n := 81*13) (by decide)).trans_eq tab8)
    have h9 := inc_deficit h8 ((filter_bound gp hs (d := 9) (n := 81*40) (by decide)).trans_eq tab9)
    have h10 := inc_deficit h9 ((filter_bound gp hs (d := 10) (n := 81*121) (by decide)).trans_eq tab10)
    have h11 := inc_deficit h10 ((filter_bound gp hs (d := 11) (n := 81*364) (by decide)).trans_eq tab11)
    have h12 := inc_deficit h11 ((filter_bound gp hs (d := 12) (n := 81*1093) (by decide)).trans_eq tab12)
    have finish (d c : ℕ) (h : d*S.card ≤ (∑ t ∈ S, min d (Nat.log 3 t)) + c) :
        d*S.card ≤ (∑ t ∈ S, Nat.log 3 t) + c :=
      h.trans (Nat.add_le_add_right (sum_le_sum fun _ _ => min_le_right _ _) _)
    exact ⟨finish _ _ h6,finish _ _ h9,finish _ _ h12⟩

  -- At large heights the two bounds at level twelve suffice on their own.
  have big_pair {m q r s : ℕ} (gm : G m) (hq : q ∈ K m)
      (hr : r ≤ q) (gr : G r) (hs : s = 0 ∨ s ∈ K r) (hl : 117474 ≤ Nat.log 9 m) :
      B m + Z m q + Z r s ≤ 5 * (3 * (Nat.log 9 m - 1) / 4) + 4 := by
    have h1 := edge_bound gm (Or.inr hq) (D := 12) (C := 11747) (by decide)
      (fun _ h => (all_deficits gm h).2.2)
    have h2 := edge_bound gr hs (D := 12) (C := 11747) (by decide)
      (fun _ h => (all_deficits gr h).2.2)
    have h3 := Nat.log_mono_right (b := 3) (hr.trans (edge gm hq).2.2.2.2.le)
    have h4 := log_bound gm
    unfold B
    omega

  have first_pos {m q : ℕ} (gm : G m) (hq : q ∈ K m)
      (hd : 3*(Nat.log 9 m - Nat.log 9 q) < 4*A m) :
      B m + Z m q = 5*A m + B q := by
    have hh := (edge gm hq).2.1
    have hl := Nat.pow_log_le_self 9 (show q ≠ 0 by omega)
    change (3^2)^(Nat.log 9 q) ≤ q at hl
    rw [← pow_mul] at hl
    have hq' := Nat.le_log_of_pow_le (by decide : 1 < 3) hl
    have hm := log_bound gm
    unfold Z B
    omega

  have cap_pair {p t : ℕ} (gp : G p) (ht : t = 0 ∨ t ∈ K p) :
      Z p t ≤ min (5*(Nat.log 3 p+7)/6)
        (min (5*(Nat.log 3 p+469)/9) (5*(Nat.log 3 p+11747)/12)) := by
    have h6 := edge_bound gp ht (D := 6) (C := 7) (by decide)
      (fun _ h => (all_deficits gp h).1)
    have h9 := edge_bound gp ht (D := 9) (C := 469) (by decide)
      (fun _ h => (all_deficits gp h).2.1)
    have h12 := edge_bound gp ht (D := 12) (C := 11747) (by decide)
      (fun _ h => (all_deficits gp h).2.2)
    exact le_min (by omega) (le_min (by omega) (by omega))

  -- The final zero endpoint gets no logarithm back. Level nine suffices.
  have last_zero {m q r : ℕ} (gm : G m) (hq : q ∈ K m)
      (hr : r ≤ q) (gr : G r) (hl : 1252 ≤ Nat.log 9 m) :
      B m + Z m q + Z r 0 ≤ 5 * (3 * (Nat.log 9 m - 1) / 4) + 4 := by
    have h1 := edge_bound gm (Or.inr hq) (D := 9) (C := 469) (by decide)
      (fun _ h => (all_deficits gm h).2.1)
    have h2 := ((all_deficits gr (S := K r) Subset.rfl).2.1).trans
      (Nat.add_le_add_right (size_bound gr) _)
    have h3 := Nat.log_mono_right (b := 3) (hr.trans (edge gm hq).2.2.2.2.le)
    have h4 := log_bound gm
    have h5 := gr.2.2.2.1.card_pos
    have h6 := b_eq (show 243 ≤ r by have := gr.1; omega)
    have h7 := b_eq (show 243 ≤ m by have := gm.1; omega)
    have h8 : Z r 0 = 5*((K r).card-1) - B r := by
      change 5*((K r).card-1) + B 0 - B r = _
      rw [show B 0 = 0 by change Nat.log 3 0 - 5 = 0; decide,add_zero]
    omega

  let U := fun p => min (5*(Nat.log 3 p+7)/6)
    (min (5*(Nat.log 3 p+469)/9) (5*(Nat.log 3 p+11747)/12))
  let D := fun p => (K p).filter fun t => G t ∧ 5*A p + B t ≤ B p
  have path_first {y r : ℕ} (f : F y r) (gr : G r) :
      G y ∧ (y = r ∨ ∃ u ∈ D y, F u r) := by
    induction f with
    | refl => exact ⟨gr,Or.inl rfl⟩
    | @tail a b path step ih =>
      obtain ⟨ga,ht,hz⟩ := step
      obtain ⟨gy,hh⟩ := ih ga
      refine ⟨gy,Or.inr ?_⟩
      rcases hh with rfl|⟨u,hu,hf⟩
      · exact ⟨b,mem_filter.mpr ⟨ht,gr,Nat.sub_eq_zero_iff_le.mp hz⟩,Relation.ReflTransGen.refl⟩
      · exact ⟨u,hu,Relation.ReflTransGen.tail hf ⟨ga,ht,hz⟩⟩
  have monoU {p q : ℕ} (hh : p ≤ q) : U p ≤ U q := by
    have := Nat.log_mono_right (b := 3) hh
    unfold U
    gcongr
  intro m q r s
  change G m → q ∈ K m → m < (∏ t ∈ K m, t) →
    3*(Nat.log 9 m - Nat.log 9 q) < 4*A m →
    Nat.log 9 m < 63773040 →
    F q r → G r → r < (∏ t ∈ K r, t) → (s = 0 ∨ s ∈ K r ∧ G s) →
    B m + Z m q + Z r s ≤ 5 * (3 * (Nat.log 9 m - 1) / 4) + 4
  intro gm hq hvm hd _ hf gr hvr hs
  let L := Nat.log 9 m
  let k := 3*(L-1)/4
  change 3*(L-Nat.log 9 q) < 4*A m at hd
  change B m + Z m q + Z r s ≤ 5*k+4
  have hs' : s = 0 ∨ s ∈ K r := hs.imp_right And.left
  have hrq := path_le hf
  by_cases hl : 117474 ≤ L
  · exact big_pair gm hq hrq gr hs' hl
  have hterms : L < 1252 ∨ ((K r).filter (fun t => G t)).Nonempty ∨ s = 0 := by
    rcases hs with he|⟨h,g⟩
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl ⟨s,mem_filter.mpr ⟨h,g⟩⟩)
  by_cases hgood : L < 1252 ∨ ((K r).filter (fun t => G t)).Nonempty
  · rw [first_pos gm hq hd]
    by_contra! hbad
    have hcap : Z r s ≤ U r := cap_pair gr hs'
    have hnext : 5*(k+1) ≤ 5*A m + B q + U q := by
      have := hcap.trans (monoU hrq)
      omega
    have hsup : B s ≤ ((K r).filter (fun t => G t)).sup B := by
      rcases hs with he|⟨hs,hg⟩
      · rw [he,show B 0 = 0 by decide]
        exact Nat.zero_le _
      · exact le_sup (f := B) (mem_filter.mpr ⟨hs,hg⟩)
    obtain ⟨gq,hpath⟩ := path_first hf gr
    have hcount := h1 m q gm gq hq hvm hd (by omega : L < 117474) hnext
    change (h m).primeFactors.card + max (B q / 5)
      (if q < (∏ t ∈ K q, t) ∧ (L < 1252 ∨ ((K q).filter (fun t => G t)).Nonempty) then
        (h q).primeFactors.card - 1 + ((K q).filter (fun t => G t)).sup B / 5 else 0) ≤ k + 1 at hcount
    rw [← support gm hvm] at hcount
    have ha : A m + 1 = (K m).card := Nat.sub_add_cancel gm.2.2.2.1.card_pos
    have hj0 : 5*A m + B q < 5*(k+1) := by omega
    rcases hpath with he|⟨u,hu,hur⟩
    · subst q
      rw [if_pos ⟨hvr,hgood⟩,← support gr hvr] at hcount
      change 5*k+4 < 5*A m + B r + (5*((K r).card-1)+B s-B r) at hbad
      omega
    let j := 5*(k+1) - (5*A m+B q)
    have hj : 0 < j := Nat.sub_pos_of_lt hj0
    have hz : j ≤ Z r s := by unfold j; omega
    have hc : j ≤ U r := hz.trans hcap
    let hit := fun p => p < (∏ t ∈ K p, t) ∧
      (L < 1252 ∨ ((K p).filter (fun t => G t)).Nonempty) ∧ B p + j ≤ 5*A p + ((K p).filter (fun t => G t)).sup B
    let mark := fun (f : ℕ → Prop) p => j ≤ U p ∧ (hit p ∨ ∃ t ∈ D p, f t)
    have hh : hit r := by
      refine ⟨hvr,hgood,?_⟩
      change j ≤ 5*A r + B s - B r at hz
      omega
    -- Every genuine offending path survives every finite marking test.
    have follow (n : ℕ) {v : ℕ} (hv : F v r) :
        (mark^[n] (fun p => j ≤ U p)) v := by
      induction n generalizing v with
      | zero => exact hc.trans (monoU (path_le hv))
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hc.trans (monoU (path_le hv)),?_⟩
        rcases (path_first hv gr).2 with rfl|⟨w,hw,hw'⟩
        · exact Or.inl hh
        · exact Or.inr ⟨w,hw,ih hw'⟩
    exact h2 m q gm gq hq hvm hd (by omega : L < 117474) hj u hu
      (hc.trans (monoU (path_le hur))) (follow (Nat.log 9 q) hur)
  · have hL : 1252 ≤ L := by omega
    have he : s = 0 := ((hterms.resolve_left (by omega)).resolve_left (fun h => hgood (Or.inr h)))
    rw [he]
    exact last_zero gm hq hrq gr hL

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
