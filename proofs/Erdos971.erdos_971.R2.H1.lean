import OMAReductions.R_Erdos971_erdos_971_R2

-- Step Erdos971.erdos_971.R2.H1: hypothesis H1 of reduction Erdos971.erdos_971.R2
-- Credit: @para1lel

/-!
# Repeat primes at two cutoffs

Count the primes up to x that have a smaller prime in the same class.
Only these primes contribute to the sum of earlier-prime counts, so their
number is the support size in Cauchy-Schwarz. Even at the larger cutoff y
none of them can be the least prime representing a coprime class.
-/

open Finset Erdos971

private theorem least_spec {a d : ℕ} (hd : 0 < d) (ha : a.Coprime d) :
    (leastCongruentPrime a d).Prime ∧ leastCongruentPrime a d ≡ a [MOD d] := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨p,_,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a d).mpr ha) 0
  exact Nat.sInf_mem (s:={q : ℕ | q.Prime ∧ q ≡ a [MOD d]})
    ⟨p,hp,(ZMod.natCast_eq_natCast_iff p a d).mp he⟩

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R2.H1 := by
  intro d hd x y hxy k
  let P := Nat.primesLE ⌊x⌋₊
  let R := P.filter fun p => k p ≠ 0
  refine ⟨R.card, ?_, ?_⟩
  · have eq : ∑ p ∈ R, k p = ∑ p ∈ P, k p :=
      sum_filter_of_ne fun _ _ h => h
    have eq2 : ∑ p ∈ R, (k p)^2 = ∑ p ∈ P, (k p)^2 :=
      sum_filter_of_ne fun p _ h e => h (by rw [e]; norm_num)
    change (∑ p ∈ P, k p)^2 ≤ (R.card : ℝ) * ∑ p ∈ P, (k p)^2
    rw [← eq,← eq2]
    simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) k
  · let A := (range d).filter fun a => a.Coprime d
    let f := fun a => leastCongruentPrime a d
    let E := A.filter fun a => ¬ (f a : ℝ) > y
    have facts (a) (ha : a ∈ E) : a < d ∧ (f a).Prime ∧ f a ≡ a [MOD d] := by
      obtain ⟨hav,_⟩ := mem_filter.mp ha
      obtain ⟨l,c⟩ := mem_filter.mp hav
      exact ⟨mem_range.mp l,least_spec hd c⟩
    have hinj : Set.InjOn f (E : Set ℕ) := by
      intro a ha b hb hab
      obtain ⟨la,_,ca⟩ := facts a ha
      obtain ⟨lb,_,cb⟩ := facts b hb
      rw [hab] at ca
      exact (ca.symm.trans cb).eq_of_lt_of_lt la lb
    have disj : Disjoint (E.image f) R := by
      apply disjoint_left.mpr
      intro p he hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have mod := (facts a ha).2.2
      apply (mem_filter.mp hr).2
      have empty : ((range (f a)).filter fun q => q.Prime ∧ q ≡ f a [MOD d]) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨l,p,c⟩ := mem_filter.mp hq
        have le : f a ≤ q := Nat.sInf_le
          (s:={r : ℕ | r.Prime ∧ r ≡ a [MOD d]}) (show q ∈ _ from ⟨p,c.trans mod⟩)
        exact (mem_range.mp l).not_ge le
      change ((((Iio (f a)).filter fun q => q.Prime ∧ q ≡ f a [MOD d]).card : ℕ) : ℝ) = 0
      rw [Nat.Iio_eq_range,empty,card_empty,Nat.cast_zero]
    have sub : E.image f ∪ R ⊆ Nat.primesLE ⌊y⌋₊ := by
      intro p hp
      apply Nat.mem_primesLE.mpr
      rcases mem_union.mp hp with he|hr
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
        exact ⟨Nat.le_floor (le_of_not_gt (mem_filter.mp ha).2),(facts a ha).2.1⟩
      · obtain ⟨hx,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hr).1
        exact ⟨hx.trans (Nat.floor_mono hxy),hp⟩
    have bound := card_le_card sub
    rw [card_union_of_disjoint disj,card_image_of_injOn hinj,Nat.primesLE_card_eq_primeCounting] at bound
    have tot : A.card = d.totient := by
      unfold A Nat.totient
      congr 1
      ext a
      simp only [mem_filter,Nat.coprime_comm (n:=a)]
    have part : #{a < d | a.Coprime d ∧ (f a : ℝ) > y} + E.card = d.totient := by
      rw [Nat.Iio_eq_range,← tot,← filter_filter]
      exact card_filter_add_card_filter_not (s:=A) (fun a => (f a : ℝ) > y)
    rw [← part,add_assoc]
    exact Nat.add_le_add_left bound _
