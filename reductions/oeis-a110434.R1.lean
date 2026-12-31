import OMAStatements.S_oeis_a110434

-- Reduction oeis-a110434.R1 of A110434: Distinct numbers with least significant digit following the repetitive pattern 1,3,7,9,1,3,7,9,... such that every partial concate
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a110434_R1

open OMA.S_oeis_a110434

/- For b = m / 10 + 1, look at the first 100b matching trials whose
   least prime factor exceeds the fourth root. The first estimate
   supplies enough positions in any order. The next two are upper
   bounds on divisor counts in that initial sample. Each counts
   positions once, even if several divisors qualify.

   At most (40 + 59)b of these positions can be composite. Of the b
   prime trials left, at most b - 1 can be lost to distinct smaller
   choices before m occurs. All trials use the actual greedy prefix,
   including positions after a suffix might already have occurred. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) →
    ∃ T : Finset ℕ, 100 * (m / 10 + 1) ≤ T.card ∧
      ∀ n ∈ T,
        let q := cat (state n).1 m
        m % 10 = lastDigit n ∧ 1 < q ∧ q < q.minFac ^ 4

-- Count positions with a prime divisor above the fourth root through the cube root.
def H2 : Prop :=
  ∀ m : ℕ, m % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) → ∀ N : ℕ,
    let R := (Finset.range N).filter fun n =>
      let q := cat (state n).1 m
      m % 10 = lastDigit n ∧ 1 < q ∧ q < q.minFac ^ 4
    R.card = 100 * (m / 10 + 1) →
      (R.filter fun n =>
        let q := cat (state n).1 m
        ∃ p ∈ q.primeFactors, q < p ^ 4 ∧ p ^ 3 ≤ q).card ≤ 40 * (m / 10 + 1)

-- Count positions with a prime divisor above the cube root through the square root.
def H3 : Prop :=
  ∀ m : ℕ, m % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) → ∀ N : ℕ,
    let R := (Finset.range N).filter fun n =>
      let q := cat (state n).1 m
      m % 10 = lastDigit n ∧ 1 < q ∧ q < q.minFac ^ 4
    R.card = 100 * (m / 10 + 1) →
      (R.filter fun n =>
        let q := cat (state n).1 m
        ∃ p ∈ q.primeFactors, q < p ^ 3 ∧ p ^ 2 ≤ q).card ≤ 59 * (m / 10 + 1)

-- The used set records exactly the earlier zero-based choices.
lemma used_iff (m n : ℕ) :
    m ∈ (state n).2 ↔ ∃ i < n, step i (state i) = m := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state]
    change m ∈ insert (step n (state n)) (state n).2 ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h|⟨i, hi, h⟩)
      · exact ⟨n, Nat.lt_succ_self _, h.symm⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, hlt, h⟩

-- The proposed suffix itself witnesses nonemptiness of the search set.
lemma opportunity {n m : ℕ} (hm : 0 < m) (hd : m % 10 = lastDigit n)
    (hu : m ∉ (state n).2) (hp : (cat (state n).1 m).Prime) :
    step n (state n) ≤ m ∧ step n (state n) % 10 = m % 10 ∧
      step n (state n) ∉ (state n).2 := by
  let S := {k : ℕ | 0 < k ∧ k % 10 = lastDigit n ∧ k ∉ (state n).2 ∧
    (cat (state n).1 k).Prime}
  have he : m ∈ S := ⟨hm, hd, hu, hp⟩
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨m, he⟩
  exact ⟨Nat.sInf_le he, hs.2.1.trans hd.symm, hs.2.2.1⟩

-- If m never occurs, map each prime trial injectively to the quotient
-- by ten of the smaller choice that won at that position.
lemma skipped_bound {m : ℕ} (hpos : 0 < m)
    (hmiss : ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = m) (T : Finset ℕ)
    (hT : ∀ n ∈ T, m % 10 = lastDigit n ∧ (cat (state n).1 m).Prime) :
    T.card ≤ m / 10 := by
  have hm (n : ℕ) : step n (state n) ≠ m := by
    intro he
    exact hmiss ⟨n + 1, by omega, by simpa [a] using he⟩
  have prop (n : ℕ) (hn : n ∈ T) :
      step n (state n) < m ∧ step n (state n) % 10 = m % 10 ∧
      step n (state n) ∉ (state n).2 := by
    have hu : m ∉ (state n).2 := by
      intro hu
      obtain ⟨i, _, hi⟩ := (used_iff m n).mp hu
      exact hm i hi
    obtain ⟨hle, hr⟩ := opportunity hpos (hT n hn).1 hu (hT n hn).2
    exact ⟨lt_of_le_of_ne hle (hm n), hr⟩
  rw [← Finset.card_range (m / 10)]
  apply Finset.card_le_card_of_injOn (fun n => step n (state n) / 10)
  · intro n hn
    obtain ⟨hlt, he, _⟩ := prop n hn
    change step n (state n) / 10 ∈ Finset.range (m / 10)
    rw [Finset.mem_range]
    omega
  · intro i hi j hj heq
    obtain ⟨_, hei, hui⟩ := prop i hi
    obtain ⟨_, hej, huj⟩ := prop j hj
    change step i (state i) / 10 = step j (state j) / 10 at heq
    have he : step i (state i) = step j (state j) := by omega
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (huj ((used_iff _ _).mpr ⟨i, hij, he⟩))
    · exact hij
    · exact False.elim (hui ((used_iff _ _).mpr ⟨j, hij, he.symm⟩))

-- A composite survivor has its least factor in one of the two bands.
-- A position can contribute to both counts, but only the union matters.
lemma sieve_bound {m : ℕ} (hpos : 0 < m)
    (hmiss : ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = m) (R : Finset ℕ)
    (hR : ∀ n ∈ R,
      let q := cat (state n).1 m
      m % 10 = lastDigit n ∧ 1 < q ∧ q < q.minFac ^ 4) :
    R.card ≤
      (R.filter fun n =>
        let q := cat (state n).1 m
        ∃ p ∈ q.primeFactors, q < p ^ 4 ∧ p ^ 3 ≤ q).card +
      (R.filter fun n =>
        let q := cat (state n).1 m
        ∃ p ∈ q.primeFactors, q < p ^ 3 ∧ p ^ 2 ≤ q).card + m / 10 := by
  let A := R.filter fun n =>
    let q := cat (state n).1 m
    ∃ p ∈ q.primeFactors, q < p ^ 4 ∧ p ^ 3 ≤ q
  let B := R.filter fun n =>
    let q := cat (state n).1 m
    ∃ p ∈ q.primeFactors, q < p ^ 3 ∧ p ^ 2 ≤ q
  have hleft : (R \ (A ∪ B)).card ≤ m / 10 := by
    apply skipped_bound hpos hmiss
    intro n hn
    obtain ⟨hr, hout⟩ := Finset.mem_sdiff.mp hn
    let q := cat (state n).1 m
    obtain ⟨hd, hq, hs⟩ := hR n hr
    refine ⟨hd, ?_⟩
    change q.Prime
    change 1 < q at hq
    change q < q.minFac ^ 4 at hs
    by_contra hnp
    have hp : q.minFac ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
    apply hout
    rcases le_or_gt (q.minFac ^ 3) q with he | he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, q.minFac, hp, hs, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hr, q.minFac, hp, he, Nat.minFac_sq_le_self (by omega) hnp⟩)
  have hsum : R.card ≤ (A ∪ B).card + (R \ (A ∪ B)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro n hn
    by_cases hu : n ∈ A ∪ B
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn, hu⟩)
  exact hsum.trans (Nat.add_le_add (Finset.card_union_le A B) hleft)

-- In particular, the witnesses in the supply estimate need not be consecutive.
lemma first_sample (P : ℕ → Prop) [DecidablePred P] (k : ℕ) (T : Finset ℕ)
    (hc : k ≤ T.card) (ht : ∀ n ∈ T, P n) :
    ∃ N : ℕ, ((Finset.range N).filter P).card = k := by
  have hlarge : ∃ N : ℕ, k ≤ ((Finset.range N).filter P).card := by
    refine ⟨T.sup id + 1, hc.trans (Finset.card_le_card ?_)⟩
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) hn)), ht n hn⟩
  let N := Nat.find hlarge
  have hlo : k ≤ ((Finset.range N).filter P).card := Nat.find_spec hlarge
  refine ⟨N, le_antisymm ?_ hlo⟩
  have hprev : ∀ i < N, ¬k ≤ ((Finset.range i).filter P).card :=
    fun i hi => Nat.find_min hlarge hi
  cases he : N with
  | zero => simp
  | succ n =>
    rw [he] at hprev
    have hlt := hprev n (Nat.lt_succ_self _)
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a110434.main := by
  intro supply lower upper m hm
  have hpos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
  obtain ⟨T, hc, ht⟩ := supply m hm
  obtain ⟨N, hn⟩ := first_sample (fun n =>
    let q := cat (state n).1 m
    m % 10 = lastDigit n ∧ 1 < q ∧ q < q.minFac ^ 4) _ T hc ht
  let R := (Finset.range N).filter fun n =>
    let q := cat (state n).1 m
    m % 10 = lastDigit n ∧ 1 < q ∧ q < q.minFac ^ 4
  have hR : R.card = 100 * (m / 10 + 1) := hn
  have ha := lower m hm N hR
  have hb := upper m hm N hR
  by_contra hmiss
  have hbound := sieve_bound hpos hmiss R (fun _ hn' => (Finset.mem_filter.mp hn').2)
  have hbad : R.card ≤ 40 * (m / 10 + 1) + 59 * (m / 10 + 1) + m / 10 :=
    hbound.trans (Nat.add_le_add (Nat.add_le_add ha hb) (le_refl _))
  omega

end OMA.R_oeis_a110434_R1
