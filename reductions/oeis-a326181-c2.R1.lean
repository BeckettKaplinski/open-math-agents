import OMAStatements.S_oeis_a326181_c2

-- Reduction oeis-a326181-c2.R1 of A326181
-- Credit: @king-p3nguin

/-!
The comment of Giovanni Resta on A326181 predicts 756 terms if the six
known triperfect numbers are all of A005820. Here the six fibres are counted
unconditionally. Only triperfect numbers that are themselves divisor sums
matter for the remaining question.

The certificates use two lists. D enumerates the divisors of the target
and gives proper factors for composite predecessors. L lists all possible
exact prime powers, with each pair representing a prime and its exponent.
The entry B[a] bounds the search at exponent a ≥ 2. Every table is checked
in the kernel. The source data for comparison are at
https://oeis.org/A326181 and https://oeis.org/A326181/b326181.txt.

The second part removes the power of two from a hypothetical new target.
The proof of necessity is included so the four cases give an equivalence.
-/

namespace OMA.R_oeis_a326181_c2_R1

/-- A triperfect number whose exact two-part is 2 would come from an
odd perfect number. Every odd perfect number is itself a counterexample. -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → ArithmeticFunction.sigma 1 u ≠ 2 * u

/-- The case of an odd triperfect value. Such a value must be a square,
and only squares and twice squares can map to it. -/
def H2 : Prop :=
  ∀ b x y : ℕ, b ≤ 1 → 0 < x → Odd y →
    ArithmeticFunction.sigma 1 (2^b * x^2) = y^2 →
    ArithmeticFunction.sigma 1 (y^2) ≠ 3 * y^2

/-- Even, positive two-adic order. Cancel the factor 2^(a+1)−1 forced
into the odd part, and ask for the two possible residual multipliers. -/
def H3 : Prop :=
  ∀ a t : ℕ, 2 ≤ a → Even a → Odd t →
    let d := 2^(a+1)-1
    ArithmeticFunction.sigma 1 (d*t) = 3 * 2^a * t →
    (∃ n : ℕ, ArithmeticFunction.sigma 1 n = 2^a * (d*t)) →
    (a = 8 ∧ t = 3515) ∨ (a = 14 ∧ t = 95)

/-- Odd two-adic order at least three. The factor forced into the odd part
is now (2^(a+1)−1)/3. -/
def H4 : Prop :=
  ∀ a t : ℕ, 3 ≤ a → Odd a → Odd t →
    let d := (2^(a+1)-1)/3
    ArithmeticFunction.sigma 1 (d*t) = 2^a * t →
    (∃ n : ℕ, ArithmeticFunction.sigma 1 n = 2^a * (d*t)) →
    (a = 3 ∧ t = 3) ∨ (a = 5 ∧ t = 1) ∨
      (a = 9 ∧ t = 3) ∨ (a = 13 ∧ t = 33)

open ArithmeticFunction

/-- The divisor sum of a prime power in a form suitable for integer arithmetic. -/
lemma geometric {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
  rw [sigma_one_apply_prime_pow hp, ← geom_sum_mul_of_one_le hp.one_le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

lemma split_power {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    ∃ t : ℕ, 0 < t ∧ p.Coprime t ∧ p ^ n.factorization p * t = n :=
  ⟨_, Nat.ordCompl_pos p hn.ne', Nat.coprime_ordCompl hp hn.ne',
    Nat.ordProj_mul_ordCompl_eq_self n p⟩

lemma after_power {p t e : ℕ} (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) (q : ℕ) :
    (p ^ e * t).factorization q = if q = p then e else t.factorization q := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ht.ne', hp.factorization_pow,
    Finsupp.add_apply]
  by_cases he : q = p
  · subst q
    simp [Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc)]
  · simp [he]

/-- Count by including or excluding an exact prime power. The auxiliary u is a
product of primes already used. In the inclusion branch p cannot be used again,
even if another exponent for p occurs later in the list. -/
lemma count_inverse (L : List (ℕ × ℕ))
    (ok : ∀ b ∈ L, Nat.Prime b.1 ∧ 0 < b.2) (nd : L.Nodup) (m w : ℕ) :
    let F := {n : ℕ | 0 < n ∧ sigma 1 n = m ∧ n.Coprime w ∧
      ∀ q : ℕ, 0 < n.factorization q → (q, n.factorization q) ∈ L}
    F.Finite ∧ F.ncard = List.foldr (fun (b : ℕ × ℕ) (recF : ℕ → ℕ → ℕ) v u =>
    let d := (b.1^(b.2+1)-1)/(b.1-1)
    recF v u + if v % d = 0 ∧ u % b.1 ≠ 0 then recF (v/d) (u*b.1) else 0)
    (fun v _ => if v = 1 then 1 else 0) L m w := by
  let S := fun (l : List (ℕ × ℕ)) (v u : ℕ) =>
    {n : ℕ | 0 < n ∧ sigma 1 n = v ∧ n.Coprime u ∧
      ∀ q : ℕ, 0 < n.factorization q → (q, n.factorization q) ∈ l}
  change (S L m w).Finite ∧ (S L m w).ncard = _
  induction L generalizing m w with
  | nil =>
    have h : S [] m w = if m = 1 then {1} else ∅ := by
      ext n
      constructor
      · rintro ⟨hn, hv, -, hall⟩
        have hz : n.factorization = 0 := by
          ext q
          exact Nat.eq_zero_of_not_pos (fun h => List.not_mem_nil (hall q h))
        have he := ((Nat.factorization_eq_zero_iff' n).mp hz).resolve_left hn.ne'
        subst n
        simp at hv
        simp [← hv]
      · split
        · rintro (rfl : n = 1)
          simp_all [S]
        · simp
    rw [h]
    by_cases h1 : m = 1 <;> simp [List.foldr, h1]
  | cons b l ih =>
    obtain ⟨p, e⟩ := b
    obtain ⟨hp, he⟩ : Nat.Prime p ∧ 0 < e := ok _ List.mem_cons_self
    obtain ⟨hnot, nd'⟩ := List.nodup_cons.mp nd
    specialize ih (fun b h => ok b (List.mem_cons_of_mem _ h)) nd'
    let d := (p ^ (e + 1) - 1) / (p - 1)
    have hd : sigma 1 (p ^ e) = d := geometric hp e
    have hd0 : 0 < d := hd ▸ sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)
    let X := S l m w
    let Y := S l (m / d) (w * p)
    let f := fun t : ℕ => p ^ e * t
    have hf : Function.Injective f := mul_right_injective₀ (pow_ne_zero _ hp.ne_zero)
    have incl : X ⊆ S ((p,e) :: l) m w := by
      rintro n ⟨hn, hσ, hc, ha⟩
      exact ⟨hn, hσ, hc, fun q hq => List.mem_cons_of_mem _ (ha q hq)⟩
    have part : ∀ n ∈ S ((p,e) :: l) m w, n ∈ X ∨
        (m % d = 0 ∧ w % p ≠ 0) ∧ n ∈ f '' Y := by
      rintro n ⟨hn, hσ, hc, ha⟩
      by_cases hh : n.factorization p = e
      · right
        obtain ⟨t, ht, hpt, hnt⟩ := split_power hn hp
        rw [hh] at hnt
        subst n
        rw [isMultiplicative_sigma.map_mul_of_coprime (hpt.pow_left e), hd] at hσ
        rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff he] at hc
        refine ⟨⟨Nat.dvd_iff_mod_eq_zero.mp ⟨_, hσ.symm⟩,
          fun h => hp.coprime_iff_not_dvd.mp hc.1 (Nat.dvd_iff_mod_eq_zero.mpr h)⟩, t,
          ⟨ht, ?_, Nat.coprime_mul_iff_right.mpr ⟨hc.2, hpt.symm⟩, ?_⟩, rfl⟩
        · rw [← hσ, Nat.mul_div_cancel_left _ hd0]
        · intro q hq
          have hne : q ≠ p := by
            rintro rfl
            exact hp.coprime_iff_not_dvd.mp hpt (Nat.dvd_of_factorization_pos hq.ne')
          have eq := after_power (e := e) hp ht hpt q
          rw [if_neg hne] at eq
          have hx := ha q (eq.symm ▸ hq)
          rw [eq] at hx
          exact (List.mem_cons.mp hx).resolve_left (fun h => hne (congrArg Prod.fst h))
      · left
        refine ⟨hn, hσ, hc, fun q hq => (List.mem_cons.mp (ha q hq)).resolve_left ?_⟩
        rintro h
        obtain ⟨rfl, h'⟩ := Prod.mk.inj h
        exact hh h'
    have hdis : Disjoint X (f '' Y) := by
      apply Set.disjoint_left.mpr
      rintro _ hx ⟨t, ⟨ht, -, hc, -⟩, rfl⟩
      have eq : (f t).factorization p = e := by
        simpa [f] using after_power (e := e) hp ht
          (Nat.coprime_mul_iff_right.mp hc).2.symm p
      apply hnot
      have hh := hx.2.2.2 p (eq.symm ▸ he)
      rwa [eq] at hh
    have hX := ih m w
    have hY := ih (m / d) (w * p)
    rw [List.foldr_cons]
    dsimp only
    by_cases cond : m % d = 0 ∧ w % p ≠ 0
    · have eq : S ((p,e) :: l) m w = X ∪ (f '' Y) := by
        apply Set.Subset.antisymm
        · exact fun n h => (part n h).imp_right And.right
        · rintro _ (hx | ⟨t, ⟨ht, hm, hcop, hrest⟩, rfl⟩)
          · exact incl hx
          obtain ⟨hw, htp⟩ := Nat.coprime_mul_iff_right.mp hcop
          have hpw : p.Coprime w := hp.coprime_iff_not_dvd.mpr
            (fun h => cond.2 (Nat.dvd_iff_mod_eq_zero.mp h))
          refine ⟨Nat.mul_pos (pow_pos hp.pos e) ht, ?_,
            Nat.coprime_mul_iff_left.mpr ⟨hpw.pow_left e, hw⟩, ?_⟩
          · dsimp [f]
            rw [isMultiplicative_sigma.map_mul_of_coprime (htp.symm.pow_left e), hd,
              hm, Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr cond.1)]
          · intro q
            dsimp only [f]
            rw [after_power hp ht htp.symm]
            split
            · rintro -
              subst q
              exact List.mem_cons_self
            · exact fun h => List.mem_cons_of_mem _ (hrest q h)
      rw [eq, Set.ncard_union_eq hdis hX.1 (hY.1.image _),
        Set.ncard_image_of_injective Y hf, if_pos cond]
      exact ⟨hX.1.union (hY.1.image f), congrArg₂ (· + ·) hX.2 hY.2⟩
    · have eq : S ((p,e) :: l) m w = X :=
        Set.Subset.antisymm (fun n h => (part n h).resolve_right (fun hx => cond hx.1)) incl
      rw [eq, if_neg cond, add_zero]
      exact hX

/-- Trial division, in short blocks of residues ±1 modulo six. -/
lemma check_prime (p : ℕ) (h : (fun p : ℕ =>
      (p == 2) || (p == 3) ||
      (decide (5 ≤ p) && p % 2 != 0 && p % 3 != 0 &&
        (List.range (p.sqrt / 768 + 1)).all (fun i =>
          (List.range 128).all (fun j =>
            let t := 6 * (128*i+j)
            (t+5 == p || p % (t+5) != 0) && (t+7 == p || p % (t+7) != 0))))) p = true) :
    p.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with (h|h)|⟨⟨⟨hp, h2⟩, h3⟩, good⟩
  · exact h.symm ▸ Nat.prime_two
  · exact h.symm ▸ Nat.prime_three
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun k hk hkp hd => ?_⟩
  have hn2 : k % 2 ≠ 0 := fun h => h2 (Nat.dvd_iff_mod_eq_zero.mp
    ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hd))
  have hn3 : k % 3 ≠ 0 := fun h => h3 (Nat.dvd_iff_mod_eq_zero.mp
    ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hd))
  let a := (k - 5) / 6
  have hh := good (a/128) (by dsimp [a]; omega) (a%128) (by omega)
  have ht : 6 * (128 * (a / 128) + a % 128) + 5 = k ∨
      6 * (128 * (a / 128) + a % 128) + 7 = k := by
    dsimp [a]
    omega
  have hkp' : k ≠ p := ne_of_lt (lt_of_le_of_lt hkp (Nat.sqrt_lt_self (by omega)))
  rcases ht with ht|ht
  · rw [ht] at hh
    exact (hh.1.resolve_left hkp') (Nat.dvd_iff_mod_eq_zero.mp hd)
  · rw [ht] at hh
    exact (hh.2.resolve_left hkp') (Nat.dvd_iff_mod_eq_zero.mp hd)

lemma check_bases {L : List (ℕ × ℕ)}
    (ok : L.all (fun b => (fun p : ℕ =>
      (p == 2) || (p == 3) ||
      (decide (5 ≤ p) && p % 2 != 0 && p % 3 != 0 &&
        (List.range (p.sqrt / 768 + 1)).all (fun i =>
          (List.range 128).all (fun j =>
            let t := 6 * (128*i+j)
            (t+5 == p || p % (t+5) != 0) && (t+7 == p || p % (t+7) != 0))))) b.1 && b.2 != 0) = true) :
    ∀ b ∈ L, Nat.Prime b.1 ∧ 0 < b.2 := by
  intro b hb
  obtain ⟨h, k⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok b hb)
  exact ⟨check_prime _ h, Nat.pos_of_ne_zero (bne_iff_ne.mp k)⟩

/-- Each divisor d of m gives at most one exponent-one candidate p = d−1.
For a composite d−1 the second field supplies a proper factor. The divisor
table is exhaustive by its length and strict ordering. -/
lemma first_powers (m : ℕ) (hm : 0 < m) (L D : List (ℕ × ℕ))
    (hd : sigma 0 m = D.length) (hs : (D.map Prod.fst).SortedLT)
    (good : D.all (fun z =>
      m % z.1 == 0 &&
        (decide (z.1 ≤ 2) || (decide (1 < z.2) && decide (z.2 < z.1 - 1) &&
          (z.1 - 1) % z.2 == 0) || L.contains (z.1 - 1, 1))) = true) :
    ∀ p : ℕ, p.Prime → sigma 1 (p ^ 1) ∣ m → (p, 1) ∈ L := by
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.contains_iff_mem] at good
  have eq : (D.map Prod.fst).toFinset = m.divisors := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd'
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd')
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr (good z hz).1, hm.ne'⟩
    · rw [List.toFinset_card_of_nodup hs.nodup, ← sigma_zero_apply, hd, List.length_map]
  intro p hp h
  have hp2 := hp.two_le
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, geom_sum_one, pow_one, add_comm] at h
  have hmem := Nat.mem_divisors.mpr ⟨h, hm.ne'⟩
  rw [← eq] at hmem
  obtain ⟨⟨d, k⟩, hz, hdk⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  change d = p + 1 at hdk
  subst d
  have hx := (good _ hz).2
  simp only [Nat.add_sub_cancel] at hx
  rcases hx with (hle|⟨⟨h1,h2⟩,h3⟩)|hh
  · change p + 1 ≤ 2 at hle
    omega
  · have hh := hp.eq_one_or_self_of_dvd k (Nat.dvd_iff_mod_eq_zero.mpr h3)
    omega
  · exact hh

/-- For a square, the odd geometric sum divides the odd part. This avoids
searching up to the square root of an unnecessarily large even number. -/
lemma bound_square {m p k oddPart : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hmk : m = oddPart * 2 ^ k) (h : sigma 1 (p ^ 2) ∣ m) :
    sigma 1 (p ^ 2) ≤ oddPart := by
  have hodd : Odd (sigma 1 (p ^ 2)) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      geom_sum_one, pow_one]
    have he : Even (p + p ^ 2) := by
      rw [sq, ← one_add_mul]
      rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
      omega
    rw [add_assoc]
    exact (odd_one.add_even he)
  have hco : (sigma 1 (p ^ 2)).Coprime (2 ^ k) := hodd.coprime_two_right.pow_right k
  rw [hmk] at h
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hmk; omega))
    (hco.dvd_of_dvd_mul_right h)

/-- Check all exponents from two up to the binary length of m. Each
entry B[a] is certified by a power comparison before it is used. -/
lemma higher_powers (m : ℕ) (hm : 0 < m) (L : List (ℕ × ℕ))
    (k oddPart : ℕ) (hmk : m = oddPart * 2 ^ k) (B : List ℕ)
    (maxA : m < 2 ^ B.length)
    (good : (List.range B.length).all (fun a =>
        decide (a < 2) ||
        (let b := B[a]?.getD 0
         decide ((if a = 2 then oddPart else m) < (b+1)^a) &&
         (List.range b).all (fun j =>
           let p := j+2
           ((p != 2 && p%2 == 0) || (p != 3 && p%3 == 0) ||
             m % ((p^(a+1)-1)/(p-1)) != 0 || L.contains (p,a))))) = true) :
    ∀ p a : ℕ, p.Prime → 2 ≤ a → sigma 1 (p ^ a) ∣ m → (p,a) ∈ L := by
  intro p a hp ha hd
  have hp2 := hp.two_le
  have hle : p ^ a ≤ sigma 1 (p ^ a) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  have hbound := Nat.le_of_dvd hm hd
  have hal : a < B.length := by
    by_contra! h
    exact (not_le.mpr maxA)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        ((Nat.pow_le_pow_left hp2 _).trans (hle.trans hbound)))
  have hh := List.all_eq_true.mp good a (List.mem_range.mpr hal)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, beq_iff_eq, List.contains_iff_mem] at hh
  obtain ⟨hu, ht⟩ := hh.resolve_left (by omega)
  have hpa : p ^ a ≤ (if a = 2 then oddPart else m) := by
    split
    · subst a
      exact hle.trans (bound_square hm hp hmk hd)
    · exact hle.trans hbound
  have hpb : p ≤ B[a]?.getD 0 := by
    by_contra! h
    exact (not_le.mpr hu) ((Nat.pow_le_pow_left h _).trans hpa)
  have hj := ht (p - 2) (by omega)
  rw [Nat.sub_add_cancel hp2] at hj
  rcases hj with ((⟨h2,u⟩|⟨h3,u⟩)|hmod)|hmem
  · exact (h2 ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr u)).symm).elim
  · exact (h3 ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr u)).symm).elim
  · rw [← geometric hp] at hmod
    exact (hmod (Nat.dvd_iff_mod_eq_zero.mp hd)).elim
  · exact hmem

/-- A divisor table, exponent cutoffs, and a list of candidate prime powers
together certify the exact cardinality of one inverse image. -/
lemma certify (m c : ℕ) (hm : 0 < m)
    (L D : List (ℕ × ℕ)) (k oddPart : ℕ) (B : List ℕ)
    (hd : sigma 0 m = D.length)
    (hs : (D.map Prod.fst).SortedLT)
    (ds : D.all (fun z =>
      m % z.1 == 0 &&
        (decide (z.1 ≤ 2) || (decide (1 < z.2) && decide (z.2 < z.1 - 1) &&
          (z.1 - 1) % z.2 == 0) || L.contains (z.1 - 1, 1))) = true)
    (hmk : m = oddPart * 2 ^ k)
    (maxA : m < 2 ^ B.length)
    (es : (List.range B.length).all (fun a =>
        decide (a < 2) ||
        (let b := B[a]?.getD 0
         decide ((if a = 2 then oddPart else m) < (b+1)^a) &&
         (List.range b).all (fun j =>
           let p := j+2
           ((p != 2 && p%2 == 0) || (p != 3 && p%3 == 0) ||
             m % ((p^(a+1)-1)/(p-1)) != 0 || L.contains (p,a))))) = true)
    (ok : L.all (fun b => (fun p : ℕ =>
      (p == 2) || (p == 3) ||
      (decide (5 ≤ p) && p % 2 != 0 && p % 3 != 0 &&
        (List.range (p.sqrt / 768 + 1)).all (fun i =>
          (List.range 128).all (fun j =>
            let t := 6 * (128*i+j)
            (t+5 == p || p % (t+5) != 0) && (t+7 == p || p % (t+7) != 0))))) b.1 && b.2 != 0) = true)
    (nd : L.Nodup)
    (cnt : List.foldr (fun (b : ℕ × ℕ) (recF : ℕ → ℕ → ℕ) v u =>
    let d := (b.1^(b.2+1)-1)/(b.1-1)
    recF v u + if v % d = 0 ∧ u % b.1 ≠ 0 then recF (v/d) (u*b.1) else 0)
    (fun v _ => if v = 1 then 1 else 0) L m 1 = c) :
    {n : ℕ | sigma 1 n = m}.Finite ∧ {n : ℕ | sigma 1 n = m}.ncard = c := by
  have eq : {n : ℕ | sigma 1 n = m} =
      {n : ℕ | 0 < n ∧ sigma 1 n = m ∧ n.Coprime 1 ∧
        ∀ q : ℕ, 0 < n.factorization q → (q, n.factorization q) ∈ L} := by
    ext n
    refine ⟨fun (h : sigma 1 n = m) => ?_, fun h => h.2.1⟩
    have hn : 0 < n := sigma_pos_iff.mp (h.symm ▸ hm : 0 < sigma 1 n)
    refine ⟨hn, h, Nat.coprime_one_right n, fun p he => ?_⟩
    have hp : p.Prime := by
      by_contra hnp
      rw [Nat.factorization_eq_zero_of_not_prime n hnp] at he
      omega
    obtain ⟨t, -, hc, ht⟩ := split_power hn hp
    have hdv : sigma 1 (p ^ n.factorization p) ∣ m := by
      refine ⟨sigma 1 t, ?_⟩
      rw [← isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), ht, h]
    by_cases h1 : n.factorization p = 1
    · rw [h1] at hdv ⊢
      exact first_powers m hm L D hd hs ds p hp hdv
    · exact higher_powers m hm L k oddPart hmk B maxA es p _ hp (by omega) hdv
  rw [eq]
  have h := count_inverse L (check_bases ok) nd m 1
  exact ⟨h.1, h.2.trans cnt⟩

/-- Evaluate σ₀ and σ₁ together, without unfolding the definition of
the divisor finset at any of the large inputs. -/
lemma sigma_step (m p e u a b r s : ℕ) (h : m = p^e*u)
    (hp : p.Prime) (hco : Nat.Coprime (p^e) u)
    (ha : (e+1)*r = a) (hb : (p^(e+1)-1)/(p-1)*s = b)
    (hu : sigma 0 u = r ∧ sigma 1 u = s) :
    sigma 0 m = a ∧ sigma 1 m = b := by
  subst m
  constructor
  · rw [isMultiplicative_sigma.map_mul_of_coprime hco,
      sigma_zero_apply_prime_pow hp, hu.1, ha]
  · rw [isMultiplicative_sigma.map_mul_of_coprime hco,
      geometric hp, hu.2, hb]

lemma sigma_unit : sigma 0 1 = 1 ∧ sigma 1 1 = 1 := by
  simp


lemma target_120 :
    sigma 0 120 = 16 ∧ sigma 1 120 = 3 * 120 := by
  refine sigma_step 120 2 3 15 16 360 4 24
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 15 3 1 5 4 24 2 6
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 5 5 1 1 2 6 1 1
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  exact sigma_unit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma fibre_120 :
    {n : ℕ | sigma 1 n = 120}.Finite ∧
    {n : ℕ | sigma 1 n = 120}.ncard = 4 := by
  let L : List (ℕ × ℕ) :=
    [(59,1), (29,1), (23,1), (19,1), (11,1), (7,1),
      (5,1), (3,3), (3,1), (2,3), (2,1)]
  let D : List (ℕ × ℕ) :=
    [(1,0), (2,0), (3,0), (4,0), (5,2), (6,0),
      (8,0), (10,3), (12,0), (15,2), (20,0), (24,0),
      (30,0), (40,3), (60,0), (120,7)]
  let B : List ℕ := [0, 0, 3, 4, 3, 2, 2]
  refine certify 120 4 (by decide) L D 3 15 B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (target_120).1
  all_goals decide +kernel

lemma target_672 :
    sigma 0 672 = 24 ∧ sigma 1 672 = 3 * 672 := by
  refine sigma_step 672 2 5 21 24 2016 4 32
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 21 3 1 7 4 32 2 8
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 7 7 1 1 2 8 1 1
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  exact sigma_unit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma fibre_672 :
    {n : ℕ | sigma 1 n = 672}.Finite ∧
    {n : ℕ | sigma 1 n = 672}.ncard = 8 := by
  let L : List (ℕ × ℕ) :=
    [(223,1), (167,1), (83,1), (47,1), (41,1), (31,1),
      (23,1), (13,1), (11,1), (7,1), (5,1), (3,1),
      (2,2), (2,1)]
  let D : List (ℕ × ℕ) :=
    [(1,0), (2,0), (3,0), (4,0), (6,0), (7,2),
      (8,0), (12,0), (14,0), (16,3), (21,2), (24,0),
      (28,3), (32,0), (42,0), (48,0), (56,5), (84,0),
      (96,5), (112,3), (168,0), (224,0), (336,5), (672,11)]
  let B : List ℕ := [0, 0, 4, 8, 5, 3, 2, 2, 2, 2]
  refine certify 672 8 (by decide) L D 5 21 B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (target_672).1
  all_goals decide +kernel

lemma target_523776 :
    sigma 0 523776 = 80 ∧ sigma 1 523776 = 3 * 523776 := by
  refine sigma_step 523776 2 9 1023 80 1571328 8 1536
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 1023 3 1 341 8 1536 4 384
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 341 11 1 31 4 384 2 32
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 31 31 1 1 2 32 1 1
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  exact sigma_unit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma fibre_523776 :
    {n : ℕ | sigma 1 n = 523776}.Finite ∧
    {n : ℕ | sigma 1 n = 523776}.ncard = 35 := by
  let L : List (ℕ × ℕ) :=
    [(261887,1), (11903,1), (8447,1), (4091,1), (3967,1), (2111,1),
      (1487,1), (991,1), (743,1), (383,1), (263,1), (191,1),
      (131,1), (127,1), (61,1), (47,1), (43,1), (31,1),
      (23,1), (11,1), (7,1), (5,2), (5,1), (3,1),
      (2,9), (2,4), (2,1)]
  let D : List (ℕ × ℕ) :=
    [(1,0), (2,0), (3,0), (4,0), (6,0), (8,0),
      (11,2), (12,0), (16,3), (22,3), (24,0), (31,2),
      (32,0), (33,2), (44,0), (48,0), (62,0), (64,3),
      (66,5), (88,3), (93,2), (96,5), (124,3), (128,0),
      (132,0), (176,5), (186,5), (192,0), (248,13), (256,3),
      (264,0), (341,2), (352,3), (372,7), (384,0), (496,3),
      (512,7), (528,17), (682,3), (704,19), (744,0), (768,13),
      (992,0), (1023,2), (1056,5), (1364,29), (1408,3), (1488,0),
      (1536,5), (1984,3), (2046,5), (2112,0), (2728,3), (2816,5),
      (2976,5), (3968,0), (4092,0), (4224,41), (5456,5), (5632,3),
      (5952,11), (7936,3), (8184,7), (8448,0), (10912,3), (11904,0),
      (15872,59), (16368,13), (16896,5), (21824,139), (23808,7), (32736,5),
      (43648,3), (47616,5), (65472,7), (87296,5), (130944,37), (174592,3),
      (261888,0), (523776,5)]
  let B : List ℕ := [0, 0, 31, 80, 26, 13, 8, 6, 5, 4, 3, 3, 2, 2,
      2, 2, 2, 2, 2]
  refine certify 523776 35 (by decide) L D 9 1023 B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (target_523776).1
  all_goals decide +kernel

lemma target_459818240 :
    sigma 0 459818240 = 288 ∧ sigma 1 459818240 = 3 * 459818240 := by
  refine sigma_step 459818240 2 8 1796165 288 1379454720 32 2699520
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 1796165 5 1 359233 32 2699520 16 449920
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 359233 7 1 51319 16 449920 8 56240
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 51319 19 1 2701 8 56240 4 2812
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 2701 37 1 73 4 2812 2 74
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 73 73 1 1 2 74 1 1
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  exact sigma_unit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma fibre_459818240 :
    {n : ℕ | sigma 1 n = 459818240}.Finite ∧
    {n : ℕ | sigma 1 n = 459818240}.ncard = 73 := by
  let L : List (ℕ × ℕ) :=
    [(16422079,1), (2873863,1), (1775359,1), (1512559,1), (864319,1), (776719,1),
      (605023,1), (410551,1), (345727,1), (331519,1), (194179,1), (170239,1),
      (98419,1), (89983,1), (65407,1), (56239,1), (44383,1), (40879,1),
      (39367,1), (37813,1), (33151,1), (27739,1), (20719,1), (19417,1),
      (11839,1), (10639,1), (9343,1), (8287,1), (6079,1), (5839,1),
      (5623,1), (5179,1), (2659,1), (2239,1), (1459,1), (1279,1),
      (1063,1), (1021,1), (739,1), (607,1), (379,1), (223,1),
      (151,1), (139,1), (137,2), (127,1), (79,1), (73,1),
      (37,1), (31,1), (19,1), (13,1), (11,2), (7,1),
      (3,3), (3,1), (2,8), (2,2)]
  let D : List (ℕ × ℕ) :=
    [(1,0), (2,0), (4,0), (5,2), (7,2), (8,0),
      (10,3), (14,0), (16,3), (19,2), (20,0), (28,3),
      (32,0), (35,2), (37,2), (38,0), (40,3), (56,5),
      (64,3), (70,3), (73,2), (74,0), (76,3), (80,0),
      (95,2), (112,3), (128,0), (133,2), (140,0), (146,5),
      (148,3), (152,0), (160,3), (185,2), (190,3), (224,0),
      (256,3), (259,2), (266,5), (280,3), (292,3), (296,5),
      (304,3), (320,11), (365,2), (370,3), (380,0), (448,3),
      (511,2), (518,11), (532,3), (560,13), (584,11), (592,3),
      (608,0), (640,3), (665,2), (703,2), (730,3), (740,0),
      (760,3), (896,5), (1022,0), (1036,3), (1064,0), (1120,3),
      (1168,3), (1184,7), (1216,3), (1280,0), (1295,2), (1330,3),
      (1387,2), (1406,5), (1460,0), (1480,3), (1520,7), (1792,3),
      (2044,3), (2072,19), (2128,3), (2240,0), (2336,5), (2368,3),
      (2432,11), (2555,2), (2590,3), (2660,0), (2701,2), (2774,47),
      (2812,3), (2920,3), (2960,11), (3040,3), (3515,2), (4088,61),
      (4144,3), (4256,5), (4480,3), (4672,3), (4736,5), (4864,3),
      (4921,2), (5110,3), (5180,0), (5320,3), (5402,11), (5548,3),
      (5624,0), (5840,0), (5920,3), (6080,0), (6935,2), (7030,3),
      (8176,3), (8288,0), (8512,3), (8960,17), (9344,0), (9472,3),
      (9709,2), (9842,13), (10220,11), (10360,3), (10640,0), (10804,3),
      (11096,5), (11248,3), (11680,3), (11840,0), (12160,3), (13505,2),
      (13870,3), (14060,17), (16352,83), (16576,3), (17024,29), (18688,3),
      (18907,2), (19418,0), (19684,3), (20440,3), (20720,0), (21280,3),
      (21608,17), (22192,3), (22496,5), (23360,7), (23680,3), (24320,83),
      (24605,2), (27010,3), (27740,0), (28120,3), (32704,3), (33152,0),
      (34048,3), (37814,0), (38836,3), (39368,0), (40880,0), (41440,3),
      (42560,11), (43216,3), (44384,0), (44992,3), (46720,3), (47360,13),
      (48545,2), (49210,3), (51319,2), (54020,7), (55480,3), (56240,0),
      (65408,0), (66304,3), (75628,3), (77672,11), (78736,3), (81760,3),
      (82880,67), (85120,3), (86432,19), (88768,3), (89984,0), (93440,41),
      (94535,2), (97090,3), (98420,0), (102638,197), (108040,3), (110960,17),
      (112480,3), (130816,3), (151256,5), (155344,3), (157472,17), (163520,101),
      (165760,3), (170240,0), (172864,3), (177536,5), (179968,3), (189070,3),
      (194180,0), (196840,3), (205276,3), (216080,29), (221920,3), (224960,7),
      (256595,2), (302512,3), (310688,13), (314944,3), (327040,3), (331520,0),
      (345728,0), (355072,3), (359233,2), (378140,61), (388360,3), (393680,11),
      (410552,0), (432160,3), (443840,11), (449920,3), (513190,3), (605024,0),
      (621376,3), (629888,83), (654080,593), (691456,3), (718466,5), (756280,3),
      (776720,0), (787360,3), (821104,3), (864320,0), (887680,3), (899840,131),
      (1026380,31), (1210048,3), (1242752,17), (1259776,3), (1436932,3), (1512560,0),
      (1553440,3), (1574720,107), (1642208,7), (1728640,3), (1775360,0), (1796165,2),
      (2052760,3), (2420096,5), (2485504,3), (2873864,0), (3025120,3), (3106880,43),
      (3149440,3), (3284416,3), (3457280,7), (3592330,3), (4105520,11), (4840192,3),
      (5747728,3), (6050240,13), (6213760,3), (6298880,769), (6568832,967), (7184660,17),
      (8211040,3), (11495456,5), (12100480,3), (12427520,13), (13137664,3), (14369320,3),
      (16422080,0), (22990912,3), (24200960,43), (28738640,577), (32844160,3), (45981824,733),
      (57477280,3), (65688320,89), (91963648,3), (114954560,79), (229909120,3), (459818240,41)]
  let B : List ℕ := [0, 0, 1340, 771, 146, 54, 27, 17, 12, 9, 7, 6, 5, 4,
      4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2,
      2]
  refine certify 459818240 73 (by decide) L D 8 1796165 B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (target_459818240).1
  all_goals decide +kernel

lemma target_1476304896 :
    sigma 0 1476304896 = 224 ∧ sigma 1 1476304896 = 3 * 1476304896 := by
  refine sigma_step 1476304896 2 13 180213 224 4428914688 16 270336
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 180213 3 1 60071 16 270336 8 67584
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 60071 11 1 5461 8 67584 4 5632
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 5461 43 1 127 4 5632 2 128
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 127 127 1 1 2 128 1 1
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  exact sigma_unit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma fibre_1476304896 :
    {n : ℕ | sigma 1 n = 1476304896}.Finite ∧
    {n : ℕ | sigma 1 n = 1476304896}.ncard = 49 := by
  let L : List (ℕ × ℕ) :=
    [(23067263,1), (16776191,1), (11184127,1), (8583167,1), (5812223,1), (5722111,1),
      (4291583,1), (2097023,1), (1441703,1), (780287,1), (726527,1), (699007,1),
      (536447,1), (528383,1), (262127,1), (240283,1), (195071,1), (131063,1),
      (66047,1), (48767,1), (33791,1), (33023,1), (30271,1), (16763,1),
      (11351,1), (8447,1), (8191,1), (6143,1), (5503,1), (4127,1),
      (2837,1), (2111,1), (2063,1), (1523,1), (1031,1), (761,1),
      (383,1), (263,1), (257,1), (191,1), (131,1), (127,1),
      (47,1), (43,1), (31,1), (23,1), (19,2), (11,1),
      (7,1), (5,1), (3,1), (2,13), (2,6), (2,1)]
  let D : List (ℕ × ℕ) :=
    [(1,0), (2,0), (3,0), (4,0), (6,0), (8,0),
      (11,2), (12,0), (16,3), (22,3), (24,0), (32,0),
      (33,2), (43,2), (44,0), (48,0), (64,3), (66,5),
      (86,5), (88,3), (96,5), (127,2), (128,0), (129,2),
      (132,0), (172,3), (176,5), (192,0), (254,11), (256,3),
      (258,0), (264,0), (344,7), (352,3), (381,2), (384,0),
      (473,2), (508,3), (512,7), (516,5), (528,17), (688,3),
      (704,19), (762,0), (768,13), (946,3), (1016,5), (1024,3),
      (1032,0), (1056,5), (1376,5), (1397,2), (1408,3), (1419,2),
      (1524,0), (1536,5), (1892,31), (2032,3), (2048,23), (2064,0),
      (2112,0), (2752,3), (2794,3), (2816,5), (2838,0), (3048,11),
      (3072,37), (3784,3), (4064,17), (4096,3), (4128,0), (4191,2),
      (4224,41), (5461,2), (5504,0), (5588,37), (5632,3), (5676,5),
      (6096,5), (6144,0), (7568,7), (8128,3), (8192,0), (8256,5),
      (8382,17), (8448,0), (10922,67), (11008,3), (11176,3), (11264,7),
      (11352,0), (12192,73), (12288,11), (15136,3), (16256,5), (16383,2),
      (16512,11), (16764,0), (16896,5), (21844,3), (22016,5), (22352,7),
      (22528,3), (22704,73), (24384,37), (24576,5), (30272,0), (32512,3),
      (32766,5), (33024,0), (33528,13), (33792,0), (43688,7), (44032,3),
      (44704,3), (45056,5), (45408,17), (48768,0), (60071,2), (60544,3),
      (65024,7), (65532,19), (66048,0), (67056,5), (67584,19), (87376,3),
      (88064,83), (89408,29), (90112,3), (90816,5), (97536,5), (120142,3),
      (121088,19), (130048,3), (131064,0), (132096,5), (134112,41), (135168,17),
      (174752,37), (176128,3), (178816,3), (180213,2), (181632,23), (195072,0),
      (240284,0), (242176,3), (260096,5), (262128,0), (264192,61), (268224,19),
      (270336,5), (349504,3), (352256,5), (357632,43), (360426,5), (363264,47),
      (390144,13), (480568,3), (484352,7), (520192,3), (524256,5), (528384,0),
      (536448,0), (699008,0), (715264,3), (720852,17), (726528,0), (780288,0),
      (961136,5), (968704,3), (1040384,17), (1048512,487), (1056768,53), (1072896,5),
      (1398016,3), (1430528,7), (1441704,0), (1453056,5), (1560576,5), (1922272,3),
      (1937408,31), (2097024,0), (2145792,17), (2796032,7), (2861056,3), (2883408,41),
      (2906112,13), (3121152,11), (3844544,571), (3874816,3), (4194048,11), (4291584,0),
      (5592064,3), (5722112,0), (5766816,5), (5812224,0), (7689088,3), (8388096,5),
      (8583168,0), (11184128,0), (11444224,3), (11533632,103), (11624448,17), (15378176,5),
      (16776192,0), (17166336,5), (22368256,3), (23067264,0), (30756352,3), (33552384,643),
      (34332672,907), (44736512,2731), (46134528,19), (61512704,7), (67104768,47), (92269056,5),
      (123025408,3), (134209536,5), (184538112,17), (246050816,5), (369076224,8573), (492101632,3),
      (738152448,107), (1476304896,5)]
  let B : List ℕ := [0, 0, 424, 1138, 196, 68, 33, 20, 14, 10, 8, 6, 5, 5,
      4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2,
      2, 2, 2]
  refine certify 1476304896 49 (by decide) L D 13 180213 B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (target_1476304896).1
  all_goals decide +kernel

lemma target_51001180160 :
    sigma 0 51001180160 = 480 ∧ sigma 1 51001180160 = 3 * 51001180160 := by
  refine sigma_step 51001180160 2 14 3112865 480 153003540480 32 4669440
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 3112865 5 1 622573 32 4669440 16 778240
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 622573 7 1 88939 16 778240 8 97280
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 88939 19 1 4681 8 97280 4 4864
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 4681 31 1 151 4 4864 2 152
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  refine sigma_step 151 151 1 1 2 152 1 1
    (by decide) (by norm_num) (by decide) (by decide) (by decide) ?_
  exact sigma_unit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
lemma fibre_51001180160 :
    {n : ℕ | sigma 1 n = 51001180160}.Finite ∧
    {n : ℕ | sigma 1 n = 51001180160}.ncard = 587 := by
  let L : List (ℕ × ℕ) :=
    [(51001180159,1), (2684272639,1), (411299839,1), (95866879,1), (45536767,1), (21647359,1),
      (12369919,1), (12062719,1), (10895359,1), (8658943,1), (6426559,1), (5411839,1),
      (4980583,1), (4444159,1), (2723839,1), (2539519,1), (1606639,1), (1468927,1),
      (918079,1), (680959,1), (367231,1), (272383,1), (253951,1), (229519,1),
      (170239,1), (160663,1), (149791,1), (111103,1), (91807,1), (84559,1),
      (81919,1), (75391,1), (69439,1), (63487,1), (47119,1), (39679,1),
      (37447,1), (35839,1), (32983,1), (21139,1), (20479,1), (17359,1),
      (11779,1), (10639,1), (8191,1), (6079,1), (5737,1), (5119,1),
      (4831,1), (4339,1), (3967,1), (3583,1), (3019,1), (2659,1),
      (2239,1), (2113,1), (1279,1), (1063,1), (991,1), (619,1),
      (607,1), (433,1), (379,1), (223,1), (151,1), (139,1),
      (127,1), (79,1), (61,1), (37,1), (31,1), (19,1),
      (13,1), (11,2), (7,1), (5,2), (3,3), (3,1),
      (2,14), (2,4), (2,2)]
  let D : List (ℕ × ℕ) :=
    [(1,0), (2,0), (4,0), (5,2), (7,2), (8,0),
      (10,3), (14,0), (16,3), (19,2), (20,0), (28,3),
      (31,2), (32,0), (35,2), (38,0), (40,3), (56,5),
      (62,0), (64,3), (70,3), (76,3), (80,0), (95,2),
      (112,3), (124,3), (128,0), (133,2), (140,0), (151,2),
      (152,0), (155,2), (160,3), (190,3), (217,2), (224,0),
      (248,13), (256,3), (266,5), (280,3), (302,7), (304,3),
      (310,3), (320,11), (380,0), (434,0), (448,3), (496,3),
      (512,7), (532,3), (560,13), (589,2), (604,3), (608,0),
      (620,0), (640,3), (665,2), (755,2), (760,3), (868,3),
      (896,5), (992,0), (1024,3), (1057,2), (1064,0), (1085,2),
      (1120,3), (1178,11), (1208,17), (1216,3), (1240,3), (1280,0),
      (1330,3), (1510,3), (1520,7), (1736,5), (1792,3), (1984,3),
      (2048,23), (2114,0), (2128,3), (2170,3), (2240,0), (2356,3),
      (2416,3), (2432,11), (2480,37), (2560,3), (2660,0), (2869,2),
      (2945,2), (3020,0), (3040,3), (3472,3), (3584,0), (3968,0),
      (4096,3), (4123,2), (4228,3), (4256,5), (4340,0), (4480,3),
      (4681,2), (4712,7), (4832,0), (4864,3), (4960,3), (5120,0),
      (5285,2), (5320,3), (5738,0), (5890,3), (6040,3), (6080,0),
      (6944,53), (7168,3), (7936,3), (8192,0), (8246,5), (8456,5),
      (8512,3), (8680,3), (8960,17), (9362,11), (9424,3), (9664,3),
      (9728,71), (9920,7), (10240,3), (10570,3), (10640,0), (11476,3),
      (11780,0), (12080,47), (12160,3), (13888,3), (14336,5), (14345,2),
      (15872,59), (16384,3), (16492,3), (16912,3), (17024,29), (17360,0),
      (17920,3), (18724,3), (18848,47), (19328,7), (19456,3), (19840,3),
      (20083,2), (20480,0), (20615,2), (21140,0), (21280,3), (22952,59),
      (23405,2), (23560,3), (24160,3), (24320,83), (27776,5), (28672,3),
      (28690,3), (31744,3), (32767,2), (32984,0), (33824,149), (34048,3),
      (34720,3), (35840,0), (37448,0), (37696,3), (38656,3), (38912,167),
      (39680,0), (40166,5), (40960,3), (41230,3), (42280,3), (42560,11),
      (45904,3), (46810,3), (47120,0), (48320,211), (48640,3), (55552,3),
      (57344,11), (57380,7), (63488,0), (65534,13), (65968,3), (67648,3),
      (68096,5), (69440,0), (71680,3), (74896,3), (75392,0), (77312,13),
      (77824,3), (79360,3), (80332,3), (81920,0), (82460,13), (84560,0),
      (85120,3), (88939,2), (91808,0), (93620,17), (94240,3), (96640,3),
      (97280,7), (100415,2), (111104,0), (114688,3), (114760,3), (126976,3),
      (131068,3), (131936,5), (135296,5), (136192,3), (138880,3), (143360,23),
      (149792,0), (150784,3), (154624,3), (155648,317), (158720,11), (160664,0),
      (163835,2), (164920,3), (169120,3), (170240,0), (177878,7), (183616,3),
      (187240,3), (188480,17), (193280,347), (194560,3), (200830,3), (222208,3),
      (229520,0), (253952,0), (262136,5), (263872,3), (270592,3), (272384,0),
      (277760,37), (286720,3), (299584,3), (301568,7), (309248,17), (311296,3),
      (317440,3), (321328,3), (327670,3), (329840,499), (338240,11), (340480,3),
      (355756,3), (367232,0), (374480,7), (376960,3), (386560,3), (389120,61),
      (401660,17), (444416,5), (444695,2), (459040,3), (507904,3), (524272,3),
      (527744,71), (541184,53), (544768,3), (555520,3), (573440,19), (599168,191),
      (603136,3), (618496,3), (622573,2), (634880,7), (642656,5), (655340,23),
      (659680,3), (676480,3), (680960,0), (711512,181), (734464,3), (748960,3),
      (753920,43), (773120,71), (778240,3), (803320,3), (888832,3), (889390,3),
      (918080,0), (1048544,17), (1055488,3), (1082368,3), (1089536,5), (1111040,53),
      (1198336,3), (1206272,11), (1236992,7), (1245146,5), (1269760,3), (1285312,3),
      (1310680,3), (1319360,457), (1352960,41), (1361920,3), (1423024,3), (1468928,0),
      (1497920,67), (1507840,3), (1546240,3), (1556480,23), (1606640,0), (1777664,43),
      (1778780,313), (1836160,3), (2097088,3), (2110976,5), (2164736,5), (2179072,3),
      (2222080,3), (2396672,47), (2412544,3), (2473984,3), (2490292,3), (2539520,0),
      (2570624,11), (2621360,13), (2638720,3), (2705920,3), (2723840,0), (2846048,53),
      (2937856,3), (2995840,3), (3015680,353), (3092480,13), (3112865,2), (3213280,3),
      (3555328,3), (3557560,3), (3672320,7), (4194176,5), (4221952,3), (4329472,3),
      (4444160,0), (4793344,3), (4825088,547), (4980584,0), (5141248,3), (5242720,3),
      (5277440,113), (5411840,0), (5447680,3), (5692096,3), (5875712,37), (5991680,107),
      (6031360,3), (6184960,3), (6225730,3), (6426560,0), (7115120,11), (7344640,3),
      (8388352,3), (8443904,13), (8658944,0), (8888320,3), (9586688,11), (9650176,3),
      (9961168,3), (10282496,5), (10485440,2411), (10554880,3), (10823680,3), (10895360,0),
      (11384192,7), (11751424,3), (11983360,3), (12062720,0), (12369920,0), (12451460,463),
      (12853120,3), (14230240,3), (14689280,11), (16776704,29), (16887808,3), (17317888,3),
      (17776640,157), (19173376,3), (19922336,5), (20564992,3), (20970880,3), (21109760,11),
      (21647360,0), (22768384,3), (23502848,29), (23966720,7), (24125440,3), (24902920,3),
      (25706240,13), (28460480,59), (29378560,3), (33553408,3), (33775616,5), (38346752,3329),
      (39844672,3), (41129984,1307), (41941760,19), (42219520,3), (43294720,3), (45536768,0),
      (47005696,3), (47933440,3), (48250880,17), (49805840,1051), (51412480,3), (56920960,3),
      (58757120,79), (67106816,5), (67551232,3), (76693504,3), (79689344,773), (82259968,3),
      (83883520,3), (84439040,29), (86589440,53), (91073536,3), (95866880,0), (99611680,3),
      (102824960,17), (113841920,439), (117514240,3), (134213632,3), (159378688,3), (164519936,5),
      (167767040,11), (168878080,3), (182147072,67), (191733760,3), (199223360,29), (205649920,3),
      (227683840,3), (235028480,7), (268427264,13), (318757376,5), (329039872,3), (335534080,3),
      (337756160,13), (364294144,3), (383467520,19), (398446720,3), (411299840,0), (455367680,13),
      (536854528,3), (637514752,3), (671068160,821), (728588288,7), (796893440,167), (822599680,3),
      (910735360,3), (1275029504,11), (1342136320,3), (1457176576,3), (1593786880,3), (1645199360,631),
      (1821470720,541), (2550059008,3), (2684272640,0), (3187573760,887), (3642941440,3), (5100118016,5),
      (6375147520,3), (7285882880,11), (10200236032,3), (12750295040,137), (25500590080,3), (51001180160,0)]
  let B : List ℕ := [0, 0, 1764, 3708, 475, 138, 60, 33, 21, 15, 11, 9, 7, 6,
      5, 5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2,
      2, 2, 2, 2, 2, 2, 2, 2]
  refine certify 51001180160 587 (by decide) L D 14 3112865 B ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (target_51001180160).1
  all_goals decide +kernel

/-- If both the argument and its divisor sum are odd, then each prime
exponent is even. -/
lemma square_odd {u : ℕ} (hu : Odd u) (hs : Odd (sigma 1 u)) : IsSquare u := by
  have h0 : 0 < u := hu.pos
  rw [Nat.prod_primeFactors_pow_factorization h0.ne']
  refine Finset.isSquare_prod _ (fun p hp => ?_)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpo : Odd p := hu.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1
  obtain ⟨v, -, hc, hv⟩ := split_power h0 hp'
  have ho : Odd (sigma 1 (p ^ u.factorization p)) := hs.of_dvd_nat
    ⟨sigma 1 v, by rw [← isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), hv]⟩
  rw [sigma_one_apply_prime_pow hp', Finset.odd_sum_iff_odd_card_odd,
    Finset.filter_true_of_mem (fun i _ => hpo.pow), Finset.card_range] at ho
  have he : Even (u.factorization p) := by
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  exact he.isSquare_pow _

lemma sigma_pow_two (a : ℕ) : sigma 1 (2 ^ a) = 2 ^ (a+1) - 1 := by
  simp [geometric Nat.prime_two]

lemma odd_preimage {n : ℕ} (hn : 0 < n) (hs : Odd (sigma 1 n)) :
    ∃ b x : ℕ, 0 < x ∧ b ≤ 1 ∧ n = 2 ^ b * x ^ 2 := by
  obtain ⟨a, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rw [he, isMultiplicative_sigma.map_mul_of_coprime
    (hu.coprime_two_left.pow_left a)] at hs
  obtain ⟨v, hv⟩ := isSquare_iff_exists_sq u |>.mp
    (square_odd hu (hs.of_dvd_nat (dvd_mul_left _ _)))
  refine ⟨a%2, 2 ^ (a/2) * v, ?_, by omega, ?_⟩
  · have hpos : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv; simp [hv] at hu)
    positivity
  · rw [he, hv, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
      show a%2 + a/2*2 = a by omega]

lemma mersenne_odd (a : ℕ) : Odd (2^(a+1)-1) := by
  rw [pow_succ, Nat.odd_iff]
  have : 0 < 2^a := by positivity
  omega

lemma mersenne_three (a : ℕ) :
    (2 ^ (a+1) - 1) % 3 = if Even a then 1 else 0 := by
  have hpow (b : ℕ) : (2 ^ (2*b)) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have h1 : 0 < 2 ^ a := by positivity
  rw [pow_succ]
  split
  · rename_i h
    obtain ⟨b, hb⟩ := h
    rw [← two_mul] at hb
    rw [hb]
    have h2 := hpow b
    omega
  · rename_i h
    obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp h
    rw [hb, pow_succ]
    have h2 := hpow b
    omega

/-- Extract the forced divisor of the odd part u. Here g is the common
factor cancelled from 3 and 2^(a+1)−1, so g is 1 or 3. -/
lemma normalize_even {a u d g c : ℕ} (hu : Odd u)
    (hd : g * d = 2^(a+1)-1) (hc : g*c = 3) (hco : d.Coprime c)
    (h : sigma 1 (2^a * u) = 3 * (2^a * u)) :
    ∃ t : ℕ, 0 < t ∧ Odd t ∧ u = d * t ∧ sigma 1 (d * t) = c * 2^a * t := by
  have hdo : Odd d := (mersenne_odd a).of_dvd_nat ⟨g, by rw [mul_comm, hd]⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left a),
    sigma_pow_two, ← hd, ← hc] at h
  have he : d * sigma 1 u = c * 2^a * u := Nat.mul_left_cancel hg (by
    calc
      _ = g*d * sigma 1 u := by ring
      _ = _ := h
      _ = _ := by ring)
  have hdv : d ∣ u := (hco.mul_right (hdo.coprime_two_right.pow_right a)).dvd_of_dvd_mul_left
    ⟨sigma 1 u, he.symm⟩
  obtain ⟨t, htu⟩ := hdv
  have hto : Odd t := hu.of_dvd_nat ⟨d, by rw [mul_comm, ← htu]⟩
  refine ⟨t, hto.pos, hto, htu, Nat.mul_left_cancel hdo.pos ?_⟩
  rw [htu] at he
  rw [he]
  ring

/-- Every attainable triperfect value is on the list under the four
residual assertions. -/
lemma classify (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n : ℕ) (hn : 0 < n) (h : sigma 1 (sigma 1 n) = 3 * sigma 1 n) :
    sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160 := by
  obtain ⟨a, u, hu, hn'⟩ := Nat.exists_eq_two_pow_mul_odd (sigma_pos 1 n hn.ne').ne'
  rw [hn'] at h ⊢
  by_cases h0 : a = 0
  · subst a
    rw [pow_zero, one_mul] at h hn'
    obtain ⟨b,x,hx,hb,eq⟩ := odd_preimage hn (hn'.symm ▸ hu)
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq u).mp
      (square_odd hu (h.symm ▸ (show Odd (3 * u) from (by decide : Odd 3).mul hu)))
    rw [eq, hy] at hn'
    rw [hy] at h hu
    exact (h2 b x y hb hx (hu.of_dvd_nat (dvd_pow_self y (by decide : (2 : ℕ) ≠ 0))) hn' h).elim
  by_cases hne : a = 1
  · subst a
    rw [isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left 1),
      sigma_pow_two] at h
    exact (h1 u hu (by norm_num at h; omega)).elim
  by_cases he : Even a
  · have hcop : (2^(a+1)-1).Coprime 3 := by
      rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
        mersenne_three, if_pos he]
      decide
    obtain ⟨t,-,ht,eq,hs⟩ := normalize_even (g := 1) hu (one_mul _) (one_mul _) hcop h
    rw [eq] at hn' ⊢
    rcases h3 a t (by omega) he ht hs ⟨n, hn'⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · have hmul : 3*((2^(a+1)-1)/3) = 2^(a+1)-1 :=
      Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr (by rw [mersenne_three, if_neg he]))
    obtain ⟨t,-,ht,eq,hs⟩ := normalize_even (c := 1) hu hmul (mul_one _) (Nat.coprime_one_right _) h
    rw [eq] at hn' ⊢
    rw [one_mul] at hs
    rcases h4 a t (by rw [Nat.even_iff] at he; omega) (Nat.not_even_iff_odd.mp he) ht hs
      ⟨n, hn'⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

lemma known_shapes {a u : ℕ} (hu : Odd u)
    (hm : 2^a * u = 120 ∨ 2^a * u = 672 ∨ 2^a * u = 523776 ∨
      2^a * u = 459818240 ∨ 2^a * u = 1476304896 ∨ 2^a * u = 51001180160) :
    (a = 3 ∧ u = 15) ∨ (a = 5 ∧ u = 21) ∨ (a = 9 ∧ u = 1023) ∨
      (a = 8 ∧ u = 1796165) ∨ (a = 13 ∧ u = 180213) ∨ (a = 14 ∧ u = 3112865) := by
  have uniq (b v : ℕ) (hv : Odd v) (eq : 2^a * u = 2^b * v) : a = b ∧ u = v := by
    have ht := congrArg (fun m : ℕ => m.factorization 2) eq
    rw [after_power Nat.prime_two hu.pos hu.coprime_two_left,
        after_power Nat.prime_two hv.pos hv.coprime_two_left] at ht
    simp only [if_true] at ht
    subst b
    exact ⟨rfl, Nat.mul_left_cancel (by positivity) eq⟩
  rcases hm with h|h|h|h|h|h
  · exact Or.inl (uniq 3 15 (by decide) h)
  · exact Or.inr (Or.inl (uniq 5 21 (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (uniq 9 1023 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (uniq 8 1796165 (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (uniq 13 180213 (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (uniq 14 3112865 (by decide) h)))))

/-- Restore the cancelled factors to get an attainable triperfect value. -/
lemma restore {a t d g c : ℕ} (ht : Odd t)
    (hd : g * d = 2^(a+1)-1) (hc : g*c = 3)
    (h : sigma 1 (d*t) = c * 2^a * t) :
    Odd (d*t) ∧ sigma 1 (2^a * (d*t)) = 3 * (2^a * (d*t)) := by
  have hod : Odd d := (mersenne_odd a).of_dvd_nat ⟨g, by rw [mul_comm, hd]⟩
  have hu := hod.mul ht
  refine ⟨hu, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left a),
    sigma_pow_two, ← hd, h, ← hc]
  ring

/-- Each residual problem is necessary as well as jointly sufficient. -/
lemma necessary (no_extra : ∀ n : ℕ, 0 < n → sigma 1 (sigma 1 n) = 3 * sigma 1 n →
      sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  have apply_to {n m : ℕ} (hn : sigma 1 n = m) (hp : 0 < m) (hm : sigma 1 m = 3 * m) :
      m = 120 ∨ m = 672 ∨ m = 523776 ∨
      m = 459818240 ∨ m = 1476304896 ∨ m = 51001180160 := by
    have h := no_extra n (sigma_pos_iff.mp (hn.symm ▸ hp)) (by rw [hn, hm])
    rwa [hn] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu h
    have he : sigma 1 (2^1 * u) = 3 * (2^1 * u) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left 1),
        sigma_pow_two, h]
      norm_num
    have hh := known_shapes (a := 1) hu (apply_to h (by have := hu.pos; positivity) he)
    omega
  · intro b x y hb hx hy h he
    have hh := apply_to h (pow_pos hy.pos _) he
    have hodd := hy.pow (n := 2)
    rw [Nat.odd_iff] at hodd
    omega
  · intro a t ha he ht d h hn
    obtain ⟨n, hn⟩ := hn
    obtain ⟨hu, hσ⟩ := restore (a := a) (d := d) (g := 1) (c := 3) ht (one_mul _) (one_mul _) h
    have hh := known_shapes (a := a) hu (apply_to hn (Nat.mul_pos (by positivity) hu.pos) hσ)
    rw [Nat.even_iff] at he
    dsimp [d] at hh
    rcases hh with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
      norm_num at h ⊢ <;> omega
  · intro a t ha ho ht d h hn
    obtain ⟨n, hn⟩ := hn
    have hmul : 3 * d = 2^(a+1)-1 := Nat.mul_div_cancel'
      (Nat.dvd_iff_mod_eq_zero.mpr (by rw [mersenne_three, if_neg (Nat.not_even_iff_odd.mpr ho)]))
    obtain ⟨hu, hσ⟩ := restore (c := 1) ht hmul (mul_one _) (by simpa using h)
    have hh := known_shapes (a := a) hu (apply_to hn (Nat.mul_pos (by positivity) hu.pos) hσ)
    rw [Nat.odd_iff] at ho
    dsimp [d] at hh
    rcases hh with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
      norm_num at h ⊢ <;> omega

lemma join_fibres (m a b : ℕ) (P : ℕ → Prop) (hne : ¬ P m)
    (h : {n : ℕ | sigma 1 n = m}.Finite ∧ {n : ℕ | sigma 1 n = m}.ncard = a)
    (h' : {n : ℕ | P (sigma 1 n)}.Finite ∧ {n : ℕ | P (sigma 1 n)}.ncard = b) :
    {n : ℕ | sigma 1 n = m ∨ P (sigma 1 n)}.Finite ∧
      {n : ℕ | sigma 1 n = m ∨ P (sigma 1 n)}.ncard = a+b := by
  have hd : Disjoint {n : ℕ | sigma 1 n = m} {n : ℕ | P (sigma 1 n)} :=
    Set.disjoint_left.mpr (fun n (he : sigma 1 n = m) (hp : P (sigma 1 n)) =>
      hne (he ▸ hp))
  exact ⟨h.1.union h'.1, (Set.ncard_union_eq hd h.1 h'.1).trans (congrArg₂ (· + ·) h.2 h'.2)⟩

/-- The six inverse images are disjoint and their union has size 756. -/
lemma count_six :
    {n : ℕ | sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160}.Finite ∧
    {n : ℕ | sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160}.ncard = 756 := by
  refine join_fibres 120 4 752 (fun z => z = 672 ∨ z = 523776 ∨
    z = 459818240 ∨ z = 1476304896 ∨ z = 51001180160) (by decide) fibre_120 ?_
  refine join_fibres 672 8 744 (fun z => z = 523776 ∨
    z = 459818240 ∨ z = 1476304896 ∨ z = 51001180160) (by decide) fibre_672 ?_
  refine join_fibres 523776 35 709 (fun z => z = 459818240 ∨ z = 1476304896 ∨ z = 51001180160) (by decide) fibre_523776 ?_
  refine join_fibres 459818240 73 636 (fun z => z = 1476304896 ∨ z = 51001180160) (by decide) fibre_459818240 ?_
  refine join_fibres 1476304896 49 587 (fun z => z = 51001180160) (by decide) fibre_1476304896 ?_
  exact fibre_51001180160

/-- The open assertion is *equivalent* to exclusion of additional
triperfect values attained by the divisor sum. -/
lemma no_extra_iff
    (table : {n : ℕ | sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160}.Finite ∧
      {n : ℕ | sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160}.ncard = 756)
    (trip : ∀ m : ℕ, (m = 120 ∨ m = 672 ∨ m = 523776 ∨
      m = 459818240 ∨ m = 1476304896 ∨ m = 51001180160) → sigma 1 m = 3 * m) :
    (OMA.S_oeis_a326181_c2.terms.Finite ∧ OMA.S_oeis_a326181_c2.terms.ncard = 756) ↔
    (∀ n : ℕ, 0 < n → sigma 1 (sigma 1 n) = 3 * sigma 1 n → sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160) := by
  let A := {n : ℕ | sigma 1 n = 120 ∨ sigma 1 n = 672 ∨ sigma 1 n = 523776 ∨
      sigma 1 n = 459818240 ∨ sigma 1 n = 1476304896 ∨ sigma 1 n = 51001180160}
  have sub : A ⊆ OMA.S_oeis_a326181_c2.terms := by
    intro n h
    refine ⟨sigma_pos_iff.mp (show 0 < sigma 1 n from ?_), trip _ h⟩
    dsimp [A] at h
    omega
  constructor
  · rintro ⟨hf, hc⟩ n hn h
    have eq := Set.eq_of_subset_of_ncard_le sub (hc.trans table.2.symm).le hf
    exact (Set.ext_iff.mp eq n).mpr ⟨hn,h⟩
  · intro h
    have eq : OMA.S_oeis_a326181_c2.terms = A :=
      Set.Subset.antisymm (fun n hn => h n hn.1 hn.2) sub
    rw [eq]
    exact table

/-- Exact characterization, including the converse. -/
lemma criterion :
    (OMA.S_oeis_a326181_c2.terms.Finite ∧ OMA.S_oeis_a326181_c2.terms.ncard = 756) ↔
      H1 ∧ H2 ∧ H3 ∧ H4 := by
  have htrip (m : ℕ) (hm : m = 120 ∨ m = 672 ∨ m = 523776 ∨
      m = 459818240 ∨ m = 1476304896 ∨ m = 51001180160) :
      sigma 1 m = 3 * m := by
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (target_120).2
    · exact (target_672).2
    · exact (target_523776).2
    · exact (target_459818240).2
    · exact (target_1476304896).2
    · exact (target_51001180160).2
  rw [no_extra_iff count_six htrip]
  exact ⟨necessary, fun ⟨h1,h2,h3,h4⟩ => classify h1 h2 h3 h4⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a326181_c2.main := by
  exact fun h1 h2 h3 h4 => criterion.mpr ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a326181_c2_R1
