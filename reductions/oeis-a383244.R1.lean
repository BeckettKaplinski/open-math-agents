import OMAStatements.S_oeis_a383244

-- Reduction oeis-a383244.R1 of A383244: Primes of the form p(k)*p(k+1)*(p(k+1) - p(k)) + 1 sorted by increasing k.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a383244_R1

-- The sample includes all prime pairs p, p + h in short shifts from a dyadic block.
-- Write F = p(p + h)h + 1. R keeps pairs for which F has no prime factor up to
-- its fourth root. A uses the stronger cube-root cutoff. We show that every
-- composite in A contributes at least two prime moduli to the count in H2.
-- An intervening prime costs one unit in H3. The constants leave a strict surplus.

-- Survival from the fourth-root cutoff to the cube-root cutoff on arbitrarily late blocks.
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
  let X := 2 ^ k
  let P := (((Finset.Ioc X (2 * X)).filter Nat.Prime) ×ˢ
    (Finset.Icc 1 (2 * k.sqrt))).filter fun z => (z.1 + z.2).Prime
  let F := fun z : ℕ × ℕ => z.1 * (z.1 + z.2) * z.2 + 1
  let R := P.filter fun z => F z < (F z).minFac ^ 4
  let A := R.filter fun z => F z < (F z).minFac ^ 3
  5 * R.card < 8 * A.card

-- Upper bound on the number of hits in quadratic residue classes, summed over prime moduli.
def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  let X := 2 ^ k
  let P := (((Finset.Ioc X (2 * X)).filter Nat.Prime) ×ˢ
    (Finset.Icc 1 (2 * k.sqrt))).filter fun z => (z.1 + z.2).Prime
  let F := fun z : ℕ × ℕ => z.1 * (z.1 + z.2) * z.2 + 1
  let R := P.filter fun z => F z < (F z).minFac ^ 4
  let D := fun z : ℕ × ℕ =>
    ((Finset.range (F z)).filter fun d =>
      d.Prime ∧ F z < d ^ 3 ∧ d ^ 3 < (F z) ^ 2 ∧
      (z.2 * (z.1 + (z.1 + z.2))) ^ 2 + 4 * z.2 ≡ z.2 ^ 4 [MOD d]).card
  12 * (∑ z ∈ R, D z) ≤ 11 * R.card

-- Short prime triples, with every intervening prime counted.
def H3 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  let X := 2 ^ k
  let P := (((Finset.Ioc X (2 * X)).filter Nat.Prime) ×ˢ
    (Finset.Icc 1 (2 * k.sqrt))).filter fun z => (z.1 + z.2).Prime
  let F := fun z : ℕ × ℕ => z.1 * (z.1 + z.2) * z.2 + 1
  let R := P.filter fun z => F z < (F z).minFac ^ 4
  let T := fun z : ℕ × ℕ =>
    ((Finset.Ioo z.1 (z.1 + z.2)).filter Nat.Prime).card
  6 * (∑ z ∈ R, T z) ≤ R.card

lemma gap_lower (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    q < p * q * (q - p) + 1 := by
  have hd : 0 < q - p := Nat.sub_pos_of_lt hpq
  have h : q ≤ p * q := Nat.le_mul_of_pos_left q hp
  exact Nat.lt_succ_of_le (h.trans (Nat.le_mul_of_pos_right _ hd))

-- A composite surviving the cube-root sieve has just two prime factors, with multiplicity.
lemma rough_composite {n : ℕ} (hn : 1 < n) (hs : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a * b = n ∧ n < a ^ 3 := by
  have hp := Nat.minFac_prime (ne_of_gt hn)
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hab : n.minFac ≤ n / n.minFac := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hc
  refine ⟨n.minFac, n / n.minFac, hp, ?_, hab, he, hs⟩
  have hb : 2 ≤ n / n.minFac := hp.two_le.trans hab
  by_contra hbc
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n / n.minFac) hbc
  have hd : (n / n.minFac).minFac ∣ n := by
    exact dvd_trans (Nat.minFac_dvd _) ⟨n.minFac, by rw [mul_comm, he]⟩
  have hm := Nat.minFac_le_of_dvd (Nat.minFac_prime (show n / n.minFac ≠ 1 by omega)).two_le hd
  have hk := (Nat.pow_le_pow_left hm 2).trans hsq
  apply hs.not_ge
  calc
    _ = n.minFac * n.minFac ^ 2 := by ring
    _ ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_left _ hk
    _ = _ := he

lemma index_of_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hgap : ¬ ∃ r : ℕ, p < r ∧ r < q ∧ r.Prime) :
    ∃ j, Nat.nth Nat.Prime j = p ∧ Nat.nth Nat.Prime (j + 1) = q := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨Nat.count Nat.Prime p, Nat.nth_count hp, ?_⟩
  have hlt : Nat.count Nat.Prime p < Nat.count Nat.Prime q := by
    apply hm.lt_iff_lt.mp
    rw [Nat.nth_count hp, Nat.nth_count hq]
    exact hpq
  have hle := hm.monotone (Nat.succ_le_iff.mpr hlt)
  rw [Nat.nth_count hq] at hle
  refine hle.eq_or_lt.resolve_right (fun h => hgap ⟨_, ?_, h, Nat.prime_nth_prime _⟩)
  have hx := hm (Nat.lt_succ_self (Nat.count Nat.Prime p))
  rwa [Nat.nth_count hp] at hx

lemma discr_id (p h : ℕ) :
    (h * (p + (p + h))) ^ 2 + 4 * h =
      h ^ 4 + 4 * h * (p * (p + h) * h + 1) := by ring

-- If F were a square, its square root minus and plus one would differ by two.
-- If p and p + h divide opposite factors, their cofactors i and j satisfy i * j = h.
-- The short gap forces i = j, which would give j cubed equal to two.
lemma opposite_factors {p h x y : ℕ} (hh : 0 < h) (hs : h ^ 2 + 2 < p)
    (he : x * y = p * (p + h) * h) (hx : p ∣ x) (hy : p + h ∣ y)
    (hxy : x + 2 = y ∨ y + 2 = x) : False := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hp : 0 < p := by omega
  have hij : i * j = h := by
    apply Nat.mul_left_cancel (show 0 < p * (p + h) by positivity)
    rw [← he]
    ring
  have hi : i ≠ 0 := fun e => by simp [e] at hij; omega
  have hj : j ≤ h := hij ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi)
  have hsmall : h * j + 2 < p := by
    rw [pow_two] at hs
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left h hj) 2) hs
  rw [add_mul] at hxy
  have hsame : i = j := by
    rcases lt_trichotomy i j with hij' | e | hji'
    · have ha := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hij')
      rw [Nat.mul_succ] at ha
      omega
    · exact e
    · have ha := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hji')
      rw [Nat.mul_succ] at ha
      omega
  subst i
  have htwo : h * j = 2 := by omega
  have hc : j ^ 3 = 2 := by rw [show j ^ 3 = (j * j) * j by ring, hij, htwo]
  rcases le_or_gt j 1 with hj' | hj'
  · have := Nat.pow_le_pow_left hj' 3
    omega
  · have := Nat.pow_le_pow_left (show 2 ≤ j by omega) 3
    omega

-- If both primes divide one factor then the other factor is at most h.
lemma same_factor {p h x y : ℕ} (hp : p.Prime) (hq : (p + h).Prime) (hh : 0 < h)
    (he : x * y = p * (p + h) * h) (hx : p ∣ x) (hx' : p + h ∣ x) (hy : h < y) : False := by
  obtain ⟨i, rfl⟩ := hx
  have ht := hp.pos
  have hd := (hq.dvd_mul.mp hx').resolve_left (fun h => by
    have := Nat.le_of_dvd ht h
    omega)
  obtain ⟨j, rfl⟩ := hd
  have he' : j * y = h := by
    apply Nat.mul_left_cancel (show 0 < p * (p + h) by positivity)
    rw [← he]
    ring
  have hj : j ≠ 0 := fun e => by simp [e] at he'; omega
  have := Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero hj)
  omega

lemma nonsquare_short_pair {p h a : ℕ} (hp : p.Prime) (hq : (p + h).Prime)
    (hh : 0 < h) (hs : h ^ 2 + 2 < p) :
    a * a ≠ p * (p + h) * h + 1 := by
  intro ha
  obtain _ | x := a
  · simp at ha
  have he : x * (x + 2) = p * (p + h) * h := by nlinarith only [ha]
  have hx : h < x := by
    by_contra! he'
    have hpq : h + 2 < p * (p + h) := by
      have hle := Nat.le_mul_of_pos_left (p + h) hp.pos
      omega
    have hle := Nat.mul_le_mul he' (Nat.add_le_add_right he' 2)
    rw [he, mul_comm h (h + 2)] at hle
    exact (Nat.mul_lt_mul_of_pos_right hpq hh).not_ge hle
  have hpx : p ∣ x * (x + 2) := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hqx : p + h ∣ x * (x + 2) := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rcases hp.dvd_mul.mp hpx with h₁ | h₁ <;> rcases hq.dvd_mul.mp hqx with h₂ | h₂
  · exact same_factor hp hq hh he h₁ h₂ (by omega)
  · exact opposite_factors hh hs he h₁ h₂ (.inl rfl)
  · exact opposite_factors hh hs ((mul_comm _ _).trans he) h₁ h₂ (.inr rfl)
  · exact same_factor hp hq hh ((mul_comm _ _).trans he) h₁ h₂ hx

lemma in_central_band {a b n : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a * b = n) (hs : n < b ^ 3) : a < n ∧ a ^ 3 < n ^ 2 := by
  have h₁ : a < n := by
    rw [← hab]
    simpa using Nat.mul_lt_mul_of_pos_left hb.one_lt ha.pos
  have h₂ : a < b ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rwa [hab, ← pow_succ]
  refine ⟨h₁, ?_⟩
  rw [← hab, mul_pow, pow_succ a 2]
  exact Nat.mul_lt_mul_of_pos_left h₂ (pow_pos ha.pos 2)

-- Both distinct factors are in the central band. Each yields a root of the
-- same quadratic congruence. Other pairs may also contribute to this upper bound.
lemma two_hits {p h : ℕ} (hp : p.Prime) (hq : (p + h).Prime)
    (hh : 0 < h) (hs : h ^ 2 + 2 < p)
    (hr : p * (p + h) * h + 1 < (p * (p + h) * h + 1).minFac ^ 3)
    (hc : ¬ (p * (p + h) * h + 1).Prime) :
    let n := p * (p + h) * h + 1
    2 ≤ ((Finset.range n).filter fun d =>
      d.Prime ∧ n < d ^ 3 ∧ d ^ 3 < n ^ 2 ∧
      (h * (p + (p + h))) ^ 2 + 4 * h ≡ h ^ 4 [MOD d]).card := by
  let n := p * (p + h) * h + 1
  have hpp := hp.pos
  have hn : 1 < n := Nat.succ_lt_succ (by positivity)
  obtain ⟨a, b, ha, hb, hle, hab, hna⟩ := rough_composite hn hr hc
  have hnb : n < b ^ 3 := lt_of_lt_of_le hna (Nat.pow_le_pow_left hle _)
  have hne : a ≠ b := by
    rintro rfl
    exact nonsquare_short_pair hp hq hh hs hab
  have hroot : ∀ d : ℕ, d ∣ n → (h * (p + (p + h))) ^ 2 + 4 * h ≡ h ^ 4 [MOD d] := by
    intro d hd
    rw [discr_id]
    have he := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (4 * h))
    simpa [n] using he.add_left (h ^ 4)
  have hba : b * a = n := (mul_comm _ _).trans hab
  have h₁ := in_central_band ha hb hab hnb
  have h₂ := in_central_band hb ha hba hna
  refine (Finset.card_pair hne).symm.le.trans (Finset.card_le_card ?_)
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₁.1, ha, hna, h₁.2, hroot _ ⟨_, hab.symm⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₂.1, hb, hnb, h₂.2, hroot _ ⟨_, hba.symm⟩⟩

lemma short_gap {k p h : ℕ} (hk : 5 ≤ k) (hp : 2 ^ k < p) (hh : h ≤ 2 * k.sqrt) :
    h ^ 2 + 2 < p := by
  have hb : 4 * k + 2 ≤ 2 ^ k := by
    clear hp hh
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      omega
  have hsq := Nat.pow_le_pow_left hh 2
  rw [mul_pow, pow_two k.sqrt] at hsq
  have := Nat.sqrt_le k
  omega

-- If every survivor has two hits or an intervening prime, 2A is at most D + 2T.
lemma select_pair {R : Finset (ℕ × ℕ)} {D T : ℕ × ℕ → ℕ}
    {S : ℕ × ℕ → Prop} [DecidablePred S]
    (hA : 5 * R.card < 8 * (R.filter S).card)
    (hD : 12 * (∑ z ∈ R, D z) ≤ 11 * R.card)
    (hT : 6 * (∑ z ∈ R, T z) ≤ R.card) :
    ∃ z ∈ R, S z ∧ D z < 2 ∧ T z = 0 := by
  by_contra! h
  have hle : 2 * (R.filter S).card ≤ (∑ z ∈ R, D z) + 2 * (∑ z ∈ R, T z) := by
    rw [Finset.card_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z hz
    by_cases hs : S z
    · rw [if_pos hs]
      specialize h z hz hs
      omega
    · rw [if_neg hs]
      omega
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a383244.main := by
  intro h1 h2 h3
  obtain ⟨K₂, h₂⟩ := h2
  obtain ⟨K₃, h₃⟩ := h3
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, ha⟩ := h1 (B + K₂ + K₃ + 5)
  have hd := h₂ k (by omega)
  have ht := h₃ k (by omega)
  let X := 2 ^ k
  let P := (((Finset.Ioc X (2 * X)).filter Nat.Prime) ×ˢ
    (Finset.Icc 1 (2 * k.sqrt))).filter fun z => (z.1 + z.2).Prime
  let F := fun z : ℕ × ℕ => z.1 * (z.1 + z.2) * z.2 + 1
  let R := P.filter fun z => F z < (F z).minFac ^ 4
  let D := fun z : ℕ × ℕ =>
    ((Finset.range (F z)).filter fun d =>
      d.Prime ∧ F z < d ^ 3 ∧ d ^ 3 < (F z) ^ 2 ∧
      (z.2 * (z.1 + (z.1 + z.2))) ^ 2 + 4 * z.2 ≡ z.2 ^ 4 [MOD d]).card
  let T := fun z : ℕ × ℕ =>
    ((Finset.Ioo z.1 (z.1 + z.2)).filter Nat.Prime).card
  obtain ⟨⟨p, h⟩, hz, hr, hD, hT⟩ :=
    select_pair (R := R) (D := D) (T := T)
      (S := fun z => F z < (F z).minFac ^ 3) ha hd ht
  have hpair := (Finset.mem_filter.mp hz).1
  obtain ⟨hp', hq⟩ := Finset.mem_filter.mp hpair
  obtain ⟨hx, hh'⟩ := Finset.mem_product.mp hp'
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hx
  have hpx : 2 ^ k < p := (Finset.mem_Ioc.mp hi).1
  have hh : 0 < h := (Finset.mem_Icc.mp hh').1
  have hs := short_gap (h := h) (by omega : 5 ≤ k) hpx (Finset.mem_Icc.mp hh').2
  have hn : (p * (p + h) * h + 1).Prime := by
    by_contra hc
    exact hD.not_ge (two_hits hp hq hh hs hr hc)
  have hempty : ¬ ∃ r : ℕ, p < r ∧ r < p + h ∧ r.Prime := by
    rintro ⟨r, hr₁, hr₂, hpr⟩
    have hpos : 0 < T (p, h) :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr₁, hr₂⟩, hpr⟩⟩
    exact hpos.ne' hT
  have hlt : p < p + h := by omega
  obtain ⟨j, hj, hj'⟩ := index_of_pair hp hq hlt hempty
  refine ⟨p * (p + h) * h + 1, ⟨hn, j, ?_⟩, ?_⟩
  · rw [hj, hj', Nat.add_sub_cancel_left]
  · have hbig := gap_lower p (p + h) hp.pos hlt
    rw [Nat.add_sub_cancel_left] at hbig
    have hk' : k < 2 ^ k := Nat.lt_two_pow_self
    omega

end OMA.R_oeis_a383244_R1
