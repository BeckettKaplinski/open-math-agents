import OMAStatements.S_oeis_a338570

-- Reduction oeis-a338570.R1 of A338570: Primes p such that q*r mod p is prime, where q is the prime preceding p and r is the prime following p.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338570_R1

open ArithmeticFunction Finset

-- Take four shifts p, p - a, p + b, p - ab, all free of prime factors up to t.
-- Each lies in (1, t³], so minus the Liouville function distinguishes primes
-- from products of two primes. At this stage a and b are unrestricted offsets
-- in a short interval. We have imposed no condition on the intervening numbers.
-- The first estimate asks for positive bias in the sum of the four signs.
def H1 : Prop :=
  ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
    let X := t ^ 3
    let L := Nat.log 2 X
    let W : ℤ := ↑(L ^ 3 * Nat.sqrt (Nat.sqrt L))
    let A := Icc 2 (2 * Nat.sqrt L)
    let S := ((Ioc (X / 2) X) ×ˢ A ×ˢ A).filter fun y =>
      let (p, a, b) := y
      p + b ≤ X ∧ a * b + 1 < p ∧
      t < p.minFac ∧ t < (p - a).minFac ∧ t < (p + b).minFac ∧ t < (p - a * b).minFac
    96 * (X : ℤ) < W * (∑ y ∈ S,
      let (p, a, b) := y
      (-(liouville p + liouville (p - a) + liouville (p + b) + liouville (p - a * b))))

-- A one-sided bound on the sum of the four triple correlations suffices.
def H2 : Prop :=
  ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    let X := t ^ 3
    let L := Nat.log 2 X
    let W : ℤ := ↑(L ^ 3 * Nat.sqrt (Nat.sqrt L))
    let A := Icc 2 (2 * Nat.sqrt L)
    let S := ((Ioc (X / 2) X) ×ˢ A ×ˢ A).filter fun y =>
      let (p, a, b) := y
      p + b ≤ X ∧ a * b + 1 < p ∧
      t < p.minFac ∧ t < (p - a).minFac ∧ t < (p + b).minFac ∧ t < (p - a * b).minFac
    (-16) * (X : ℤ) ≤ W * (∑ y ∈ S,
      let (p, a, b) := y
      let u := liouville p
      let v := liouville (p - a)
      let w := liouville (p + b)
      let z := liouville (p - a * b)
      (-(u * v * w + u * v * z + u * w * z + v * w * z)))

-- Upper bound for five distinct shifts. Only n itself may be composite.
-- For fixed a, b, c the shifts from n are 0, ab-a, ab, ab+b and ab-a+c.
-- The number of choices of the offsets grows at most as (log X)^(3/2).
def H3 : Prop :=
  ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    let X := t ^ 3
    let L := Nat.log 2 X
    let W : ℤ := ↑(L ^ 3 * Nat.sqrt (Nat.sqrt L))
    let h := 2 * Nat.sqrt L
    let A := Icc 2 h
    let T := (Ioc (X / 2 - h * h) X ×ˢ A ×ˢ A ×ˢ Ioo 0 (h + h)).filter fun y =>
      let (n, a, b, c) := y
      c < a + b ∧ c ≠ a ∧ t < n.minFac ∧
      (n + a * b - a).Prime ∧ (n + a * b).Prime ∧ (n + a * b + b).Prime ∧ (n + a * b - a + c).Prime
    W * ↑T.card ≤ 10 * (X : ℤ)

-- The small-product identity also appears in the OEIS comments and in
-- @jwiedeman's board note 891532. We use it only inside the selected blocks.
lemma gap_remainder (q p r : ℕ) (hq : q < p) (hr : p < r)
    (h : (p - q) * (r - p) < p) : q * r % p = p - (p - q) * (r - p) := by
  have ha := Nat.sub_pos_of_lt hq
  have hb := Nat.sub_pos_of_lt hr
  have hid : q * r + (p - q) * (r - p) = p * (q + (r - p)) := by
    calc
      _ = q * (p + (r - p)) + (p - q) * (r - p) := by rw [Nat.add_sub_of_le hr.le]
      _ = p * q + (q + (p - q)) * (r - p) := by ring
      _ = _ := by rw [Nat.add_sub_of_le hq.le, Nat.mul_add]
  have hmul : p * (q + (r - p)) = p + p * (q + (r - p) - 1) := by
    calc
      _ = p * ((q + (r - p) - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q + (r - p))]
      _ = _ := by ring
  have he : q * r = p - (p - q) * (r - p) + p * (q + (r - p) - 1) := by omega
  have hp := Nat.mul_pos ha hb
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma rough_composite (m t : ℕ) (hm : 1 < m) (hlt : m ≤ t ^ 3)
    (hs : ∀ d : ℕ, d.Prime → d ∣ m → t < d) (hc : ¬m.Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ t < u ∧ u ≤ v ∧ m = u * v := by
  have hu := Nat.minFac_prime (show m ≠ 1 by omega)
  have ht := hs _ hu (Nat.minFac_dvd _)
  have hv := Nat.minFac_le_div (by omega : 0 < m) hc
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  refine ⟨m.minFac, m / m.minFac, hu, ?_, ht, hv, he.symm⟩
  by_contra hv'
  have hu2 := hu.two_le
  have hv2 : 1 < m / m.minFac := by omega
  have hd := Nat.minFac_prime (by omega : m / m.minFac ≠ 1)
  have hdvd : (m / m.minFac).minFac ∣ m := by
    exact dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))
  have hh := hs _ hd hdvd
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m / m.minFac) hv'
  have ht2 := Nat.pow_le_pow_left (Nat.succ_le_iff.mpr hh) 2
  have h3 : (t + 1) ^ 3 ≤ m := by
    calc
      _ = (t + 1) * (t + 1) ^ 2 := by ring
      _ ≤ m.minFac * (m / m.minFac) := Nat.mul_le_mul ht (ht2.trans hsq)
      _ = _ := he
  nlinarith

lemma adjacent_index (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (h : x < y)
    (hgap : ∀ z : ℕ, x < z → z < y → ¬z.Prime) :
    Nat.count Nat.Prime x + 1 = Nat.count Nat.Prime y := by
  have hstrict : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hx' := Nat.nth_count hx
  have hy' := Nat.nth_count hy
  have hxy : Nat.count Nat.Prime x < Nat.count Nat.Prime y :=
    hstrict.lt_iff_lt.mp (by rwa [hx', hy'])
  by_contra hne
  have hv : Nat.count Nat.Prime x + 1 < Nat.count Nat.Prime y := by omega
  apply hgap (Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1))
  · have hl := hstrict (Nat.lt_succ_self (Nat.count Nat.Prime x))
    rwa [hx'] at hl
  · have hr := hstrict hv
    rwa [hy'] at hr
  · exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

lemma qualifying_center (q p r : ℕ) (hq : q.Prime) (hp : p.Prime) (hr : r.Prime)
    (hqp : q < p) (hpr : p < r)
    (hgap : ∀ z : ℕ, q < z → z < r → z ≠ p → ¬z.Prime)
    (hprime : (p - (p - q) * (r - p)).Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ p = Nat.nth Nat.Prime k ∧
      ((Nat.nth Nat.Prime (k - 1) * Nat.nth Nat.Prime (k + 1)) % p).Prime := by
  have hleft := adjacent_index q p hq hp hqp
    (fun z h1 h2 => hgap z h1 (h2.trans hpr) h2.ne)
  have hright := adjacent_index p r hp hr hpr
    (fun z h1 h2 => hgap z (hqp.trans h1) h2 h1.ne')
  have hsub : Nat.count Nat.Prime p - 1 = Nat.count Nat.Prime q := by omega
  refine ⟨Nat.count Nat.Prime p, by omega, (Nat.nth_count hp).symm, ?_⟩
  have hpos := hprime.pos
  rwa [hsub, hright, Nat.nth_count hq, Nat.nth_count hr,
    gap_remainder q p r hqp hpr (by omega)]

lemma prime_liouville (p : ℕ) (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

lemma rough_parity (t m : ℕ) (hm : 1 < m) (hle : m ≤ t ^ 3) (hs : t < m.minFac) :
    (liouville m = -1 ∧ m.Prime) ∨ liouville m = 1 := by
  by_cases hp : m.Prime
  · exact Or.inl ⟨prime_liouville _ hp, hp⟩
  have hdiv (d : ℕ) (hd : d.Prime) (hdm : d ∣ m) : t < d :=
    hs.trans_le (Nat.minFac_le_of_dvd hd.two_le hdm)
  obtain ⟨u, v, hu, hv, _, _, he⟩ := rough_composite m t hm hle hdiv hp
  right
  rw [he, liouville_apply_mul, prime_liouville _ hu, prime_liouville _ hv]
  norm_num

-- Mixed patterns cancel exactly. Four primes contribute 8 and four
-- semiprimes contribute -8, even when some factors are repeated.
lemma parity_sum (a b c d : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (hc : c = -1 ∨ c = 1) (hd : d = -1 ∨ d = 1) :
    -(a + b + c + d) + -(a * b * c + a * b * d + a * c * d + b * c * d) =
    (if a = -1 ∧ b = -1 ∧ c = -1 ∧ d = -1 then 8 else 0) -
    (if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 then 8 else 0) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

lemma block_contribution (t p a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : p + b ≤ t ^ 3) (hl : a * b + 1 < p)
    (hs₁ : t < p.minFac) (hs₂ : t < (p - a).minFac)
    (hs₃ : t < (p + b).minFac) (hs₄ : t < (p - a * b).minFac)
    (hno : ¬ ∃ k : ℕ, 1 ≤ k ∧ p = Nat.nth Nat.Prime k ∧
      ((Nat.nth Nat.Prime (k - 1) * Nat.nth Nat.Prime (k + 1)) % p).Prime) :
    let u := liouville p
    let v := liouville (p - a)
    let w := liouville (p + b)
    let z := liouville (p - a * b)
    (-(u + v + w + z)) + (-(u * v * w + u * v * z + u * w * z + v * w * z)) ≤
      if p.Prime ∧ (p - a).Prime ∧ (p + b).Prime ∧
        ∃ i ∈ Ioo (p - a) (p + b), i ≠ p ∧ i.Prime then 8 else 0 := by
  have hab : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  have h₁ := rough_parity t p (by omega) (by omega) hs₁
  have h₂ := rough_parity t (p - a) (by omega) (by omega) hs₂
  have h₃ := rough_parity t (p + b) (by omega) hr hs₃
  have h₄ := rough_parity t (p - a * b) (by omega) (by omega) hs₄
  dsimp only
  rw [parity_sum _ _ _ _ (h₁.imp_left And.left) (h₂.imp_left And.left)
    (h₃.imp_left And.left) (h₄.imp_left And.left)]
  split
  · rename_i hi
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hi
    have hp := (h₁.resolve_right (by omega)).2
    have hq := (h₂.resolve_right (by omega)).2
    have hr' := (h₃.resolve_right (by omega)).2
    have hm := (h₄.resolve_right (by omega)).2
    have hex : ∃ i ∈ Ioo (p - a) (p + b), i ≠ p ∧ i.Prime := by
      by_contra h
      apply hno
      apply qualifying_center (p - a) p (p + b) hq hp hr' (by omega) (by omega)
      · exact fun i h1 h2 h3 h4 => h ⟨i, mem_Ioo.mpr ⟨h1, h2⟩, h3, h4⟩
      · rwa [show p - (p - a) = a by omega, show p + b - p = b by omega]
    have hit : p.Prime ∧ (p - a).Prime ∧ (p + b).Prime ∧
        ∃ i ∈ Ioo (p - a) (p + b), i ≠ p ∧ i.Prime := ⟨hp, hq, hr', hex⟩
    rw [if_pos hit]
    split <;> omega
  · split_ifs <;> omega

-- Charge each extra prime i to n = p - ab and c = i - (p - a).
-- Forgetting c covers all affected triples, even with several choices of i.
lemma count_extra (t : ℕ) :
    let X := t ^ 3
    let L := Nat.log 2 X
    let h := 2 * Nat.sqrt L
    let A := Icc 2 h
    let T := (Ioc (X / 2 - h * h) X ×ˢ A ×ˢ A ×ˢ Ioo 0 (h + h)).filter fun y =>
      let (n, a, b, c) := y
      c < a + b ∧ c ≠ a ∧ t < n.minFac ∧
      (n + a * b - a).Prime ∧ (n + a * b).Prime ∧ (n + a * b + b).Prime ∧ (n + a * b - a + c).Prime
    let S := ((Ioc (X / 2) X) ×ˢ A ×ˢ A).filter fun y =>
      let (p, a, b) := y
      p + b ≤ X ∧ a * b + 1 < p ∧
      t < p.minFac ∧ t < (p - a).minFac ∧ t < (p + b).minFac ∧ t < (p - a * b).minFac
    (S.filter fun y =>
      let (p, a, b) := y
      p.Prime ∧ (p - a).Prime ∧ (p + b).Prime ∧
      ∃ z ∈ Ioo (p - a) (p + b), z ≠ p ∧ z.Prime).card ≤ T.card := by
  intro X L h A T S
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun (n, a, b, _) => (n + a * b, a, b)
  apply le_trans (b := (T.image f).card) _ card_image_le
  apply card_le_card
  rintro ⟨p, a, b⟩ hy
  simp only [S, A, mem_filter, mem_product, mem_Ioc, mem_Icc, mem_Ioo] at hy
  obtain ⟨⟨⟨⟨hpL, hpU⟩, ⟨ha, ha'⟩, hb, hb'⟩, _, hab, _, _, _, hs⟩,
    hp, hq, hr, i, ⟨hil, hir⟩, hne, hi⟩ := hy
  have hsmall := Nat.mul_le_mul ha' hb'
  have ha₀ : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  have he : p - a * b + a * b = p := by omega
  have he' : p - a + (i - (p - a)) = i := by omega
  refine mem_image.mpr ⟨(p - a * b, a, b, i - (p - a)), ?_, ?_⟩
  · simp only [T, A, mem_filter, mem_product, mem_Ioc, mem_Icc, mem_Ioo, he, he']
    exact ⟨⟨⟨by omega, by omega⟩, ⟨ha, ha'⟩, ⟨hb, hb'⟩, by omega, by omega⟩,
      by omega, by omega, hs, hq, hp, hr, hi⟩
  · simp only [f, he]

-- The strict surplus 96 - 16 covers a loss of at most 8 times 10.
lemma weighted_cover {α : Type} {s : Finset α} {f g : α → ℤ}
    {bad : α → Prop} [DecidablePred bad] {X W : ℤ} (hW : 0 ≤ W)
    (h₁ : 96 * X < W * (∑ y ∈ s, f y))
    (h₂ : (-16) * X ≤ W * (∑ y ∈ s, g y))
    (h₃ : W * ↑(s.filter bad).card ≤ 10 * X) :
    ∃ y ∈ s, (if bad y then 8 else 0) < f y + g y := by
  by_contra! h
  have hc : (∑ y ∈ s, f y) + (∑ y ∈ s, g y) ≤ 8 * ((s.filter bad).card : ℤ) := by
    rw [← sum_add_distrib]
    apply (sum_le_sum h).trans
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hw := mul_le_mul_of_nonneg_left hc hW
  rw [mul_add, mul_left_comm W 8] at hw
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a338570.main := by
  intro h₁ h₂ h₃
  obtain ⟨N₂, h₂⟩ := h₂
  obtain ⟨N₃, h₃⟩ := h₃
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, hs⟩ := h₁ (N₂ + N₃ + 2 * B)
  have hu := h₂ t (by omega)
  have hv := h₃ t (by omega)
  have hW : 0 ≤ (↑((Nat.log 2 (t ^ 3)) ^ 3 * Nat.sqrt (Nat.sqrt (Nat.log 2 (t ^ 3)))) : ℤ) :=
    Int.natCast_nonneg _
  have he := (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (count_extra t)) hW).trans hv
  obtain ⟨⟨p, a, b⟩, hy, hw⟩ := weighted_cover hW hs hu he
  simp only [mem_filter, mem_product, mem_Ioc, mem_Icc] at hy
  obtain ⟨⟨⟨hlo, _⟩, ⟨ha, _⟩, hb, _⟩, hr, hl, hs₁, hs₂, hs₃, hs₄⟩ := hy
  have ht3 : t ≤ t ^ 3 := Nat.le_self_pow (by decide) t
  refine ⟨p, ?_, by omega⟩
  by_contra hn
  exact hw.not_ge (block_contribution t p a b ha hb hr hl hs₁ hs₂ hs₃ hs₄ hn)

end OMA.R_oeis_a338570_R1
