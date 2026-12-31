import OMAStatements.S_oeis_a377288

-- Reduction oeis-a377288.R1 of A377288: Numbers k such that there are exactly two prime-powers between prime(k)+1 and prime(k+1)-1.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a377288_R1

open UniqueFactorizationMonoid

/- A restricted abc inequality and a gap estimate near higher powers
operate on different objects. The exponent 12 comes from the worst
mixed pair, a square and a cube. -/

private lemma rad_bound (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    radical (x*y) ≤ radical x * radical y :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos x) (Nat.radical_pos y)) radical_mul_dvd

private lemma base_size (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 3 ≤ a ∨ 3 ≤ b)
    (hxy : p^a < q^b) : (p*q)^6 ≤ (q^b)^5 := by
  have h (r k t : ℕ) (hr : r.Prime) (hd : r^k ≤ q^b) (he : 6 ≤ k*t) :
      r^6 ≤ (q^b)^t := by
    calc r^6 ≤ r^(k*t) := Nat.pow_le_pow_right hr.pos he
         _ = (r^k)^t := pow_mul _ _ _
         _ ≤ _ := Nat.pow_le_pow_left hd _
  rw [mul_pow]
  rcases hc with h3|h3
  · exact (Nat.mul_le_mul (h p a 2 hp hxy.le (by omega))
      (h q b 3 hq le_rfl (by omega))).trans_eq (pow_add (q^b) 2 3).symm
  · exact (Nat.mul_le_mul (h p a 3 hp hxy.le (by omega))
      (h q b 2 hq le_rfl (by omega))).trans_eq (pow_add (q^b) 3 2).symm

private lemma separation (K p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 3 ≤ a ∨ 3 ≤ b)
    (hxy : p^a < q^b)
    (habc : (q^b)^11 ≤ K * radical (p^a * q^b * (q^b-p^a))^12) :
    q^b ≤ K * (q^b-p^a)^12 := by
  let x := p^a
  let y := q^b
  let d := y-x
  have hx : 0 < x := pow_pos hp.pos _
  have hy : 0 < y := pow_pos hq.pos _
  have hd : 0 < d := Nat.sub_pos_of_lt hxy
  have hx' : radical x ≤ p := by
    unfold x
    rw [radical_pow p (by omega : a ≠ 0)]
    exact Nat.radical_le_self_iff.mpr hp.ne_zero
  have hy' : radical y ≤ q := by
    unfold y
    rw [radical_pow q (by omega : b ≠ 0)]
    exact Nat.radical_le_self_iff.mpr hq.ne_zero
  have hr : radical (x*y*d) ≤ p*q*d :=
    (rad_bound _ _ (Nat.mul_pos hx hy) hd).trans (Nat.mul_le_mul
      ((rad_bound _ _ hx hy).trans (Nat.mul_le_mul hx' hy')) (Nat.radical_le_self_iff.mpr hd.ne'))
  have hs : (p*q)^12 ≤ y^10 := by
    have h := Nat.pow_le_pow_left (base_size p q a b hp hq ha hb hc hxy) 2
    rw [← pow_mul, ← pow_mul] at h
    exact h
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hy 10)
  change y^10*y ≤ y^10*(K*d^12)
  calc
    y^10*y = y^11 := by ring
    _ ≤ K * radical (x*y*d)^12 := habc
    _ ≤ K * (p*q*d)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = K * ((p*q)^12*d^12) := by rw [mul_pow (p*q)]
    _ ≤ K * (y^10*d^12) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
    _ = _ := by ring

/-- Between sufficiently large distinct prime squares there is a prime. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → T ≤ p^2 → p^2 < q^2 →
    ∃ r : ℕ, r.Prime ∧ p^2 < r ∧ r < q^2

/-- Only at prime powers of exponent at least three, ask for a
bracketing pair of primes at distance little-o of the twelfth root. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ T : ℕ, ∀ p a : ℕ, p.Prime → 3 ≤ a → T ≤ p^a →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < p^a ∧ p^a < s ∧ K*(s-r)^12 < p^a

/-- The abc estimate with exponent 12/11, restricted to the case
where the smaller addend and the sum are composite prime powers. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ x y : ℕ, x < y → x.Coprime y →
    IsPrimePow x → IsPrimePow y → ¬ x.Prime → ¬ y.Prime →
    y^11 ≤ K * radical (x*y*(y-x))^12

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a377288.main := by
  rintro ⟨T,hsq⟩ hnear ⟨K,habc⟩
  obtain ⟨B,hbr⟩ := hnear K
  apply (Set.finite_Iio (T+B+1)).subset
  intro k hk
  change k < T+B+1
  by_contra! hlarge
  obtain ⟨hk1, hcnt⟩ := hk
  unfold OMA.S_oeis_a377288.count at hcnt
  let l := Nat.nth Nat.Prime (k-1)
  let u := Nat.nth Nat.Prime k
  have hl : k-1+2 ≤ l := Nat.add_two_le_nth_prime _
  have hu : k+2 ≤ u := Nat.add_two_le_nth_prime _
  have no (r : ℕ) (hr : r.Prime) (h : l < r) : u ≤ r := by
    by_contra! hlt
    apply h.not_ge
    apply Nat.le_nth_of_lt_nth_succ _ hr
    rw [Nat.sub_add_cancel hk1]
    exact hlt
  let S := (Finset.Icc (l+1) (u-1)).filter fun x => IsPrimePow x
  have hmany : 1 < S.card := by change S.card = 2 at hcnt; omega
  have ex : ∃ x ∈ S, ∃ y ∈ S, x < y := by
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,hx,y,hy,h⟩
    · exact ⟨y,hy,x,hx,h⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := ex
  obtain ⟨hx',hxp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy',hyp⟩ := Finset.mem_filter.mp hy
  rw [Finset.mem_Icc] at hx' hy'
  have nx : ¬ x.Prime := fun h => (show x < u by omega).not_ge (no x h (by omega))
  have ny : ¬ y.Prime := fun h => (show y < u by omega).not_ge (no y h (by omega))
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff x).mp hxp
  obtain ⟨q,b,hq,hb,rfl⟩ := (isPrimePow_nat_iff y).mp hyp
  have ha2 : 2 ≤ a := by
    by_contra! h
    exact nx (by rw [show a = 1 by omega, pow_one]; exact hp)
  have hb2 : 2 ≤ b := by
    by_contra! h
    exact ny (by rw [show b = 1 by omega, pow_one]; exact hq)
  have hpq : p ≠ q := by
    intro he
    subst q
    have hab : a < b := by
      by_contra! h
      exact hxy.not_ge (Nat.pow_le_pow_right hp.pos h)
    obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.exists_prime_lt_and_le_two_mul l (by omega)
    have hmul : 2*p^a ≤ p^b :=
      calc 2*p^a ≤ p*p^a := Nat.mul_le_mul_right _ hp.two_le
           _ = p^(a+1) := by rw [pow_succ, mul_comm]
           _ ≤ _ := Nat.pow_le_pow_right hp.pos hab
    have := no r hr hr₁
    omega
  have hc : 3 ≤ a ∨ 3 ≤ b := by
    by_contra! hh
    have h1 : a = 2 := by omega
    have h2 : b = 2 := by omega
    subst a
    subst b
    obtain ⟨r,hr,hr₁,hr₂⟩ := hsq p q hp hq (by omega) hxy
    have := no r hr (by omega)
    omega
  have hcop := (((Nat.coprime_primes hp hq).mpr hpq).pow_left a).pow_right b
  have hsep := separation K p q a b hp hq ha2 hb2 hc hxy
    (habc _ _ hxy hcop hxp hyp nx ny)
  have hsmall (t e : ℕ) (ht : t.Prime) (he : 3 ≤ e)
      (hlow : l < t^e) (hup : t^e < u) (hle : t^e ≤ q^b) : False := by
    obtain ⟨r,s,hr,hs,hr₁,hs₁,hbound⟩ := hbr t e ht he (by omega)
    have hr₂ : r ≤ l := by
      by_contra! h
      have := no r hr h
      omega
    have hs₂ := no s hs (by omega)
    have hgap : q^b - p^a ≤ s-r := by omega
    have htwelve := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hgap 12)
    omega
  rcases hc with ha3|hb3
  · exact hsmall p a hp ha3 (by omega) (by omega) hxy.le
  · exact hsmall q b hq hb3 (by omega) (by omega) le_rfl

end OMA.R_oeis_a377288_R1
