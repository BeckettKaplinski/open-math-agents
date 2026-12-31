import OMAStatements.S_oeis_a259484_c2

-- Reduction oeis-a259484-c2.R1 of A259484: Smallest nonprime number having least positive primitive root n, or 0 if no such root exists.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a259484_c2_R1

open OMA.S_oeis_a259484_c2

/- The prime-square pattern and the perfect-power obstruction were noted by
   @isaiahadams7 and @perturbedmuffin on the problem board.

   We prove the comparison through odd index 43. Above this, select the first
   prime whose square has even least primitive root at least the given even
   index. We need only a count of primes avoiding small odd generators at
   such records. Then two estimates about odd indices are used at one
   cutoff each. The exponents below are sufficient conditions. -/

-- At a new even record, many primes below half the square have no smaller odd generator.
def H1 : Prop := by
  classical
  exact ∀ p m : ℕ, Nat.Prime p → Odd p → Even m → 44 ≤ m →
    hasLeastPrimRoot (p ^ 2) m →
    (∀ r : ℕ, r < p → Nat.Prime r → Odd r →
      ∀ j : ℕ, Even j → hasLeastPrimRoot (r ^ 2) j → j < m) →
    let X := p ^ 2 / 2
    let S := (Finset.range (X + 1)).filter fun q =>
      Nat.Prime q ∧ Odd q ∧ m < q ∧
      ∀ x : ℕ, Odd x → x < m → orderOf (x : ZMod q) ≠ q - 1
    X ^ 2 < S.card ^ 5

-- At the first indicated count of primes, many still have n as a quadratic nonresidue.
def H2 : Prop := by
  classical
  exact ∀ n X : ℕ, Odd n → 45 ≤ n → populated n →
    (∀ b e : ℕ, 1 < b → 1 < e → n ≠ b ^ e) →
    let T := fun Y : ℕ => (Finset.range (Y + 1)).filter fun q =>
      Nat.Prime q ∧ Odd q ∧ n ≤ q ∧
      ∀ x : ℕ, Odd x → x < n → orderOf (x : ZMod q) ≠ q - 1
    let V := (T X).filter fun q => ¬ q ∣ n ∧ (n : ZMod q) ^ ((q - 1) / 2) ≠ 1
    X ^ 2 < (T X).card ^ 5 → (∀ Y : ℕ, Y < X → (T Y).card ^ 5 ≤ Y ^ 2) →
    X < V.card ^ 6

-- Sieve these nonresidues by the odd prime factors of q-1 with cofactor above K.
-- A product bound handles every omitted cofactor in the proof below.
def H3 : Prop := by
  classical
  exact ∀ n X : ℕ, Odd n → 45 ≤ n → populated n →
    (∀ b e : ℕ, 1 < b → 1 < e → n ≠ b ^ e) →
    let T := fun Y : ℕ => (Finset.range (Y + 1)).filter fun q =>
      Nat.Prime q ∧ Odd q ∧ n ≤ q ∧
      ∀ x : ℕ, Odd x → x < n → orderOf (x : ZMod q) ≠ q - 1
    let V := (T X).filter fun q => ¬ q ∣ n ∧ (n : ZMod q) ^ ((q - 1) / 2) ≠ 1
    let K := Nat.sqrt (Nat.sqrt V.card)
    let W := V.filter fun q => ∀ d : ℕ, Nat.Prime d → Odd d → d ∣ q - 1 →
      K < (q - 1) / d → (n : ZMod q) ^ ((q - 1) / d) ≠ 1
    X ^ 2 < (T X).card ^ 5 → (∀ Y : ℕ, Y < X → (T Y).card ^ 5 ≤ Y ^ 2) →
    X < V.card ^ 6 → (∑ i ∈ Finset.range K, i) < W.card

-- First occurrences and the obstruction from proper powers.
lemma first_spec {n : ℕ} (h : populated n) : hasLeastPrimRoot (a n) n := by
  classical
  unfold a
  rw [dif_pos h]
  exact Nat.find_spec h

lemma first_le {n k : ℕ} (h : hasLeastPrimRoot k n) : a n ≤ k := by
  classical
  have he : populated n := ⟨k, h⟩
  unfold a
  rw [dif_pos he]
  exact Nat.find_min' he h

lemma order_bound {k x : ℕ} (hk : 0 < k) (hx : x.Coprime k) :
    orderOf (x : ZMod k) ∣ Nat.totient k := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime x k).mpr hx
  rw [← hu, orderOf_units, ← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

lemma no_power {x r : ℕ} (hx : 1 < x) (hr : 1 < r) : ¬ populated (x ^ r) := by
  rintro ⟨k, hk, _, _, hc, ho, hmin⟩
  rw [Nat.cast_pow] at ho
  have hxc := (Nat.coprime_pow_left_iff (by omega : 0 < r) x k).mp hc
  have hl : x < x ^ r := by simpa using Nat.pow_lt_pow_right hx hr
  apply hmin x (by omega) hl
  exact Nat.dvd_antisymm (order_bound hk hxc) (by rw [← ho]; exact orderOf_pow_dvd r)

-- A generator descends along a surjection. For the converse, suppose
-- every exponent coprime to the smaller group size is coprime to the larger.
-- Write the candidate as a power of a fixed generator upstairs.
lemma gen_powers {G : Type*} [Group G] [Finite G] {g : G}
    (h : orderOf g = Nat.card G) (x : G) : ∃ i : ℕ, g ^ i = x := by
  have ht : Subgroup.zpowers g = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, h]
  change x ∈ Submonoid.powers g
  rw [mem_powers_iff_mem_zpowers, ht]
  exact Subgroup.mem_top _

lemma gen_map {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) {g : G} (hg : orderOf g = Nat.card G) :
    orderOf (f g) = Nat.card H := by
  apply orderOf_eq_card_of_forall_mem_zpowers
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨i, rfl⟩ := gen_powers hg x
  rw [map_pow]
  exact ⟨(i : ℤ), zpow_natCast _ _⟩

lemma gen_lift {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) {g : G} (hg : orderOf g = Nat.card G)
    (hc : ∀ i : ℕ, (Nat.card H).Coprime i → (Nat.card G).Coprime i)
    (x : G) (hx : orderOf (f x) = Nat.card H) : orderOf x = Nat.card G := by
  obtain ⟨i, rfl⟩ := gen_powers hg x
  rw [map_pow, orderOf_pow, gen_map f hf hg, Nat.div_eq_self] at hx
  have hcop : (orderOf g).Coprime i := by
    rw [hg]
    exact hc i (hx.resolve_left Nat.card_pos.ne')
  exact hcop.orderOf_pow.trans hg

-- For p^e with e at least two, reducing to p^2 preserves those coprime exponents.
lemma coprime_full {k x : ℕ} (hk : 0 < k)
    (ho : orderOf (x : ZMod k) = Nat.totient k) : x.Coprime k := by
  apply (ZMod.isUnit_iff_coprime x k).mp
  apply IsOfFinOrder.isUnit
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf (x : ZMod k), ho.symm ▸ Nat.totient_pos.mpr hk, pow_orderOf_eq_one _⟩

lemma full_unit {k x : ℕ} [NeZero k] (hx : x.Coprime k) :
    orderOf (ZMod.unitOfCoprime x hx) = Nat.card (ZMod k)ˣ ↔
    orderOf (x : ZMod k) = Nat.totient k := by
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

lemma full_image {k d x : ℕ} [NeZero d] (hd : d ∣ k) (hx : x.Coprime k) :
    orderOf (ZMod.unitsMap hd (ZMod.unitOfCoprime x hx)) = Nat.card (ZMod d)ˣ ↔
    orderOf (x : ZMod d) = Nat.totient d := by
  rw [← orderOf_units, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  change orderOf (ZMod.castHom hd (ZMod d) (ZMod.unitOfCoprime x hx).val) = _ ↔ _
  rw [ZMod.coe_unitOfCoprime, map_natCast]

lemma descend {k d x : ℕ} (hk : 0 < k) (hd : d ∣ k)
    (ho : orderOf (x : ZMod k) = Nat.totient k) :
    orderOf (x : ZMod d) = Nat.totient d := by
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hk).ne'⟩
  have hx := coprime_full hk ho
  exact (full_image hd hx).mp
    (gen_map _ (ZMod.unitsMap_surjective hd) ((full_unit hx).mpr ho))

lemma least_square {p e m : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    (h : hasLeastPrimRoot (p ^ e) m) : hasLeastPrimRoot (p ^ 2) m := by
  obtain ⟨hk, _, hm, hc, ho, hmin⟩ := h
  have hs : 0 < p ^ 2 := pow_pos hp.pos _
  have hd : p ^ 2 ∣ p ^ e := pow_dvd_pow p he
  let : NeZero (p ^ e) := ⟨hk.ne'⟩
  let : NeZero (p ^ 2) := ⟨hs.ne'⟩
  refine ⟨hs, Nat.Prime.not_prime_pow le_rfl, hm, hc.of_dvd_right hd,
    descend hk hd ho, ?_⟩
  intro x hx hxm hxord
  have hxcp := coprime_full hs hxord
  rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)] at hxcp
  have hxc := hxcp.pow_right e
  apply hmin x hx hxm
  apply (full_unit hxc).mp
  refine gen_lift _ (ZMod.unitsMap_surjective hd) ((full_unit hc).mpr ho) ?_
    _ ((full_image hd hxc).mpr hxord)
  intro i
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide : 0 < 2),
    Nat.totient_prime_pow hp (by omega : 0 < e), Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_left]
  simp only [Nat.reduceSub, pow_one]
  exact fun h => ⟨h.1.pow_left _, h.2⟩

-- Coprimality forces an odd modulus. Cyclicity and minimality then force a square.
lemma first_square {m : ℕ} (he : Even m) (h : populated m) :
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ a m = p ^ 2 ∧ hasLeastPrimRoot (p ^ 2) m := by
  have h0 := first_spec h
  obtain ⟨hk, hnp, hm, hc, ho, hmin⟩ := h0
  have hm2 : 2 ≤ m := by rw [Nat.even_iff] at he; omega
  have ha1 : a m ≠ 1 := by
    intro heq
    apply hmin 1 le_rfl hm2
    rw [heq, Nat.cast_one, orderOf_one, Nat.totient_one]
  have hodd : Odd (a m) := Nat.coprime_two_left.mp
    (hc.of_dvd_left (even_iff_two_dvd.mp he))
  let : NeZero (a m) := ⟨hk.ne'⟩
  have hcyc := isCyclic_of_orderOf_eq_card _ ((full_unit hc).mpr ho)
  obtain ⟨p, e, hp, hpo, hpe⟩ := (ZMod.isCyclic_units_iff_of_odd hodd).mp hcyc
  have he2 : 2 ≤ e := by
    match e with
    | 0 => exact (ha1 (by simpa using hpe)).elim
    | 1 => exact (hnp (by simpa [hpe] using hp)).elim
    | e + 2 => omega
  have hs := least_square hp he2 (hpe ▸ first_spec h : hasLeastPrimRoot (p ^ e) m)
  refine ⟨p, hp, hpo, le_antisymm (first_le hs) ?_, hs⟩
  rw [hpe]
  exact Nat.pow_le_pow_right hp.pos he2

-- Passing from q to 2q discards the even candidates and preserves the odd ones.
lemma twice_prime {q n : ℕ} (hq : Nat.Prime q) (ho : Odd q) (hn : Odd n)
    (hgen : orderOf (n : ZMod q) = q - 1)
    (hmin : ∀ x : ℕ, Odd x → x < n → orderOf (x : ZMod q) ≠ q - 1) :
    hasLeastPrimRoot (2 * q) n := by
  have hk : 0 < 2 * q := Nat.mul_pos (by decide) hq.pos
  have hd : q ∣ 2 * q := dvd_mul_left _ _
  rw [← Nat.totient_prime hq] at hgen hmin
  have hc : n.Coprime (2 * q) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_two_right.mpr hn, coprime_full hq.pos hgen⟩
  refine ⟨hk, Nat.not_prime_mul (by decide) hq.ne_one, ?_, hc, ?_, ?_⟩
  · rw [Nat.odd_iff] at hn
    omega
  · apply Nat.dvd_antisymm (order_bound hk hc)
    have hm := orderOf_map_dvd (ZMod.castHom hd (ZMod q)).toMonoidHom (n : ZMod (2 * q))
    change orderOf (ZMod.castHom hd (ZMod q) (n : ZMod (2 * q))) ∣ _ at hm
    rw [map_natCast, hgen] at hm
    rwa [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul]
  · intro x _ hx h
    have hox := Nat.coprime_two_right.mp
      ((coprime_full hk h).of_dvd_right (dvd_mul_right 2 q))
    exact hmin x hox hx (descend hk hd h)

lemma small_one : hasLeastPrimRoot 1 1 := by
  refine ⟨by decide, Nat.not_prime_one, by decide, by decide, ?_, ?_⟩
  · rw [Nat.cast_one, orderOf_one, Nat.totient_one]
  · intro x hx hlt
    omega

lemma small_three : hasLeastPrimRoot 4 3 := by
  have ht : Nat.totient 4 = 2 := by decide
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [ht, orderOf_eq_iff (by decide : 0 < 2)]
    exact ⟨by decide, by decide⟩
  · intro x hx hlt h
    have hc := coprime_full (by decide : 0 < 4) h
    interval_cases x
    · rw [Nat.cast_one, orderOf_one, ht] at h
      contradiction
    · exact (by decide : ¬Nat.Coprime 2 4) hc

-- Kernel certificates for the initial range. The recursion depth determines
-- how many squarings to use. The base case computes the remaining power directly.
lemma binary_power :
  let f : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun k x e => x ^ e % k)
    (fun _ r k x e => (r k x (e / 2) ^ 2 * x ^ (e % 2)) % k)
  ∀ b k x e, f b k x e = x ^ e % k := by
  intro f b k x e
  induction b generalizing e with
  | zero => rfl
  | succ b ih =>
    change (f b k x (e / 2) ^ 2 * x ^ (e % 2)) % k = _
    rw [ih]
    have h : x ^ (e / 2) % k ≡ x ^ (e / 2) [MOD k] := Nat.mod_mod _ _
    refine ((h.pow 2).mul (Nat.ModEq.refl (x ^ (e % 2)))).trans ?_
    rw [← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

lemma one_test {k : ℕ} (hk : 1 < k) (x e : ℕ) :
    (x : ZMod k) ^ e = 1 ↔ x ^ e % k = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod k), ZMod.natCast_eq_natCast_iff]
  change x ^ e % k = 1 % k ↔ _
  rw [Nat.mod_eq_of_lt hk]

lemma certified_order {x k t : ℕ} (hk : 1 < k) (ht : 0 < t)
    (hpow : x ^ t % k = 1)
    (hpr : ∀ d ∈ t.primeFactorsList, x ^ (t / d) % k ≠ 1) :
    orderOf (x : ZMod k) = t := by
  apply orderOf_eq_of_pow_and_pow_div_prime ht ((one_test hk x t).mpr hpow)
  intro d hd hdv h
  exact hpr d ((Nat.mem_primeFactorsList ht.ne').mpr ⟨hd, hdv⟩)
    ((one_test hk _ _).mp h)

lemma not_full {x k t d : ℕ} (hk : 1 < k) (hd : 1 < d) (hdt : d ≤ t)
    (hpow : x ^ (t / d) % k = 1) : orderOf (x : ZMod k) ≠ t := by
  intro heq
  have hv := orderOf_dvd_of_pow_eq_one ((one_test hk x _).mpr hpow)
  rw [heq] at hv
  exact (Nat.not_le.mpr (Nat.div_lt_self (by omega) hd))
    (Nat.le_of_dvd (Nat.div_pos hdt (by omega)) hv)

-- Full order q-1 also proves primality. Give a shorter exponent for every earlier odd unit.
set_option maxRecDepth 4096 in
lemma prime_cert (q n : ℕ) (hn : Odd n) (h :
    let f : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun k x e => x ^ e % k)
      (fun _ r k x e => (r k x (e / 2) ^ 2 * x ^ (e % 2)) % k)
    2 < q ∧ q % 2 = 1 ∧ f 26 q n (q - 1) = 1 ∧
      ((q - 1).primeFactorsList.all fun d => f 26 q n ((q - 1) / d) != 1) = true ∧
      ((List.range (n / 2)).all fun i => ((2 * i + 1) % q == 0) ||
        (q - 1).primeFactorsList.any fun d => f 26 q (2 * i + 1) ((q - 1) / d) == 1) = true) : a n ≤ 2 * q := by
  obtain ⟨hq, ho, ht, hpr, hmin⟩ := h
  have hq1 : 1 < q := by omega
  have ht1 : 0 < q - 1 := by omega
  have hg : orderOf (n : ZMod q) = q - 1 := by
    apply certified_order hq1 ht1
    · exact (binary_power 26 q n (q - 1)).symm.trans ht
    · intro d hd
      rw [← binary_power 26]
      exact bne_iff_ne.mp (List.all_eq_true.mp hpr d hd)
  have hp : Nat.Prime q := by
    have hu := (orderOf_pos_iff.mp (hg.symm ▸ ht1 : 0 < orderOf (n : ZMod q))).isUnit
    have hd := order_bound (by omega : 0 < q) ((ZMod.isUnit_iff_coprime _ _).mp hu)
    rw [hg] at hd
    apply (Nat.totient_eq_iff_prime (by omega : 0 < q)).mp
    have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < q)) hd
    have := Nat.totient_lt q hq1
    omega
  apply first_le
  apply twice_prime hp (Nat.odd_iff.mpr ho) hn hg
  intro x hx hxn
  obtain ⟨i, rfl⟩ := hx
  have hi : i ∈ List.range (n / 2) := by rw [List.mem_range]; omega
  have hh := List.all_eq_true.mp hmin i hi
  rcases Bool.or_eq_true_iff.mp hh with hzero | hsome
  · intro hxg
    rw [← Nat.totient_prime hp] at hxg
    have hc := coprime_full hp.pos hxg
    exact hp.coprime_iff_not_dvd.mp hc.symm (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hzero))
  · obtain ⟨d, hd, hpow⟩ := List.any_eq_true.mp hsome
    obtain ⟨hdp, hdv⟩ := (Nat.mem_primeFactorsList ht1.ne').mp hd
    apply not_full hq1 hdp.one_lt (Nat.le_of_dvd ht1 hdv)
    rw [← binary_power 26]
    rw [beq_iff_eq] at hpow
    exact hpow

-- Exclude small odd p by exhibiting a generator strictly below M modulo p^2.
lemma exclude_small (N M : ℕ) (h :
    let f : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun k x e => x ^ e % k)
      (fun _ r k x e => (r k x (e / 2) ^ 2 * x ^ (e % 2)) % k)
    let t := fun p : ℕ => p * (p - 1)
    ((List.range N).all fun i =>
      let p := 2*i + 3
      !decide (Nat.Prime p) || (List.range (M - 2)).any fun j =>
        (f 26 (p ^ 2) (j+2) (t p) == 1) &&
        ((t p).primeFactorsList.all fun d => f 26 (p ^ 2) (j+2) (t p / d) != 1)) = true)
    {m p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hm : M ≤ m)
    (hleast : hasLeastPrimRoot (p ^ 2) m) : 2 * N + 3 ≤ p := by
  by_contra! hlt
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  let i := (p - 3) / 2
  have hi : i ∈ List.range N := by rw [List.mem_range]; unfold i; omega
  have heq : 2 * i + 3 = p := by unfold i; rw [Nat.odd_iff] at ho; omega
  have hh := List.all_eq_true.mp h i hi
  dsimp only at hh
  rw [heq, decide_eq_true hp, Bool.not_true, Bool.false_or] at hh
  obtain ⟨j, hj, hjc⟩ := List.any_eq_true.mp hh
  rw [List.mem_range] at hj
  rw [Bool.and_eq_true, beq_iff_eq] at hjc
  apply hleast.2.2.2.2.2 (j+2) (by omega) (by omega)
  have hh1 : 1 < p ^ 2 := by nlinarith
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
  simp only [Nat.reduceSub, pow_one]
  apply certified_order hh1 (Nat.mul_pos hp.pos (by omega))
  · rw [← binary_power 26]
    exact hjc.1
  · intro d hd
    rw [← binary_power 26]
    have hne := List.all_eq_true.mp hjc.2 d hd
    rw [bne_iff_ne] at hne
    exact hne

-- Each row supplies a witness or rules out a proper power.
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
lemma upper43 {n : ℕ} (hn : Odd n) (h : populated n) (hl : 9 ≤ n) (hu : n ≤ 43) :
    a n ≤ 19322 := by
  obtain ⟨i, rfl⟩ := hn
  have hil : 4 ≤ i := by omega
  have hiu : i ≤ 21 := by omega
  interval_cases i
  · exact (no_power (x := 3) (r := 2) (by decide) (by decide) h).elim
  · exact le_trans (prime_cert 59 11 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 457 13 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 271 15 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 131 17 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 191 19 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 181 21 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 421 23 (by decide) (by decide +kernel)) (by decide)
  · exact (no_power (x := 5) (r := 2) (by decide) (by decide) h).elim
  · exact (no_power (x := 3) (r := 3) (by decide) (by decide) h).elim
  · exact le_trans (prime_cert 1453 29 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 1021 31 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 1531 33 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 1171 35 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 3877 37 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 9661 39 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 1811 41 (by decide) (by decide +kernel)) (by decide)
  · exact le_trans (prime_cert 8011 43 (by decide) (by decide +kernel)) (by decide)

-- For m at least ten we use 2q at most 19322 and p at least 141.
lemma early {n m p : ℕ} (hn : Odd n) (ha : m + 1 = n ∨ m = n + 1)
    (hm : 1 ≤ m) (he : Even m) (h : populated n) (hm' : populated m)
    (hp : Nat.Prime p) (ho : Odd p) (hl : hasLeastPrimRoot (p ^ 2) m)
    (hs : n ≤ 43) : a n < p ^ 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hp9 : 9 ≤ p ^ 2 := by nlinarith
  by_cases hm4 : m = 4
  · exact (no_power (x := 2) (r := 2) (by decide) (by decide) (hm4 ▸ hm' : populated 4)).elim
  by_cases hm8 : m = 8
  · exact (no_power (x := 2) (r := 3) (by decide) (by decide) (hm8 ▸ hm' : populated 8)).elim
  rw [Nat.even_iff] at he
  rcases (show m = 2 ∨ m = 6 ∨ 10 ≤ m by omega) with hm2 | hm6 | hm10
  · rcases (show n = 1 ∨ n = 3 by omega) with rfl | rfl
    · exact lt_of_le_of_lt (first_le small_one) (by omega)
    · exact lt_of_le_of_lt (first_le small_three) (by omega)
  · have hp5 : 5 ≤ p := exclude_small 1 6 (by decide +kernel) hp ho (by omega) hl
    rcases (show n = 5 ∨ n = 7 by omega) with rfl | rfl
    · exact lt_of_le_of_lt (prime_cert 3 5 hn (by decide +kernel)) (by omega)
    · exact lt_of_le_of_lt (prime_cert 11 7 hn (by decide +kernel)) (by nlinarith)
  · have hp141 : 141 ≤ p := exclude_small 69 10 (by decide +kernel) hp ho hm10 hl
    exact lt_of_le_of_lt (upper43 hn h (by omega) hs) (by nlinarith)

-- Combine the quadratic test with the tests at odd prime divisors.
lemma prime_witness {q n : ℕ} (hq : Nat.Prime q) (ho : Odd q) (hn : Odd n)
    (hmin : ∀ x : ℕ, Odd x → x < n → orderOf (x : ZMod q) ≠ q - 1)
    (hc : ¬ q ∣ n) (h2 : (n : ZMod q) ^ ((q - 1) / 2) ≠ 1)
    (hodd : ∀ d : ℕ, Nat.Prime d → Odd d → d ∣ q - 1 →
      (n : ZMod q) ^ ((q - 1) / d) ≠ 1) :
    a n ≤ 2 * q := by
  have ht : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hpw : (n : ZMod q) ^ (q - 1) = 1 := by
    have hd := order_bound hq.pos (hq.coprime_iff_not_dvd.mpr hc).symm
    rw [Nat.totient_prime hq] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  apply first_le
  refine twice_prime hq ho hn ?_ hmin
  apply orderOf_eq_of_pow_and_pow_div_prime ht hpw
  intro d hd hdv
  by_cases he : d = 2
  · exact he.symm ▸ h2
  · exact hodd d hd (hd.odd_of_ne_two he) hdv

-- For each exponent i+1 at most i primes at least n can divide n^(i+1)-1.
lemma few_divisors {n i : ℕ} (hn : 1 < n) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ n ≤ q ∧ (n : ZMod q) ^ (i + 1) = 1) :
    S.card ≤ i := by
  have hpow : 1 < n ^ (i + 1) := one_lt_pow₀ hn (Nat.succ_ne_zero i)
  have hsub : S ⊆ (n ^ (i + 1) - 1).primeFactors := by
    intro q hq
    obtain ⟨hp, _, he⟩ := hS q hq
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff] at he
    exact Nat.mem_primeFactors.mpr
      ⟨hp, (Nat.modEq_iff_dvd' hpow.le).mp he.symm, by omega⟩
  have hd : ∏ q ∈ S, q ∣ n ^ (i + 1) - 1 := by
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)
  have hb : n ^ S.card ≤ ∏ q ∈ S, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (hS q hq).2.1)
  by_contra! h
  have hh : n ^ (i + 1) ≤ n ^ (i + 1) - 1 := (Nat.pow_le_pow_right (by omega : 0 < n) h).trans
    (hb.trans (Nat.le_of_dvd (by omega) hd))
  exact (Nat.sub_lt (by omega : 0 < n ^ (i + 1)) (by decide : 0 < 1)).not_ge hh

lemma avoid_low {n K : ℕ} (hn : 1 < n) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ n ≤ q)
    (hc : (∑ i ∈ Finset.range K, i) < S.card) :
    ∃ q ∈ S, ∀ e : ℕ, 0 < e → e ≤ K → (n : ZMod q) ^ e ≠ 1 := by
  classical
  let B (i : ℕ) := S.filter (fun q => (n : ZMod q) ^ (i + 1) = 1)
  have each (i : ℕ) : (B i).card ≤ i := by
    apply few_divisors hn
    intro q hq
    obtain ⟨hq, hv⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, (hS q hq).2, hv⟩
  by_contra! h
  have sub : S ⊆ (Finset.range K).biUnion B := by
    intro q hq
    obtain ⟨e, he, heK, hh⟩ := h q hq
    refine Finset.mem_biUnion.mpr ⟨e-1, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_filter.mpr
    rw [Nat.sub_add_cancel he]
    exact ⟨hq, hh⟩
  exact hc.not_ge ((Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => each i)))

-- The first prime reaching an even threshold is a strict record.
lemma first_record {p m : ℕ} (hp : Nat.Prime p) (ho : Odd p) (he : Even m)
    (hl : hasLeastPrimRoot (p ^ 2) m) :
    ∃ r j : ℕ, r ≤ p ∧ m ≤ j ∧ Nat.Prime r ∧ Odd r ∧ Even j ∧
      hasLeastPrimRoot (r ^ 2) j ∧
      ∀ s : ℕ, s < r → Nat.Prime s → Odd s →
        ∀ i : ℕ, Even i → hasLeastPrimRoot (s ^ 2) i → i < j := by
  classical
  have hex : ∃ r : ℕ, Nat.Prime r ∧ Odd r ∧ ∃ j : ℕ, m ≤ j ∧ Even j ∧
      hasLeastPrimRoot (r ^ 2) j := ⟨p, hp, ho, m, le_rfl, he, hl⟩
  obtain ⟨hr, hro, j, hmj, hej, hj⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, j, Nat.find_min' hex ⟨hp, ho, m, le_rfl, he, hl⟩,
    hmj, hr, hro, hej, hj, ?_⟩
  intro s hs hsp hso i hei hi
  by_contra! hij
  exact Nat.find_min hex hs ⟨hsp, hso, i, hmj.trans hij, hei, hi⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a259484_c2.main := by
  intro h1 h2 h3
  classical
  intro n m hn hm ha h h'
  have he : Even m := by rw [Nat.odd_iff] at hn; rw [Nat.even_iff]; omega
  obtain ⟨p, hp, ho, hp2, hl⟩ := first_square he h'
  rw [hp2]
  by_cases hsmall : n ≤ 43
  · exact early hn ha hm he h h' hp ho hl hsmall
  have hn45 : 45 ≤ n := by rw [Nat.odd_iff] at hn; omega
  have hnp : ∀ b e : ℕ, 1 < b → 1 < e → n ≠ b ^ e := by
    rintro b e hb he' rfl
    exact no_power hb he' h
  obtain ⟨r, j, hrp, hmj, hr, hro, hej, hj, hrec⟩ := first_record hp ho he hl
  let B := r ^ 2 / 2
  let S := (Finset.range (B + 1)).filter fun q =>
    Nat.Prime q ∧ Odd q ∧ j < q ∧
    ∀ x : ℕ, Odd x → x < j → orderOf (x : ZMod q) ≠ q - 1
  let T := fun Y : ℕ => (Finset.range (Y + 1)).filter fun q =>
    Nat.Prime q ∧ Odd q ∧ n ≤ q ∧
    ∀ x : ℕ, Odd x → x < n → orderOf (x : ZMod q) ≠ q - 1
  have hs : B ^ 2 < S.card ^ 5 := h1 r j hr hro hej (by omega) hj hrec
  have hST : S ⊆ T B := by
    intro q hq
    obtain ⟨hqX, hq, hqo, hjq, hmin⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hqX, hq, hqo, by omega, ?_⟩
    intro x hx hxn
    apply hmin x hx
    rw [Nat.odd_iff] at hx
    rw [Nat.even_iff] at hej
    omega
  have hb := lt_of_lt_of_le hs (Nat.pow_le_pow_left (Finset.card_le_card hST) 5)
  have hex : ∃ Y : ℕ, Y ^ 2 < (T Y).card ^ 5 := ⟨B, hb⟩
  let X := Nat.find hex
  have hXB : X ≤ B := Nat.find_min' hex hb
  have ht : X ^ 2 < (T X).card ^ 5 := Nat.find_spec hex
  have hfirst : ∀ Y : ℕ, Y < X → (T Y).card ^ 5 ≤ Y ^ 2 :=
    fun _ hY => le_of_not_gt (Nat.find_min hex hY)
  let V := (T X).filter fun q => ¬ q ∣ n ∧ (n : ZMod q) ^ ((q - 1) / 2) ≠ 1
  let K := Nat.sqrt (Nat.sqrt V.card)
  let W := V.filter fun q => ∀ d : ℕ, Nat.Prime d → Odd d → d ∣ q - 1 →
    K < (q - 1) / d → (n : ZMod q) ^ ((q - 1) / d) ≠ 1
  have hv : X < V.card ^ 6 := h2 n X hn hn45 h hnp ht hfirst
  have hw : (∑ i ∈ Finset.range K, i) < W.card := h3 n X hn hn45 h hnp ht hfirst hv
  have hW (q : ℕ) (hq : q ∈ W) : Nat.Prime q ∧ n ≤ q := by
    have hqt : q ∈ T X := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    obtain ⟨_, hqp, _, hnq, _⟩ := Finset.mem_filter.mp hqt
    exact ⟨hqp, hnq⟩
  obtain ⟨q, hq, hlow⟩ := avoid_low (by omega : 1 < n) W hW hw
  obtain ⟨hqv, htest⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqt, hc, ht2⟩ := Finset.mem_filter.mp hqv
  obtain ⟨hqX, hqp, hqo, _, hmin⟩ := Finset.mem_filter.mp hqt
  have hlt : 2 * q < p ^ 2 := by
    have hx : q ≤ r ^ 2 / 2 := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hqX)) hXB
    have hodd : Odd (r ^ 2) := hro.pow
    rw [Nat.odd_iff] at hodd
    have := Nat.pow_le_pow_left hrp 2
    omega
  refine lt_of_le_of_lt (prime_witness hqp hqo hn hmin hc ht2 ?_) hlt
  intro d hd hdo hdv
  rcases le_or_gt ((q - 1) / d) K with hdk | hdk
  · exact hlow _ (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hqp.one_lt) hdv) hd.pos) hdk
  · exact htest d hd hdo hdv hdk

end OMA.R_oeis_a259484_c2_R1
