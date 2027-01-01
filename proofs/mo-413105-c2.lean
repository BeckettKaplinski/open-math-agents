import OMAStatements.S_mo_413105_c2

open OMA.S_mo_413105_c2

private theorem vertex_of_large {a : ℕ} (ha : 1 < a) :
    Vertex a.primeFactors := by
  refine ⟨?_, fun p hp => Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩

private theorem repeated (k : ℕ) (hk : 2 ≤ k) :
    ∃ n m : ℕ, n ≠ m ∧
      Arc (2 ^ k - 2).primeFactors (2 ^ k - 1).primeFactors n ∧
      Arc (2 ^ k - 2).primeFactors (2 ^ k - 1).primeFactors m := by
  let a : ℕ := 2 ^ (k - 1)
  have ha : 2 ≤ a := by
    dsimp [a]
    change (2 : ℕ) ^ 1 ≤ 2 ^ (k - 1)
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have he : 2 ^ k = 2 * a := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
    unfold a
    ac_rfl
  have h₀ : 1 < 2 ^ k - 2 := by omega
  have h₁ : 1 < 2 ^ k - 1 := by omega
  let n : ℕ := 2 ^ k - 2
  let x : ℕ := 2 ^ k - 1
  let m : ℕ := n * 2 ^ k
  have hn : 1 < n := h₀
  have hx : 1 < x := h₁
  have hnx : n + 1 = x := by dsimp [n, x]; omega
  have hxe : x + 1 = 2 ^ k := by dsimp [x]; omega
  have hnm : n < m := by
    unfold m
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < 2 ^ k by omega) (show 0 < n by omega)
  have hmx : m + 1 = x ^ 2 := by
    rw [show m = n * (x + 1) by rw [hxe], ← hnx]
    ring
  have hd : 2 ∣ n := by
    refine ⟨a - 1, ?_⟩
    dsimp [n]
    omega
  refine ⟨n, m, hnm.ne, ⟨hn, rfl, hnx.symm ▸ rfl⟩, ⟨by omega, ?_, ?_⟩⟩
  · change m.primeFactors = n.primeFactors
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨hp, ?_, by omega⟩
      rcases hp.dvd_mul.mp hpm with h | h
      · exact h
      · exact (hp.dvd_of_dvd_pow h).trans hd
    · rintro ⟨hp, hpn, _⟩
      exact ⟨hp, hpn.trans (dvd_mul_right n _), by omega⟩
  · change (m + 1).primeFactors = x.primeFactors
    rw [hmx]
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, h, _⟩
      exact ⟨hp, hp.dvd_of_dvd_pow h, by omega⟩
    · rintro ⟨hp, h, _⟩
      exact ⟨hp, h.trans (dvd_pow_self _ (by decide)), pow_ne_zero _ (by omega)⟩

theorem OMA.solution : type_of% @OMA.S_mo_413105_c2.main := by
  classical
  intro hf
  let U := hf.toFinset.biUnion Prod.snd
  obtain ⟨p, hpU, hp⟩ := Nat.exists_infinite_primes (max 3 (U.sup id + 1))
  have hp3 : 3 ≤ p := le_trans (le_max_left _ _) hpU
  have hpbound : U.sup id < p := by
    have := le_trans (le_max_right 3 (U.sup id + 1)) hpU
    omega
  let k := p - 1
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hpdiv : p ∣ 2 ^ k - 1 := by
    letI : Fact p.Prime := ⟨hp⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have hpow : (2 : ZMod p) ^ k = 1 := ZMod.pow_card_sub_one_eq_one htwo
    have hpos : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
  have h4 : 4 ≤ (2 : ℕ) ^ k := by
    calc
      4 = (2 : ℕ) ^ 2 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hedge : ((2 ^ k - 2).primeFactors, (2 ^ k - 1).primeFactors) ∈ hf.toFinset := by
    apply hf.mem_toFinset.mpr
    exact ⟨vertex_of_large (by omega), vertex_of_large (by omega), repeated k hk⟩
  have hpT : p ∈ (2 ^ k - 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdiv, by omega⟩
  have hpIn : p ∈ U := Finset.mem_biUnion.mpr ⟨_, hedge, hpT⟩
  exact (not_lt_of_ge (Finset.le_sup (f := id) hpIn)) hpbound
