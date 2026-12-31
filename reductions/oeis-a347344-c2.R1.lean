import OMAStatements.S_oeis_a347344_c2

-- Reduction oeis-a347344-c2.R1 of A347344: Positive integers k such that k with the first (most significant) digit repeated is prime.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a347344_c2_R1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d8814bb31c2cae743ba6c8ef017815908d8094db/reductions/oeis-a273995.R1.lean#L115-L158 (via LTS Wiki)
theorem prime_ge_five_admissible_residue {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b c d : ℕ) :
    ∃ q : ℕ, q < p ∧ ¬ p ∣ (q + a) ∧ ¬ p ∣ (q + b) ∧ ¬ p ∣ (q + c) ∧ ¬ p ∣ (q + d) := by
  let bad (t : ℕ) : ℕ := (p - t % p) % p
  let B : Finset ℕ := {bad a, bad b, bad c, bad d}
  have hB_card : B.card ≤ 4 := by
    calc B.card ≤ ({bad b, bad c, bad d} : Finset ℕ).card + 1 := Finset.card_insert_le ..
      _ ≤ ({bad c, bad d} : Finset ℕ).card + 1 + 1 := by
        have := Finset.card_insert_le (bad b) {bad c, bad d}; omega
      _ ≤ ({bad d} : Finset ℕ).card + 1 + 1 + 1 := by
        have := Finset.card_insert_le (bad c) {bad d}; omega
      _ = 4 := by simp
  have hlt : B.card < (Finset.range p).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨q, hq_mem, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at hq_mem
  have hndvd : ∀ t : ℕ, q ≠ bad t → ¬ p ∣ (q + t) := by
    intro t hne hd
    have hmod : (q + t) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have ht_lt : t % p < p := Nat.mod_lt t hp.pos
    have hq_eq : q = bad t := by
      dsimp only [bad]
      have hqt : (q + t % p) % p = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact hmod
      by_cases ht0 : t % p = 0
      · rw [ht0] at hqt ⊢
        simp only [add_zero, Nat.sub_zero, Nat.mod_self] at hqt ⊢
        rw [Nat.mod_eq_of_lt hq_mem] at hqt
        exact hqt
      · have hsum_pos : 0 < q + t % p := by omega
        have hsum_lt : q + t % p < 2 * p := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hqt
        have hk1 : k = 1 := by nlinarith
        subst hk1
        have hsub_lt : p - t % p < p := by omega
        rw [Nat.mod_eq_of_lt hsub_lt]
        omega
    exact hne hq_eq
  refine ⟨q, hq_mem, ?_, ?_, ?_, ?_⟩
  · exact hndvd a (fun h => hq_not (by simp [B, h]))
  · exact hndvd b (fun h => hq_not (by simp [B, h]))
  · exact hndvd c (fun h => hq_not (by simp [B, h]))
  · exact hndvd d (fun h => hq_not (by simp [B, h]))

/-- A local residue for the four shifts. Both translates are multiples
of six apart, which handles the two smallest primes. -/
private lemma local_choice (X p : ℕ) (hp : p.Prime) :
    ∃ a : ℕ, ∀ c ∈ ({6*X, 6*X+2, 66*X, 66*X+2} : Finset ℕ), ¬ p ∣ a+c := by
  by_cases h : 5 ≤ p
  · obtain ⟨a, _, ha, hb, hc, hd⟩ :=
      prime_ge_five_admissible_residue hp h (6*X) (6*X+2) (66*X) (66*X+2)
    refine ⟨a, ?_⟩
    intro c hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl|rfl|rfl|rfl <;> assumption
  · have h23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have h4 : p ≠ 4 := by intro he; subst p; norm_num at hp
      omega
    refine ⟨5, ?_⟩
    intro c hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases h23 with rfl|rfl <;> rcases hmem with rfl|rfl|rfl|rfl <;> omega

/-- An unconditional survivor for every block, even with the initial
sieving limit increasing with the number of digits. -/
private lemma initial (m : ℕ) (hm : 1 ≤ m) (X : ℕ) (hX : X = 10^(2*m)) :
    let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
    0 < ((range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac).card := by
  intro C
  let P := (range (m+1)).filter Nat.Prime
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (mem_filter.mp h).2
  have hloc : ∀ p : ℕ, ∃ a : ℕ, p.Prime → ∀ c ∈ C, ¬ p ∣ a+c := by
    intro p
    by_cases h : p.Prime
    · obtain ⟨a, ha⟩ := local_choice X p h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose a ha using hloc
  have hz (p : ℕ) (h : p ∈ P) : p ≠ 0 := (hp _ h).ne_zero
  have hc : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp' q hq' hne
    exact (Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne
  let i := Nat.chineseRemainderOfFinset a id P hz hc
  have hil : i.val < primorial m :=
    Nat.chineseRemainderOfFinset_lt_prod a id hz hc
  have hsize : 4^m+2 ≤ X := by
    rw [hX, pow_mul]
    have h1 : 4^m ≤ 10^m := Nat.pow_le_pow_left (by decide) _
    have h2 : 10^1 ≤ 10^m := Nat.pow_le_pow_right (by decide) hm
    have h3 : 10 ^ m * 10 ^ m ≤ (10^2)^m := by rw [← pow_add, ← pow_mul, two_mul]
    nlinarith
  refine card_pos.mpr ⟨i.val, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
  · have := primorial_le_four_pow m
    omega
  intro c hmem
  have hbig : 1 < i.val+c := by
    have hlow : 2 ≤ X := le_trans (Nat.le_add_left 2 _) hsize
    simp only [C, mem_insert, mem_singleton] at hmem
    omega
  let p := (i.val+c).minFac
  have hprime : p.Prime := Nat.minFac_prime (by omega)
  by_contra! hsmall
  have hmemP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by unfold p; omega), hprime⟩
  have hmod : i.val ≡ a p [MOD p] := i.property p hmemP
  exact ha p hprime c hmem (((hmod.add_right c).dvd_iff (dvd_refl p)).mp
    (Nat.minFac_dvd _))

private lemma block_digits (e n : ℕ) (hl : 6*10^e ≤ n) (hh : n < 7*10^e) :
    (Nat.digits 10 n).length = e+1 ∧ ∀ d, (Nat.digits 10 n).getLastD d = 6 := by
  induction e generalizing n with
  | zero =>
    simp only [pow_zero, mul_one] at hl hh
    have : n = 6 := by omega
    subst n
    rw [Nat.digits_of_lt 10 6 (by decide) (by decide)]
    simp
  | succ e ih =>
    rw [pow_succ] at hl hh
    have hp : 0 < 10^e := by positivity
    obtain ⟨h₁, h₂⟩ := ih (n/10) (by omega) (by omega)
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.length_cons, h₁]
    exact ⟨rfl, fun d => by rw [List.getLastD_cons, h₂]⟩

private lemma repeat_six (e n : ℕ) (hl : 6*10^e ≤ n) (hh : n < 7*10^e) :
    OMA.S_oeis_a347344_c2.D n = 60*10^e+n := by
  obtain ⟨h, h'⟩ := block_digits e n hl hh
  unfold OMA.S_oeis_a347344_c2.D
  rw [h, h', pow_succ]
  ring

/-- Retain at least a proportion 1/m^4 of the initial pool after sieving
to a factor (m+1)^8 below the square root of the block scale. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M,
    let X := 10^(2*m)
    let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
    let S := (range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac
    let Z := 10^m / (m+1)^8
    let R := S.filter fun i => ∀ c ∈ C, Z ≤ (i+c).minFac
    S.card ≤ m^4 * R.card

/-- Separately for each shift, control the loss to intermediate primes.
Only an unbounded sequence of block indices is required. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ m ≥ M,
    let X := 10^(2*m)
    let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
    let S := (range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac
    let Z := 10^m / (m+1)^8
    let R := S.filter fun i => ∀ c ∈ C, Z ≤ (i+c).minFac
    ∀ c ∈ C, 8 * (m^4 * ((R.filter fun i => ∃ p ∈ Icc Z (Nat.sqrt (i+c)), p.Prime ∧ p ∣ i+c).card)) ≤ S.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347344_c2.main := by
  rintro ⟨M, h₁⟩ h₂
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨m, hm, hloss⟩ := h₂ (M+L+1)
  let X := 10^(2*m)
  let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
  let S := (range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac
  let Z := 10^m / (m+1)^8
  let R := S.filter fun i => ∀ c ∈ C, Z ≤ (i+c).minFac
  let B := fun c : ℕ =>
    R.filter fun i => ∃ p ∈ Icc Z (Nat.sqrt (i+c)), p.Prime ∧ p ∣ i+c
  have hpos : 0 < S.card := initial m (by omega) X rfl
  have hs : S.card ≤ m^4 * R.card := h₁ m (by omega)
  have hB (c : ℕ) (hc : c ∈ C) : 8 * (B c).card ≤ R.card := by
    have h : 8 * (m^4 * (B c).card) ≤ S.card := hloss c hc
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m^4 from pow_pos (by omega : 0 < m) 4)
    rw [mul_left_comm]
    exact h.trans hs
  have hr : 0 < R.card := by
    by_contra! h
    rw [show R.card = 0 by omega, mul_zero] at hs
    omega
  let U := B (6*X) ∪ B (6*X+2)
  let V := B (66*X) ∪ B (66*X+2)
  have hu : 4 * U.card ≤ R.card := by
    have hu' : U.card ≤ (B (6*X)).card + (B (6*X+2)).card := card_union_le _ _
    have := hB (6*X) (by simp [C])
    have := hB (6*X+2) (by simp [C])
    omega
  have hv : 4 * V.card ≤ R.card := by
    have hv' : V.card ≤ (B (66*X)).card + (B (66*X+2)).card := card_union_le _ _
    have := hB (66*X) (by simp [C])
    have := hB (66*X+2) (by simp [C])
    omega
  have hlt : (U ∪ V).card < R.card := by
    have := card_union_le U V
    omega
  obtain ⟨i, hi, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hiS : i ∈ S := (mem_filter.mp hi).1
  have hiX : i < X-2 := mem_range.mp (mem_filter.mp hiS).1
  have hpr (c : ℕ) (hc : c ∈ C) : (i+c).Prime := by
    have hbig : 1 < i+c := by
      simp only [C, mem_insert, mem_singleton] at hc
      omega
    by_contra hn
    have hb : i ∈ B c := by
      refine mem_filter.mpr ⟨hi, (i+c).minFac, mem_Icc.mpr ⟨(mem_filter.mp hi).2 c hc,
        Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)⟩,
        Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
    apply hnot
    simp only [C, mem_insert, mem_singleton] at hc
    simp only [U, V, mem_union]
    rcases hc with rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)
  have hp := hpr (6*X) (by simp [C])
  have hq := hpr (6*X+2) (by simp [C])
  have hj := hpr (66*X) (by simp [C])
  have hk := hpr (66*X+2) (by simp [C])
  have hmx : m < X := lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) m).trans
      (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 2*m)))
  have hd : OMA.S_oeis_a347344_c2.D (i+6*X) = i+66*X := by
    have := repeat_six (2*m) (i+6*X) (by change 6*X ≤ _; omega)
      (by change _ < 7*X; omega)
    change _ = 60*X+_ at this
    omega
  have he : OMA.S_oeis_a347344_c2.D (i+6*X+2) = i+(66*X+2) := by
    have := repeat_six (2*m) (i+6*X+2) (by change 6*X ≤ _; omega)
      (by change _ < 7*X; omega)
    change _ = 60*X+_ at this
    omega
  refine ⟨i+6*X, ⟨hp, by rwa [add_assoc], ?_, ?_, ?_⟩, by omega⟩
  · rwa [hd]
  · rwa [he]
  · rw [hd, he, add_assoc]

end OMA.R_oeis_a347344_c2_R1
