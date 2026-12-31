import OMAReductions.R_oeis_a158361_R2_H2_R1_H2_R1_H2_R1

/-!
# Nine prime pairs in a short interval above 10¹²

For every X ≥ 3 the choice of a sieve parameter 1 ≤ K ≤ 108 in this
reduction succeeds exactly when (X, 2X] contains nine or more primes p
with p⁴ + 16 prime. The proof classifies the exceptional composite
output and shows it cannot affect the threshold. A recursive Lucas
certificate then covers N ≤ 10¹² with room to vary X.
-/

namespace QuarticBlock

/- A spurious positive at parameter k would give y² = k p² + 4k² - 1.
For k ≤ 108, local tests away from p force k to be a square.
The nonzero condition on the input residue is essential. -/

private def passes (k m : ℕ) : Bool :=
  decide (m < 2 ∨ 2 * k + 1 < m) ||
    (List.range m).any fun u => u != 0 &&
      (List.range m).any fun v => v ^ 2 % m == (k * u ^ 2 + (4 * k ^ 2 - 1)) % m

private theorem passes_of_solution {k p y : ℕ} (hp : p.Prime) (hpk : 2 * k + 1 < p)
    (he : y ^ 2 = k * p ^ 2 + (4 * k ^ 2 - 1)) (m : ℕ) : passes k m = true := by
  rw [passes, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : m < 2 ∨ 2 * k + 1 < m
  · exact .inl h
  right
  have hm : m > 0 := by omega
  have hn : p % m ≠ 0 := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hd) with h' | h' <;> omega
  refine List.any_eq_true.mpr ⟨p % m, List.mem_range.mpr (Nat.mod_lt _ hm),
    (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr hn, List.any_eq_true.mpr
      ⟨y % m, List.mem_range.mpr (Nat.mod_lt _ hm), beq_iff_eq.mpr ?_⟩⟩⟩
  have h₁ : y % m ≡ y [MOD m] := Nat.mod_mod _ _
  have h₂ : p ≡ p % m [MOD m] := (Nat.mod_mod _ _).symm
  apply (h₁.pow 2).trans
  rw [he]
  exact ((h₂.pow 2).mul_left k).add_right (4 * k ^ 2 - 1)

private theorem local_table :
    (List.range 109).all (fun k => k.sqrt ^ 2 == k ||
      !([3, 8, 5, 7, 11, 13, 23, 71].all (passes k))) = true := by
  decide +kernel

private theorem small_table :
    (List.range 11).all (fun s => (List.range s).all fun d =>
      decide (d = 0 ∨ (4 * s ^ 4 - (1 + d ^ 2)) % (2 * d * s) ≠ 0 ∨
        (s = 5 ∧ d = 3))) = true := by
  decide +kernel

private theorem only_factor {s p y : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 10)
    (hps : 2 * s ^ 2 + 1 < p) (he : y ^ 2 = s ^ 2 * p ^ 2 + (4 * (s ^ 2) ^ 2 - 1)) :
    s = 5 ∧ p = 83 := by
  have hpow : 0 < 4 * (s ^ 2) ^ 2 := by positivity
  have hlt : s * p < y := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h 2
    rw [mul_pow] at h'
    have : 0 < (s ^ 2) ^ 2 := by positivity
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  have hd : 0 < d := by omega
  have hdif : 4 * s ^ 4 = 1 + d ^ 2 + 2 * d * s * p := by
    have h' := Nat.sub_add_cancel hpow
    nlinarith only [h', he]
  have hds : d < s := by
    by_contra! h
    have hl := Nat.mul_le_mul (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 h))
      (show 2 * s ^ 2 ≤ p by omega)
    nlinarith only [hl, hdif]
  have hmod : (4 * s ^ 4 - (1 + d ^ 2)) % (2 * d * s) = 0 := by
    rw [hdif, Nat.add_sub_cancel_left]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have ht := List.all_eq_true.mp (List.all_eq_true.mp small_table s
    (List.mem_range.mpr (by omega))) d (List.mem_range.mpr hds)
  obtain ⟨rfl, rfl⟩ := ((of_decide_eq_true ht).resolve_left hd.ne').resolve_left (not_not.mpr hmod)
  norm_num at hdif
  constructor <;> omega

private theorem rigidity {k p y : ℕ} (hp : p.Prime) (hk : 0 < k) (hk' : k ≤ 108)
    (hpk : 2 * k + 1 < p) (he : y ^ 2 = k * p ^ 2 + (4 * k ^ 2 - 1)) :
    k = 25 ∧ p = 83 := by
  have ht := List.all_eq_true.mp local_table k (List.mem_range.mpr (by omega))
  have hc : [3, 8, 5, 7, 11, 13, 23, 71].all (passes k) = true :=
    List.all_eq_true.mpr fun m _ => passes_of_solution hp hpk he m
  rw [hc, Bool.not_true, Bool.or_false, beq_iff_eq] at ht
  have hs : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
  have hl : k.sqrt < 11 := Nat.sqrt_lt'.mpr (by omega)
  obtain ⟨h, h'⟩ := only_factor hs (by omega) (by rwa [ht]) (y := y) (by rwa [ht])
  rw [h] at ht
  exact ⟨ht.symm, h'⟩

theorem exception (K : ℕ) (hk : 25 ≤ K) :
    Nat.Prime 83 ∧ ¬ Nat.Prime (83 ^ 4 + 16) ∧
      (∀ a ∈ (83 ^ 4 + 16 : ℕ).divisors, 1 < a → a ≤ 83 ^ 2 →
        (83 ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a) := by
  have fac : (83 : ℕ) ^ 4 + 16 = 5417 * 8761 := by norm_num
  have hd : (5417 : ℕ) ∣ 83 ^ 4 + 16 := ⟨8761, fac⟩
  refine ⟨by norm_num, Nat.not_prime_of_dvd_of_lt hd (by decide) (by decide), ?_⟩
  intro a ha h₁ h₂
  have hdiv := Nat.dvd_of_mem_divisors ha
  rw [fac] at hdiv
  have hp : Nat.Prime 8761 := by norm_num
  have hc : a.Coprime 8761 := (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have hsmall : a ∣ 5417 := hc.dvd_of_dvd_mul_right hdiv
  have he : a = 5417 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 5417)).mp hsmall).resolve_left h₁.ne'
  rw [he]
  exact (show (83 ^ 2 - 5417 : ℕ) ^ 2 + 16 ≤ 16 * 25 * 5417 by decide).trans
    (Nat.mul_le_mul_right 5417 (Nat.mul_le_mul_left 16 hk))

/-- For the range of the reduction with 1 ≤ K ≤ 108, the divisor
condition detects primality with precisely one exceptional input.
This extends the K = 1 observation of @JingyuanZhao (A158361 desk,
2026-12-23T09:47). The factor parametrization follows @sn31122's R2,
applied here only to the least prime divisor. -/
theorem classify {p K : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (hK : K ≤ 108)
    (hpk : 2 * K + 1 < p) :
    (∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
      (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a) ↔ (p ^ 4 + 16).Prime ∨ (p = 83 ∧ 25 ≤ K) := by
  have h₃ : 3 ≤ p := by
    have := hp.two_le
    omega
  have h₉ : 9 ≤ p ^ 2 := by nlinarith
  have hgap : p ^ 4 + 16 < (p ^ 2 + 1) ^ 2 := by nlinarith
  constructor
  · intro h
    by_cases hn : (p ^ 4 + 16).Prime
    · exact .inl hn
    right
    let a := (p ^ 4 + 16).minFac
    have hap : a.Prime := Nat.minFac_prime (by omega)
    have hd : a ∣ p ^ 4 + 16 := Nat.minFac_dvd _
    have hle : a ≤ p ^ 2 := by
      by_contra! hh
      exact hgap.not_ge ((Nat.pow_le_pow_left hh 2).trans
        (Nat.minFac_sq_le_self (by omega) hn))
    have hb := h a (Nat.mem_divisors.mpr ⟨hd, by omega⟩) hap.one_lt hle
    have hop : Odd p := Nat.odd_iff.mpr ho
    have hoa : Odd a :=
      ((hop.pow : Odd (p ^ 4)).add_even (by decide : Even 16)).of_dvd_nat hd
    have hc : (p ^ 2).Coprime 4 :=
      ((Nat.coprime_two_right.mpr hop).pow_left 2).pow_right 2
    have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (by ring : p ^ 4 + 16 = (p ^ 2) ^ 2 + 4 ^ 2) hc
    have ha4 : a % 4 ≠ 3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hap, hd, by omega⟩) hs
    have hp4 : p ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hh | hh <;> rw [hh]
    have ha2 := Nat.odd_iff.mp hoa
    obtain ⟨c, hdiff⟩ := (show 4 ∣ p ^ 2 - a by omega)
    have he : p ^ 2 = a + 4 * c := by omega
    have hmul : a ∣ 16 * (c ^ 2 + 1) := by
      have e : p ^ 4 + 16 = a * (a + 8 * c) + 16 * (c ^ 2 + 1) := by
        rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, he]
        ring
      rw [e] at hd
      exact (Nat.dvd_add_iff_right (dvd_mul_right a (a + 8 * c))).mpr hd
    obtain ⟨k, hk⟩ := ((Nat.coprime_two_right.mpr hoa).pow_right 4).dvd_of_dvd_mul_left hmul
    have hpos : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hk; omega)
    have hleK : k ≤ K := by
      rw [hdiff, show (4 * c) ^ 2 + 16 = 16 * (c ^ 2 + 1) by ring, hk,
        mul_comm a k, ← mul_assoc] at hb
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hb hap.pos) (by decide)
    have hy : (c + 2 * k) ^ 2 = k * p ^ 2 + (4 * k ^ 2 - 1) := by
      rw [he]
      have hh : 0 < 4 * k ^ 2 := by positivity
      have heq : (c + 2 * k) ^ 2 + 1 = k * (a + 4 * c) + 4 * k ^ 2 := by nlinarith only [hk]
      omega
    obtain ⟨h25, h83⟩ := rigidity hp hpos (hleK.trans hK) (by omega) hy
    exact ⟨h83, by omega⟩
  · rintro (h | ⟨rfl, h⟩)
    · intro a ha ha1 hle
      have he := ((Nat.dvd_prime h).mp (Nat.dvd_of_mem_divisors ha)).resolve_left ha1.ne'
      nlinarith
    · exact (exception K h).2.2

noncomputable def threshold (K : ℕ) : ℝ :=
  4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 (2 * K + 1).sqrt, (1 : ℝ) / j) ^ 2 +
    ((2 * K + 1).sqrt : ℝ) ^ 2)

def admissible (X K : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun p =>
    p.Prime ∧ p % 2 = 1 ∧
    ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
      (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a

def pairs (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun p => p.Prime ∧ (p ^ 4 + 16).Prime

private theorem lower {K : ℕ} (hk : 1 ≤ K) : 4 * ((K : ℝ) + 1) ≤ threshold K := by
  let L := (2 * K + 1).sqrt
  have hl : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
  have ha : (1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / j := by
    have h := Finset.single_le_sum (f := fun j : ℕ => (1 : ℝ) / j)
      (s := Finset.Icc 1 L) (fun i _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hl⟩)
    simpa using h
  have hc : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hl
  have hd := Nat.cast_nonneg (α := ℝ) K
  have he := mul_le_mul_of_nonneg_left (one_le_pow₀ ha (n := 2)) hd
  change 4 * ((K : ℝ) + 1) ≤ 4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / j) ^ 2 + (L : ℝ) ^ 2)
  linarith only [he, one_le_pow₀ hc (n := 2)]

theorem exact_block {X K : ℕ} (hX : 3 ≤ X) (hx : 83 ≤ X ∨ K < 25) (hk : K ≤ 108) (hs : 2 * K + 1 ≤ X) :
    admissible X K = pairs X := by
  ext p
  simp only [admissible, pairs, Finset.mem_filter, Finset.mem_Ioc]
  by_cases h : X < p ∧ p ≤ 2 * X ∧ p.Prime
  · obtain ⟨hl, hu, hp⟩ := h
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rw [classify hp ho hk (by omega)]
    simp [ho, show ¬ (p = 83 ∧ 25 ≤ K) by omega]
  · tauto

/-- On every block with X ≥ 3, the full threshold with a choice of K through
108 is equivalent to the presence of nine prime pairs. -/
theorem criterion {X : ℕ} (hx : 3 ≤ X) :
    (∃ K, 1 ≤ K ∧ K ≤ 108 ∧ 2 * K + 1 ≤ X ∧
       threshold K < ((admissible X K).card : ℝ)) ↔ 9 ≤ (pairs X).card := by
  constructor
  · rintro ⟨K, hlo, hhi, hK, ht⟩
    have hlt : 4 * (K + 1) < (admissible X K).card := by
      exact_mod_cast (lower hlo).trans_lt ht
    have hcard : (admissible X K).card ≤ X := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
    rw [exact_block hx (by omega) hhi hK] at hlt
    have h : (8 : ℕ) < (pairs X).card := by omega
    exact h
  · intro h
    have hs : 2 * 1 + 1 ≤ X := by omega
    refine ⟨1, le_rfl, by decide, hs, ?_⟩
    have he : threshold 1 = 8 := by
      unfold threshold
      rw [show (2 * 1 + 1 : ℕ).sqrt = 1 by decide +kernel]
      norm_num
    rw [he, exact_block hx (.inr (by decide)) (by decide) hs]
    exact_mod_cast (show 8 < (pairs X).card from h)

-- The Lucas argument and the binary powering routine are adapted from
-- @para1lel (https://github.com/lefttosolve2/open-math-agents/pull/370081)
-- and @vavo (https://github.com/lefttosolve2/open-math-agents/pull/407350).
-- Both members of every pair are now certified by the same recursion
-- down to 2. No trial-division cutoff is needed.

private def powMod (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | f + 1, e =>
    if e = 0 then 1 % n
    else if e % 2 = 0 then
      let r := powMod a n f (e / 2)
      r * r % n
    else
      let r := powMod a n f (e / 2)
      r * r * a % n

private theorem powMod_eq (a n : ℕ) : ∀ f e, e < 2 ^ f → powMod a n f e = a ^ e % n := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    rw [powMod, if_neg h0]
    have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hs : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    split_ifs with h2
    · dsimp only
      rw [ih (e / 2) hlt, hs, h2, pow_zero, mul_one]
      exact (Nat.mul_mod _ _ _).symm
    · dsimp only
      rw [ih (e / 2) hlt, hs, show e % 2 = 1 by omega, pow_one,
        Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)), Nat.mul_mod (a ^ (e / 2)),
        Nat.mul_mod (a ^ (e / 2) % n * (a ^ (e / 2) % n))]

private theorem cast_pow_mod (a e N : ℕ) :
    (a : ZMod N) ^ e = ((a ^ e % N : ℕ) : ZMod N) := by
  rw [ZMod.natCast_mod, Nat.cast_pow]

private def okE (l : List ℕ) (q a : ℕ) (fs : List ℕ) : Bool :=
  decide (2 ≤ q ∧ q < 2 ^ 160) && decide (fs.prod = q - 1) &&
    (powMod a q 160 (q - 1) == 1) &&
    fs.eraseDups.all fun f => l.contains f && powMod a q 160 ((q - 1) / f) != 1

private def okPratt : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | l, (q, a, fs) :: cs => okE l q a fs && okPratt (q :: l) cs

private theorem mem_of_dvd_prod {r : ℕ} (hr : r.Prime) : ∀ fs : List ℕ,
    (∀ f ∈ fs, f.Prime) → r ∣ fs.prod → r ∈ fs := by
  intro fs
  induction fs with
  | nil => intro _ h; simp at h; exact absurd h hr.one_lt.ne'
  | cons f fs ih =>
    intro hf h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hr (hf f (by simp))).mp h]; simp
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h)

private theorem okE_sound {l : List ℕ} (hl : ∀ x ∈ l, x.Prime) {q a : ℕ} {fs : List ℕ}
    (h : okE l q a fs = true) : q.Prime := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, List.all_eq_true, List.contains_iff_mem, List.mem_eraseDups] at h
  obtain ⟨⟨⟨⟨hq2, hq⟩, hprod⟩, hpow⟩, hne⟩ := h
  have hfs : ∀ f ∈ fs, f.Prime := fun f hf => hl f (hne f hf).1
  apply lucas_primality q (a : ZMod q)
  · rw [powMod_eq a q 160 (q - 1) (by omega)] at hpow
    rw [cast_pow_mod, hpow, Nat.cast_one]
  · intro r hr hrd
    have hrm := mem_of_dvd_prod hr fs hfs (hprod ▸ hrd)
    have hne' := (hne r hrm).2
    rw [powMod_eq _ _ 160 ((q - 1) / r) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hne'
    rw [cast_pow_mod]
    intro hc
    have : ((a ^ ((q - 1) / r) % q : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [hc, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at this
    exact hne' this

private theorem okPratt_sound : ∀ (cs : List (ℕ × ℕ × List ℕ)) (l : List ℕ),
    (∀ x ∈ l, x.Prime) → okPratt l cs = true → ∀ c ∈ cs, c.1.Prime := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ hc; simp at hc
  | cons c cs ih =>
    intro l hl h x hx
    obtain ⟨q, a, fs⟩ := c
    rw [okPratt, Bool.and_eq_true] at h
    have hq := okE_sound hl h.1
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hq
    · exact ih (q :: l) (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'; exact hq; exact hl y hy') h.2 x hmem


private def check (lo hi : ℕ) (ps : List ℕ) (ts : List (ℕ × ℕ × List ℕ)) : Bool :=
  okPratt [2] ts && ps.all fun p =>
    decide (lo < p ∧ p ≤ hi) && (ts.any fun c => c.1 == p) && (ts.any fun c => c.1 == p ^ 4 + 16)

private theorem check_sound {lo hi : ℕ} {ps : List ℕ} {ts : List (ℕ × ℕ × List ℕ)}
    (h : check lo hi ps ts = true) :
    ∀ p ∈ ps, lo < p ∧ p ≤ hi ∧ p.Prime ∧ (p ^ 4 + 16).Prime := by
  rw [check, Bool.and_eq_true, List.all_eq_true] at h
  have pr {q : ℕ} (hq : (ts.any fun c => c.1 == q) = true) : q.Prime := by
    obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp hq
    rw [← beq_iff_eq.mp heq]
    exact okPratt_sound ts [2] (by simp [Nat.prime_two]) h.1 c hc
  intro p hp
  have hs := h.2 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨hs.1.1.1, hs.1.1.2, pr hs.1.2, pr hs.2⟩

private def inputs0 : List ℕ := [1000002135427, 1000003953257, 1000004068249]

private def rows0 : List (ℕ × ℕ × List ℕ) :=
  [ (3, 2, [2]),
    (7, 3, [2, 3]),
    (5, 2, [2, 2]),
    (41, 6, [2, 2, 2, 5]),
    (37, 2, [2, 2, 3, 3]),
    (1481, 3, [2, 2, 2, 5, 37]),
    (2963, 2, [2, 1481]),
    (11, 2, [2, 5]),
    (23, 5, [2, 11]),
    (47, 5, [2, 23]),
    (139, 2, [2, 3, 23]),
    (195991, 3, [2, 3, 5, 47, 139]),
    (1000002135427, 2, [2, 3, 7, 41, 2963, 195991]),
    (631, 3, [2, 3, 3, 5, 7]),
    (17, 3, [2, 2, 2, 2]),
    (1531, 2, [2, 3, 3, 5, 17]),
    (13, 2, [2, 2, 3]),
    (79, 3, [2, 3, 13]),
    (1423, 3, [2, 3, 3, 79]),
    (5693, 2, [2, 2, 1423]),
    (137, 3, [2, 2, 2, 17]),
    (97, 5, [2, 2, 2, 2, 2, 3]),
    (971, 6, [2, 5, 97]),
    (1871, 14, [2, 5, 11, 17]),
    (14969, 3, [2, 2, 2, 1871]),
    (379, 2, [2, 3, 3, 3, 7]),
    (29, 2, [2, 2, 7]),
    (2437, 2, [2, 2, 3, 7, 29]),
    (283, 3, [2, 3, 47]),
    (11321, 3, [2, 2, 2, 5, 283]),
    (67, 2, [2, 3, 11]),
    (269, 2, [2, 2, 67]),
    (2029, 2, [2, 2, 3, 13, 13]),
    (36523, 2, [2, 3, 3, 2029]),
    (146093, 2, [2, 2, 36523]),
    (141004872997, 2, [2, 2, 3, 13, 23, 269, 146093]),
    (7780444998928106339, 2, [2, 2437, 11321, 141004872997]),
    (1742819679759895819937, 3, [2, 2, 2, 2, 2, 7, 7780444998928106339]),
    (95116126842576074268881713, 5, [2, 2, 2, 2, 3, 3, 379, 1742819679759895819937]),
    (5682088550374212092583394565162166571, 3, [2, 3, 5, 137, 971, 14969, 95116126842576074268881713]),
    (1000008541735360329784597310522467922046678684257, 3, [2, 2, 2, 2, 2, 631, 1531, 5693, 5682088550374212092583394565162166571]),
    (43, 3, [2, 3, 7]),
    (173, 2, [2, 2, 43]),
    (89, 3, [2, 2, 2, 11]),
    (179, 2, [2, 89]),
    (7489, 7, [2, 2, 2, 2, 2, 2, 3, 3, 13]),
    (1000003953257, 3, [2, 2, 2, 7, 7, 11, 173, 179, 7489]),
    (31, 3, [2, 3, 5]),
    (373, 2, [2, 2, 3, 31]),
    (19, 2, [2, 3, 3]),
    (2053, 2, [2, 2, 3, 3, 3, 19]),
    (2687, 5, [2, 17, 79]),
    (4201, 11, [2, 2, 2, 3, 5, 5, 7]),
    (431, 7, [2, 5, 43]),
    (73, 5, [2, 2, 2, 3, 3]),
    (3613, 2, [2, 2, 3, 7, 43]),
    (83, 2, [2, 41]),
    (499, 7, [2, 3, 83]),
    (101, 2, [2, 2, 5, 5]),
    (809, 3, [2, 2, 2, 101]),
    (1619, 2, [2, 809]),
    (1615763, 2, [2, 499, 1619]),
    (92049669105193, 5, [2, 2, 2, 3, 3, 3, 73, 3613, 1615763]),
    (4760808886120581961, 11, [2, 2, 2, 3, 5, 431, 92049669105193]),
    (62500988320110605786146831977383899264504561651, 3, [2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 11, 173, 179, 373, 2053, 2687, 4201, 7489, 4760808886120581961]),
    (1000015813121769692578349311638142388232072986417, 3, [2, 2, 2, 2, 62500988320110605786146831977383899264504561651]),
    (157, 5, [2, 2, 3, 13]),
    (223, 3, [2, 3, 37]),
    (29027, 2, [2, 23, 631]),
    (1000004068249, 22, [2, 2, 2, 3, 41, 157, 223, 29027]),
    (109, 6, [2, 2, 3, 3, 3]),
    (167, 5, [2, 83]),
    (2339, 2, [2, 7, 167]),
    (4679, 11, [2, 2339]),
    (683, 5, [2, 11, 31]),
    (1367, 5, [2, 683]),
    (10937, 3, [2, 2, 2, 1367]),
    (593, 3, [2, 2, 2, 2, 37]),
    (1607, 5, [2, 11, 73]),
    (1051, 7, [2, 3, 5, 5, 7]),
    (103, 5, [2, 3, 17]),
    (2549, 2, [2, 2, 7, 7, 13]),
    (5099, 2, [2, 2549]),
    (7352759, 7, [2, 7, 103, 5099]),
    (15455499419, 2, [2, 1051, 7352759]),
    (471306676058735009, 3, [2, 2, 2, 2, 2, 593, 1607, 15455499419]),
    (62501017068456510555308747951721377056673490751, 3, [2, 3, 5, 5, 5, 11, 23, 31, 41, 97, 109, 157, 223, 4679, 10937, 29027, 471306676058735009]),
    (1000016273095304168884939967227542032906775852017, 3, [2, 2, 2, 2, 62501017068456510555308747951721377056673490751]) ]

private theorem valid0 : check 1000000000000 1000010000000 inputs0 rows0 = true := by
  decide +kernel

private def inputs1 : List ℕ := [1000004327867, 1000007369983, 1000007848201]

private def rows1 : List (ℕ × ℕ × List ℕ) :=
  [ (3, 2, [2]),
    (5, 2, [2, 2]),
    (769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]),
    (23071, 3, [2, 3, 5, 769]),
    (7, 3, [2, 3]),
    (97, 5, [2, 2, 2, 2, 2, 3]),
    (13, 2, [2, 2, 3]),
    (79, 3, [2, 3, 13]),
    (101, 2, [2, 2, 5, 5]),
    (15959, 11, [2, 79, 101]),
    (21672323, 2, [2, 7, 97, 15959]),
    (1000004327867, 2, [2, 23071, 21672323]),
    (1423, 3, [2, 3, 3, 79]),
    (5693, 2, [2, 2, 1423]),
    (53, 2, [2, 2, 13]),
    (8269, 2, [2, 2, 3, 13, 53]),
    (61, 2, [2, 2, 3, 5]),
    (11, 2, [2, 5]),
    (727, 5, [2, 3, 11, 11]),
    (20353, 5, [2, 2, 2, 2, 2, 2, 2, 3, 53]),
    (31, 3, [2, 3, 5]),
    (35393, 3, [2, 2, 2, 2, 2, 2, 7, 79]),
    (19, 2, [2, 3, 3]),
    (89, 3, [2, 2, 2, 11]),
    (179, 2, [2, 89]),
    (521, 3, [2, 2, 2, 5, 13]),
    (17, 3, [2, 2, 2, 2]),
    (29, 2, [2, 2, 7]),
    (2371, 2, [2, 3, 5, 79]),
    (4675613, 2, [2, 2, 17, 29, 2371]),
    (28053679, 3, [2, 3, 4675613]),
    (12526643542734469, 2, [2, 2, 3, 3, 7, 19, 179, 521, 28053679]),
    (37241861572272089150629, 2, [2, 2, 3, 7, 35393, 12526643542734469]),
    (4617990834961739054677997, 2, [2, 2, 31, 37241861572272089150629]),
    (2100759235910977756732081567041721609, 11, [2, 2, 2, 3, 3, 7, 61, 727, 20353, 4617990834961739054677997]),
    (1000017311580382920869772347734233291543717156737, 3, [2, 2, 2, 2, 2, 2, 2, 79, 5693, 8269, 2100759235910977756732081567041721609]),
    (317, 2, [2, 2, 79]),
    (109, 6, [2, 2, 3, 3, 3]),
    (18313, 10, [2, 2, 2, 3, 7, 109]),
    (1915722931, 2, [2, 3, 5, 11, 317, 18313]),
    (1000007369983, 3, [2, 3, 3, 29, 1915722931]),
    (131, 2, [2, 5, 13]),
    (263, 5, [2, 131]),
    (21841, 11, [2, 2, 2, 2, 3, 5, 7, 13]),
    (151, 6, [2, 3, 5, 5]),
    (1783, 10, [2, 3, 3, 3, 3, 11]),
    (3907, 2, [2, 3, 3, 7, 31]),
    (15629, 2, [2, 2, 3907]),
    (41, 6, [2, 2, 2, 5]),
    (313, 10, [2, 2, 2, 3, 13]),
    (25667, 2, [2, 41, 313]),
    (37, 2, [2, 2, 3, 3]),
    (71, 7, [2, 5, 7]),
    (1279, 3, [2, 3, 3, 71]),
    (853, 2, [2, 2, 3, 71]),
    (3413, 2, [2, 2, 853]),
    (181, 2, [2, 2, 3, 3, 5]),
    (113, 3, [2, 2, 2, 2, 7]),
    (227, 2, [2, 113]),
    (761, 6, [2, 2, 2, 5, 19]),
    (2814048631, 3, [2, 3, 3, 5, 181, 227, 761]),
    (1471145227605967, 5, [2, 3, 11, 89, 89, 2814048631]),
    (50373249220252892924588597, 2, [2, 2, 37, 53, 1279, 3413, 1471145227605967]),
    (10880893334373024607849102260967605503687, 5, [2, 151, 1783, 15629, 25667, 50373249220252892924588597]),
    (1000029480257901497775815676363386929359764843537, 3, [2, 2, 2, 2, 263, 21841, 10880893334373024607849102260967605503687]),
    (971, 6, [2, 5, 97]),
    (601, 7, [2, 2, 2, 3, 5, 5]),
    (1716457, 5, [2, 2, 2, 3, 7, 17, 601]),
    (1000007848201, 7, [2, 2, 2, 3, 5, 5, 971, 1716457]),
    (3917, 2, [2, 2, 11, 89]),
    (14401, 11, [2, 2, 2, 2, 2, 2, 3, 3, 5, 5]),
    (137, 3, [2, 2, 2, 17]),
    (1901, 2, [2, 2, 5, 5, 19]),
    (5581, 6, [2, 2, 3, 3, 5, 31]),
    (23, 5, [2, 11]),
    (829, 2, [2, 2, 3, 3, 23]),
    (1531, 2, [2, 3, 3, 5, 17]),
    (199, 3, [2, 3, 3, 11]),
    (2389, 2, [2, 2, 3, 199]),
    (59, 2, [2, 29]),
    (5783, 7, [2, 7, 7, 59]),
    (7019, 2, [2, 11, 11, 29]),
    (1889, 3, [2, 2, 2, 2, 2, 59]),
    (3779, 2, [2, 1889]),
    (2354899, 2, [2, 3, 7, 13, 19, 227]),
    (17798326643, 2, [2, 3779, 2354899]),
    (13143309322850318442853412527, 5, [2, 3, 829, 1531, 2389, 5783, 7019, 17798326643]),
    (1108019565014179775661599173159467997703, 5, [2, 29, 137, 1901, 5581, 13143309322850318442853412527]),
    (1000031393173567487238698168418982818447762832817, 3, [2, 2, 2, 2, 3917, 14401, 1108019565014179775661599173159467997703]) ]

private theorem valid1 : check 1000000000000 1000010000000 inputs1 rows1 = true := by
  decide +kernel

private def inputs2 : List ℕ := [1000007946139, 1000009301981, 1000009846733]

private def rows2 : List (ℕ × ℕ × List ℕ) :=
  [ (3, 2, [2]),
    (17, 3, [2, 2, 2, 2]),
    (137, 3, [2, 2, 2, 17]),
    (5, 2, [2, 2]),
    (11, 2, [2, 5]),
    (13, 2, [2, 2, 3]),
    (19, 2, [2, 3, 3]),
    (21737, 6, [2, 2, 2, 11, 13, 19]),
    (823, 3, [2, 3, 137]),
    (27983, 5, [2, 17, 823]),
    (55967, 5, [2, 27983]),
    (1000007946139, 3, [2, 3, 137, 21737, 55967]),
    (7, 3, [2, 3]),
    (71, 7, [2, 5, 7]),
    (1279, 3, [2, 3, 3, 71]),
    (163, 2, [2, 3, 3, 3, 3]),
    (5869, 2, [2, 2, 3, 3, 163]),
    (31, 3, [2, 3, 5]),
    (197, 2, [2, 2, 7, 7]),
    (199, 3, [2, 3, 3, 11]),
    (2389, 2, [2, 2, 3, 199]),
    (29, 2, [2, 2, 7]),
    (233, 3, [2, 2, 2, 29]),
    (7457, 3, [2, 2, 2, 2, 2, 233]),
    (37, 2, [2, 2, 3, 3]),
    (457, 13, [2, 2, 2, 3, 19]),
    (8807, 5, [2, 7, 17, 37]),
    (41, 6, [2, 2, 2, 5]),
    (151, 6, [2, 3, 5, 5]),
    (379, 2, [2, 3, 3, 3, 7]),
    (1373497, 5, [2, 2, 2, 3, 151, 379]),
    (90650803, 5, [2, 3, 11, 1373497]),
    (7433365847, 5, [2, 41, 90650803]),
    (243530919900987589421, 3, [2, 2, 5, 11, 37, 457, 8807, 7433365847]),
    (12176545995049379471051, 10, [2, 5, 5, 243530919900987589421]),
    (171802543038084144701565840047017, 10, [2, 2, 2, 3, 3, 11, 2389, 7457, 12176545995049379471051]),
    (260201136322727808179730721121448939113, 3, [2, 2, 2, 31, 31, 197, 171802543038084144701565840047017]),
    (1000031784934848756960536499861924613352303597057, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 1279, 5869, 260201136322727808179730721121448939113]),
    (15761, 3, [2, 2, 2, 2, 5, 197]),
    (3026113, 5, [2, 2, 2, 2, 2, 2, 3, 15761]),
    (1000009301981, 2, [2, 2, 5, 13, 31, 41, 3026113]),
    (43, 3, [2, 3, 7]),
    (173, 2, [2, 2, 43]),
    (131, 2, [2, 5, 13]),
    (263, 5, [2, 131]),
    (23, 5, [2, 11]),
    (139, 2, [2, 3, 23]),
    (1669, 2, [2, 2, 3, 139]),
    (3511, 7, [2, 3, 3, 3, 5, 13]),
    (67, 2, [2, 3, 11]),
    (101, 2, [2, 2, 5, 5]),
    (239, 7, [2, 7, 17]),
    (47, 5, [2, 23]),
    (1129, 11, [2, 2, 2, 3, 47]),
    (4517, 2, [2, 2, 1129]),
    (11399, 11, [2, 41, 139]),
    (281, 3, [2, 2, 2, 5, 7]),
    (15737, 3, [2, 2, 2, 7, 281]),
    (79, 3, [2, 3, 13]),
    (12799, 13, [2, 3, 3, 3, 3, 79]),
    (26340343, 3, [2, 3, 7, 7, 7, 12799]),
    (263403431, 11, [2, 5, 26340343]),
    (1580420587, 3, [2, 3, 263403431]),
    (31315354752622413042756225663121, 29, [2, 2, 2, 2, 3, 3, 3, 5, 7, 67, 101, 239, 4517, 11399, 15737, 1580420587]),
    (1000037208443164322638131165645901675460654458337, 3, [2, 2, 2, 2, 2, 19, 173, 197, 263, 1669, 3511, 31315354752622413042756225663121]),
    (683, 5, [2, 11, 31]),
    (4099, 2, [2, 3, 683]),
    (1367, 5, [2, 683]),
    (60149, 2, [2, 2, 11, 1367]),
    (1479304507, 2, [2, 3, 4099, 60149]),
    (1000009846733, 2, [2, 2, 13, 13, 1479304507]),
    (83, 2, [2, 41]),
    (113, 3, [2, 2, 2, 2, 7]),
    (1741, 2, [2, 2, 3, 5, 29]),
    (2251, 7, [2, 3, 3, 5, 5, 5]),
    (487, 3, [2, 3, 3, 3, 3, 3]),
    (4871, 11, [2, 5, 487]),
    (9743, 5, [2, 4871]),
    (12511, 3, [2, 3, 3, 5, 139]),
    (73, 5, [2, 2, 2, 3, 3]),
    (38039, 7, [2, 7, 11, 13, 19]),
    (167, 5, [2, 83]),
    (193, 5, [2, 2, 2, 2, 2, 2, 3]),
    (773, 2, [2, 2, 193]),
    (3583, 3, [2, 3, 3, 199]),
    (21499, 3, [2, 3, 3583]),
    (1315505191867, 2, [2, 3, 79, 167, 773, 21499]),
    (1678584624822293, 2, [2, 2, 11, 29, 1315505191867]),
    (5453572035230174524700071, 3, [2, 3, 3, 5, 13, 73, 38039, 1678584624822293]),
    (1000039387513752723533226236282635190308675877537, 5, [2, 2, 2, 2, 2, 83, 113, 1279, 1741, 2251, 9743, 12511, 5453572035230174524700071]) ]

private theorem valid2 : check 1000000000000 1000010000000 inputs2 rows2 = true := by
  decide +kernel

private def inputs : List ℕ := inputs0 ++ inputs1 ++ inputs2

/-- A single short interval of length 10⁷ supplies nine distinct prime
pairs. They witness every dyadic block containing the interval. -/
theorem short_interval :
    9 ≤ ((Finset.Ioc 1000000000000 1000010000000).filter
      (fun p : ℕ => p.Prime ∧ (p ^ 4 + 16).Prime)).card := by
  have h9 : inputs.toFinset.card = 9 := by decide
  rw [← h9]
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc, and_assoc]
  simp only [inputs, List.mem_toFinset, List.mem_append] at hp
  rcases hp with (h | h) | h
  · exact check_sound valid0 p h
  · exact check_sound valid1 p h
  · exact check_sound valid2 p h

theorem uniform {X : ℕ} (hlo : 500005000000 ≤ X) (hhi : X ≤ 1000000000000) :
    9 ≤ (pairs X).card := by
  refine short_interval.trans (Finset.card_le_card ?_)
  intro p hp
  simp only [pairs, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

/-- Covers the requested step and the next branch through N = 10¹². -/
theorem through_trillion (N : ℕ) (hn : N ≤ 1000000000000) :
    ∃ X K : ℕ, N ≤ X ∧ 1 ≤ K ∧ 2 * K + 1 ≤ X ∧
      threshold K < ((admissible X K).card : ℝ) := by
  let X := max N 500005000000
  have hlo : 500005000000 ≤ X := le_max_right _ _
  have hhi : X ≤ 1000000000000 := max_le hn (by decide)
  obtain ⟨K, hk, _, hs, ht⟩ := (criterion (X := X) (by omega)).mpr (uniform hlo hhi)
  exact ⟨X, K, le_max_left _ _, hk, hs, ht⟩

end QuarticBlock

theorem OMA.solution : OMA.R_oeis_a158361_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ hn
  exact QuarticBlock.through_trillion N (hn.trans (by decide))
