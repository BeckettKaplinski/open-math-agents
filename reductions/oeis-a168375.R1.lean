import OMAStatements.S_oeis_a168375

-- Reduction oeis-a168375.R1 for OEIS A168375
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a168375_R1

/- On X ≤ n < 2X with X = 10^k, use the roots of a^3 + 10 modulo each prime,
   scaled by X. Sieve out hits for p ≤ X^(12/25), leaving the set R.
   Write L = floor(log₂ M). Let A count incidences with the prime residue
   classes and W count ordered pairs of distinct incidences at the same n,
   weighted by floor(log₂ p) for the first prime.

   Each composite forces at least one hit. If there are s hits, their primes
   have product at most M, so the pair weight is at most (s - 1)L. A block
   with no primes therefore satisfies W + L |R| ≤ L A. The two moment bounds
   contradict that inequality after averaging over K ≤ k < 2K with weights
   proportional to 1/X. No bound is needed on any single exceptional block. -/

-- The small-prime sieve has a survivor at arbitrarily large scales.
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
    (let X := 10 ^ k
     let M := 18 * X ^ 3
     let P := Nat.primesBelow (Nat.sqrt M + 1)
     let roots := fun p : ℕ => ((Finset.range p).filter (fun a => p ∣ 10 + a ^ 3)).image
       (fun a => (a * X) % p)
     let hit := fun p n : ℕ => n % p ∈ roots p
     let R := (Finset.Ico X (2 * X)).filter
       (fun n => ∀ p ∈ P, p ^ 25 ≤ X ^ 12 → ¬ hit p n)
     R.Nonempty)

-- The weighted mean number of incidences is eventually at most 5/4.
def H2 : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, B ≤ K →
    let stats := fun k : ℕ =>
      let X := 10 ^ k
      let M := 18 * X ^ 3
      let P := Nat.primesBelow (Nat.sqrt M + 1)
      let roots := fun p : ℕ => ((Finset.range p).filter (fun a => p ∣ 10 + a ^ 3)).image
        (fun a => (a * X) % p)
      let hit := fun p n : ℕ => n % p ∈ roots p
      let R := (Finset.Ico X (2 * X)).filter
        (fun n => ∀ p ∈ P, p ^ 25 ≤ X ^ 12 → ¬ hit p n)
      (R.card * Nat.log 2 M, (∑ p ∈ P, (R.filter (hit p)).card) * Nat.log 2 M)
    4 * (∑ k ∈ Finset.Ico K (2 * K), 10 ^ (2 * K - k) * (stats k).2) ≤
      5 * (∑ k ∈ Finset.Ico K (2 * K), 10 ^ (2 * K - k) * (stats k).1)

-- The weighted mean ordered pair contribution divided by L is eventually at least 2/7.
def H3 : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, B ≤ K →
    let stats := fun k : ℕ =>
      let X := 10 ^ k
      let M := 18 * X ^ 3
      let P := Nat.primesBelow (Nat.sqrt M + 1)
      let roots := fun p : ℕ => ((Finset.range p).filter (fun a => p ∣ 10 + a ^ 3)).image
        (fun a => (a * X) % p)
      let hit := fun p n : ℕ => n % p ∈ roots p
      let R := (Finset.Ico X (2 * X)).filter
        (fun n => ∀ p ∈ P, p ^ 25 ≤ X ^ 12 → ¬ hit p n)
      (R.card * Nat.log 2 M,
        ∑ p ∈ P, ∑ q ∈ P.erase p,
          (R.filter (fun n => hit p n ∧ hit q n)).card * Nat.log 2 p)
    2 * (∑ k ∈ Finset.Ico K (2 * K), 10 ^ (2 * K - k) * (stats k).1) ≤
      7 * (∑ k ∈ Finset.Ico K (2 * K), 10 ^ (2 * K - k) * (stats k).2)

open Finset

lemma block (k n : ℕ) (hn : 10 ^ k ≤ n) (hu : n < 2 * 10 ^ k) :
    10 ^ (3 * k) ≤ n ^ 3 ∧ n ^ 3 < 10 ^ (3 * k + 1) := by
  rw [Nat.mul_comm 3 k, pow_succ 10 (k * 3), pow_mul 10 k 3]
  have h := Nat.pow_lt_pow_left hu (by decide : 3 ≠ 0)
  rw [mul_pow] at h
  exact ⟨Nat.pow_le_pow_left hn _, by omega⟩

lemma digits_block (k n : ℕ) (hn : 10 ^ k ≤ n) (hu : n < 2 * 10 ^ k) :
    (Nat.digits 10 (n ^ 3)).length = 3 * k + 1 := by
  obtain ⟨h₁,h₂⟩ := block k n hn hu
  rw [Nat.length_digits _ _ (by decide) (ne_of_gt (lt_of_lt_of_le (by positivity) h₁)),
    Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]

lemma log_budget {m M : ℕ} (hm : 0 < m) (h : m ≤ M) (s : Finset ℕ)
    (hs : s ⊆ m.primeFactors) : (∑ p ∈ s, Nat.log 2 p) ≤ Nat.log 2 M := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ s, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      Nat.pow_log_le_self 2 (Nat.mem_primeFactors.mp (hs hp)).1.ne_zero)
    _ ≤ m := Nat.le_of_dvd hm (dvd_trans (prod_dvd_prod_of_subset _ _ _ hs)
      (Nat.prod_primeFactors_dvd m))
    _ ≤ M := h

lemma weight_bound {m M : ℕ} (hm : 0 < m) (h : m ≤ M) (s : Finset ℕ)
    (hs : s ⊆ m.primeFactors) (hpos : 0 < s.card) :
    (∑ p ∈ s, ∑ _ ∈ s.erase p, Nat.log 2 p) + Nat.log 2 M ≤ s.card * Nat.log 2 M := by
  calc
    _ = (s.card - 1) * (∑ p ∈ s, Nat.log 2 p) + Nat.log 2 M := by
      rw [Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun p hp => by rw [sum_const, card_erase_of_mem hp, smul_eq_mul]
    _ ≤ (s.card - 1) * Nat.log 2 M + Nat.log 2 M :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (log_budget hm h s hs)) _
    _ = _ := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]

-- Scaling is invertible away from 2 and 5. At those primes use the zero root.
lemma scaled_roots {p : ℕ} (hp : Nat.Prime p) (k n : ℕ) :
    n % p ∈ (((range p).filter (fun a => p ∣ 10 + a ^ 3)).image
      (fun a => (a * 10 ^ k) % p)) ↔ p ∣ 10 * (10 ^ k) ^ 3 + n ^ 3 := by
  let X := 10 ^ k
  have scale (a : ℕ) (ha : n ≡ a * X [MOD p]) :
      p ∣ 10 * X ^ 3 + n ^ 3 ↔ p ∣ (10 + a ^ 3) * X ^ 3 := by
    rw [add_mul, ← mul_pow]
    exact ((Nat.ModEq.refl (10 * X ^ 3)).add (ha.pow 3)).dvd_iff (dvd_refl p)
  constructor
  · intro hn
    obtain ⟨a,ha,he⟩ := mem_image.mp hn
    exact (scale a he.symm).mpr (dvd_mul_of_dvd_left (mem_filter.mp ha).2 _)
  · intro hd
    by_cases hp10 : p ∣ 10
    · have hn : p ∣ n := hp.dvd_of_dvd_pow
        ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hp10 _)).mpr hd)
      exact mem_image.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hp.pos, by simpa using hp10⟩,
        by simp [Nat.mod_eq_zero_of_dvd hn]⟩
    · have hc : p.Coprime X := (hp.coprime_iff_not_dvd.mpr hp10).pow_right k
      let a := (n * X ^ (p - 2)) % p
      have he : a * X ≡ n [MOD p] := by
        refine ((Nat.mod_modEq _ p).mul_right X).trans ?_
        rw [mul_assoc, ← pow_succ, show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
        simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).mul_left n
      have hdiv := (hc.pow_right 3).dvd_mul_right.mp ((scale a he.symm).mp hd)
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), hdiv⟩, he⟩

lemma single_count (P R : Finset ℕ) (hit : ℕ → ℕ → Prop) [DecidableRel hit] :
    (∑ p ∈ P, (R.filter (hit p)).card) =
      ∑ n ∈ R, (P.filter (fun p => hit p n)).card := by
  have count (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
      (s.filter f).card = ∑ i ∈ s, if f i then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [count]
  rw [sum_comm]

lemma pair_count (P R : Finset ℕ) (hit : ℕ → ℕ → Prop) [DecidableRel hit] :
    (∑ p ∈ P, ∑ q ∈ P.erase p,
      (R.filter (fun n => hit p n ∧ hit q n)).card * Nat.log 2 p) =
    ∑ n ∈ R, ∑ p ∈ P.filter (fun p => hit p n),
      ∑ _ ∈ (P.filter (fun q => hit q n)).erase p, Nat.log 2 p := by
  have count (p q : ℕ) :
      (R.filter (fun n => hit p n ∧ hit q n)).card * Nat.log 2 p =
        ∑ n ∈ R, if hit p n ∧ hit q n then Nat.log 2 p else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
  simp_rw [count]
  conv_lhs =>
    enter [2, p]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : hit p n
  · simp only [hp, true_and, if_true]
    rw [← sum_filter, filter_erase]
  · simp [hp]

lemma cost_of_cover (M : ℕ) (P R : Finset ℕ) (hit : ℕ → ℕ → Prop) [DecidableRel hit]
    (f : ℕ → ℕ)
    (h : ∀ n ∈ R, 0 < f n ∧ f n ≤ M ∧
      (P.filter (fun p => hit p n)) ⊆ (f n).primeFactors ∧
      (P.filter (fun p => hit p n)).Nonempty) :
    (∑ p ∈ P, ∑ q ∈ P.erase p,
        (R.filter (fun n => hit p n ∧ hit q n)).card * Nat.log 2 p) +
      R.card * Nat.log 2 M ≤ (∑ p ∈ P, (R.filter (hit p)).card) * Nat.log 2 M := by
  rw [single_count, pair_count, Finset.sum_mul]
  have he : R.card * Nat.log 2 M = ∑ _ ∈ R, Nat.log 2 M := by
    rw [sum_const, smul_eq_mul]
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hpos,hl,hs,hne⟩ := h n hn
  exact weight_bound hpos hl _ hs (Finset.card_pos.mpr hne)

lemma block_bound (k : ℕ)
    (hnp : ∀ n ∈ Ico (10 ^ k) (2 * 10 ^ k), ¬ Nat.Prime (10 * (10 ^ k) ^ 3 + n ^ 3)) :
    let X := 10 ^ k
    let M := 18 * X ^ 3
    let P := Nat.primesBelow (Nat.sqrt M + 1)
    let roots := fun p : ℕ => ((Finset.range p).filter (fun a => p ∣ 10 + a ^ 3)).image
      (fun a => (a * X) % p)
    let hit := fun p n : ℕ => n % p ∈ roots p
    let R := (Finset.Ico X (2 * X)).filter
      (fun n => ∀ p ∈ P, p ^ 25 ≤ X ^ 12 → ¬ hit p n)
    (∑ p ∈ P, ∑ q ∈ P.erase p,
        (R.filter (fun n => hit p n ∧ hit q n)).card * Nat.log 2 p) +
      R.card * Nat.log 2 M ≤ (∑ p ∈ P, (R.filter (hit p)).card) * Nat.log 2 M := by
  intro X M P roots hit R
  refine cost_of_cover M P R hit (fun n => 10 * X ^ 3 + n ^ 3) ?_
  intro n hn
  have hmem := (mem_filter.mp hn).1
  have hu := (mem_Ico.mp hmem).2
  have hc := Nat.pow_lt_pow_left hu (by decide : 3 ≠ 0)
  rw [mul_pow] at hc
  have hX : 0 < X ^ 3 := by unfold X; positivity
  let m := 10 * X ^ 3 + n ^ 3
  have hm : 1 < m := by unfold m; omega
  have hmM : m ≤ M := by unfold m M; omega
  refine ⟨lt_trans Nat.zero_lt_one hm, hmM, ?_, ?_⟩
  · intro p hp
    obtain ⟨hP,hr⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesBelow.mp hP).2
    exact Nat.mem_primeFactors.mpr ⟨hpr, (scaled_roots hpr k n).mp hr,
      ne_of_gt (lt_trans Nat.zero_lt_one hm)⟩
  · have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq : m.minFac ^ 2 ≤ M :=
      (Nat.minFac_sq_le_self (by omega : 0 < m) (hnp n hmem)).trans hmM
    rw [sq] at hsq
    exact ⟨m.minFac, mem_filter.mpr ⟨Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq), hpr⟩,
        (scaled_roots hpr k n).mpr (Nat.minFac_dvd m)⟩⟩

lemma gain (T A W : ℕ → ℕ) (K : ℕ) (hK : 0 < K) (ht : 0 < T K)
    (hA : 4 * (∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * A k) ≤
      5 * (∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * T k))
    (hW : 2 * (∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * T k) ≤
      7 * (∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * W k)) :
    ∃ k ∈ Ico K (2 * K), A k < W k + T k := by
  by_contra! hf
  have hpos : 0 < ∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * T k := by
    have hmem : K ∈ Ico K (2 * K) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    exact lt_of_lt_of_le (Nat.mul_pos (pow_pos (by decide : 0 < (10 : ℕ)) _) ht)
      (single_le_sum (f := fun k => 10 ^ (2 * K - k) * T k) (fun _ _ => Nat.zero_le _) hmem)
  have hs : (∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * W k) +
      (∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * T k) ≤
        ∑ k ∈ Ico K (2 * K), 10 ^ (2 * K - k) * A k := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k hk => by rw [← mul_add]; exact Nat.mul_le_mul_left _ (hf k hk)
  omega

lemma unbounded (h₁ : H1) (h₂ : H2) (h₃ : H3) (b : ℕ) :
    ∃ k : ℕ, b ≤ k ∧ ∃ n ∈ Ico (10 ^ k) (2 * 10 ^ k),
      Nat.Prime (10 * (10 ^ k) ^ 3 + n ^ 3) := by
  let X := fun k : ℕ => 10 ^ k
  let M := fun k => 18 * (X k) ^ 3
  let P := fun k => Nat.primesBelow (Nat.sqrt (M k) + 1)
  let roots := fun k (p : ℕ) => ((range p).filter (fun a => p ∣ 10 + a ^ 3)).image
    (fun a => (a * X k) % p)
  let hit := fun k (p n : ℕ) => n % p ∈ roots k p
  let R := fun k => (Ico (X k) (2 * X k)).filter
    (fun n => ∀ p ∈ P k, p ^ 25 ≤ (X k) ^ 12 → ¬ hit k p n)
  let T := fun k => (R k).card * Nat.log 2 (M k)
  let A := fun k => (∑ p ∈ P k, ((R k).filter (hit k p)).card) * Nat.log 2 (M k)
  let W := fun k => ∑ p ∈ P k, ∑ q ∈ (P k).erase p,
    ((R k).filter (fun n => hit k p n ∧ hit k q n)).card * Nat.log 2 p
  obtain ⟨b₂, ha⟩ := h₂
  obtain ⟨b₃, hw⟩ := h₃
  obtain ⟨K, hK, hr⟩ := h₁ (b + b₂ + b₃ + 1)
  have ht : 0 < T K := by
    have hx : 0 < (X K) ^ 3 := by unfold X; positivity
    exact Nat.mul_pos (card_pos.mpr hr) (Nat.log_pos (by decide) (by unfold M; omega))
  obtain ⟨k, hk, hg⟩ := gain T A W K (by omega) ht
    (ha K (by omega)) (hw K (by omega))
  refine ⟨k, le_trans (by omega : b ≤ K) (mem_Ico.mp hk).1, ?_⟩
  by_contra! hnp
  exact not_le_of_gt hg (block_bound k hnp)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a168375.main := by
  intro h₁ h₂ h₃
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k, hk, n, hn, hp⟩ := unbounded h₁ h₂ h₃ b
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  have hbt : b < n := lt_of_le_of_lt hk
    ((Nat.lt_pow_self (by decide : 1 < (10 : ℕ))).trans_le hl)
  have hn0 : n ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
  refine ⟨n, ?_, hbt⟩
  change Nat.Prime (OMA.S_oeis_a168375.concat10 1 (n ^ 3))
  rw [OMA.S_oeis_a168375.concat10, if_neg hn0, one_mul, digits_block k n hl hu,
    pow_succ 10 (3 * k), Nat.mul_comm 3 k, pow_mul 10 k 3, mul_comm _ 10]
  exact hp

end OMA.R_oeis_a168375_R1
