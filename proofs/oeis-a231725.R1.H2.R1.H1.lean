import OMAReductions.R_oeis_a231725_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/358055
-- Credit: @jmillertasirio
-- OEIS A231725 (finite computations in the entry): k ≤ 71 is sharp on 4…320.

namespace ExponentialPrime

-- Retain the Lucas verifier from @KoaOkano, adapted there from @vavo's
-- oeis-a224030.R1.H2.R1.H2.R1.H1. Reuse their trees for the largest primes.
-- Here the exponent bound is 72 bits and small leaves use Nat.minFac.
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let x := mpow n a k (e/2)
    (if e%2 = 0 then x*x else x*x*a) % n

private lemma mpow_eq (n a k e : ℕ) (h : e < 2^k) :
    (mpow n a k e : ZMod n) = (a : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, mpow, pow_zero, Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [mpow, ZMod.natCast_mod]
    split <;> simp only [Nat.cast_mul, ih _ (by omega : e/2 < 2^k), ← pow_add]
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

private def small (n : ℕ) : Bool := decide (2 ≤ n ∧ n.minFac = n)

private lemma small_ok (n : ℕ) (h : small n = true) : n.Prime :=
  Nat.prime_def_minFac.mpr (of_decide_eq_true h)

private inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

private def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^72) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 72 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 72 ((n-1)/f.1) % n ≠ 1)

private theorem check_ok (k n : ℕ) (t : Cert) (h : checkP k n t = true) : n.Prime := by
  induction k generalizing n t with
  | zero => simp [checkP] at h
  | succ k ih =>
    cases t with
    | s => exact small_ok n h
    | c a fs =>
      simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hn, bound⟩, prod⟩, full⟩, sub⟩ := h
      apply lucas_primality n (a : ZMod n)
      · rw [← mpow_eq n a 72 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 72 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he

-- Apart from five large exponents we can test the primality of the
-- proposed value directly. The prime still depends on n, not only on k.
private def tree (k : ℕ) : Cert :=
  if k = 30 then (c 3 [(2,3,s),(43,1,s),(743,1,s),(4201,1,s)]) else
  if k = 33 then (c 3 [(2,3,s),(1087,1,s),(987803,1,(c 2 [(2,1,s),(17,2,s),(1709,1,s)]))]) else
  if k = 53 then (c 2 [(2,1,s),(5,1,s),(19,1,s),(37987,1,(c 5 [(2,1,s),(3,1,s),(13,1,s),(487,1,s)])),(1247961457,1,(c 5 [(2,4,s),(3,2,s),(7,1,s),(37,1,s),(33461,1,(c 3 [(2,2,s),(5,1,s),(7,1,s),(239,1,s)]))]))]) else
  if k = 57 then (c 2 [(2,1,s),(3,1,s),(24019198012642667,1,(c 2 [(2,1,s),(331,1,s),(36282776454143,1,(c 5 [(2,1,s),(31,1,s),(53,1,s),(499,1,s),(1439,1,s),(15377,1,s)]))]))]) else
  if k = 71 then (c 2 [(2,2,s),(13,1,s),(80281561121,1,(c 3 [(2,5,s),(5,1,s),(97,1,s),(733,1,s),(7057,1,s)])),(565601483,1,(c 2 [(2,1,s),(282800741,1,(c 2 [(2,2,s),(5,1,s),(457,1,s),(30941,1,(c 2 [(2,2,s),(5,1,s),(7,1,s),(13,1,s),(17,1,s)]))]))]))]) else
  s

-- Seven bits per n, starting at n = 4.
private def data : ℕ :=
  0x30c2420518043050404301040c1010c0c103101c2031c1420b0804309041c5070c0ca010c041050404203040c5010c04121041c201100c1051404703042c2010c0c10508343031004201041410508046030404501040c101080c10310142030c2c201082410508143030c2440114041050404501040c10b140c30308042010414107080430304d46010c0c101081c1031004203043c701080410504143033c0c201180410904142010c0c1010c1c103091c2031014a0508043170404801040c10120041030404203040c207080440b042c2010c0c10114e41032c042010414101080c1030804301042c105080440304146010c0c10108041030404203040c401080410504142010c0c10114041030404201040c101

private def choice (n : ℕ) := (data >>> (7*(n-4))) &&& 127

private def valid (n : ℕ) :=
  let k := choice n
  decide (0 < k ∧ k < n ∧ k ≤ 71) && checkP 16 (n+k+2^k) (tree k)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem checked : (List.range' 4 317).all valid = true := by decide +kernel

theorem bounded {n : ℕ} (lo : 3 < n) (hi : n ≤ 320) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k ≤ 71 ∧ (n+k+2^k).Prime := by
  have h := List.all_eq_true.mp checked n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1.1, h.1.2.1, h.1.2.2, check_ok _ _ _ h.2⟩

-- A proper divisor for each smaller candidate, indexed by k.
private def factors : ℕ :=
  0x80180203a008028020060081780200a0080180200e00803802006008068029520080180289e008ba8020060080880209e008018020260089c802006008028020da0080180200a008598020060080380200e008018020160080280200600805800

private def divisor (k : ℕ) := (factors >>> (11*k)) &&& 2047

theorem sharp {k : ℕ} (lo : 0 < k) (hp : (118+k+2^k).Prime) : 71 ≤ k := by
  by_contra! h
  have bad : (List.range' 1 70).all (fun j => decide (divisor j ∣ 118+j+2^j ∧
      2 ≤ divisor j ∧ divisor j < 118+j+2^j)) = true := by decide +kernel
  obtain ⟨a, b, d⟩ := of_decide_eq_true (List.all_eq_true.mp bad k
    (List.mem_range'_1.mpr ⟨lo, by omega⟩))
  exact Nat.not_prime_of_dvd_of_lt a b d hp

end ExponentialPrime

theorem OMA.solution : OMA.R_oeis_a231725_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨k, a, b, _, hp⟩ := ExponentialPrime.bounded lo (by omega : n ≤ 320)
  exact ⟨k, a, b, hp⟩
