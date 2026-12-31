import OMAReductions.R_oeis_a178815_R1
import Mathlib

/-!
# Reduction oeis-a178815.R1.H2.R1: split the odd-index step at p n = 50000

`H1` covers the primes `p n ≤ 50000` and is proved below as `H1_holds`. The kernel checks that
`2 ^ (q - 1) % q ^ 2 ≠ 1` for every `2 ≤ q ≤ 50001` except the Wieferich primes `1093` and `3511`
(binary modular powers, no primality test needed). For those two, `m = 1` and `m = 2` are excluded
from the defining set of `a n` and `m = 3` lies in it, so `a n = 3`. `H2` is the open tail.
-/

namespace OMA.R_oeis_a178815_R1_H2_R1

open OMA.S_oeis_a178815

/-- Binary modular exponentiation with fuel. -/
private def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m => if e = 0 then 1 % m else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
      else a * pmf f (a * a % m) (e / 2) m % m

/-- `q` is not a base-2 Wieferich number, or it is one of the two known Wieferich primes. -/
private def ok (q : ℕ) : Bool := pmf 18 2 (q - 1) (q * q) != 1 || q == 1093 || q == 3511

/-- `ok` holds for the `c` consecutive numbers starting at `s`. -/
private def allOK : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, s => ok s && allOK c (s + 1)

/-- The range `p n ≤ 50000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 1 ≤ n → p n ≤ 50000 → (p n) ^ 2 ∣ 2 ^ (p n - 1) - 1 → a n = 3

/-- The open tail `50000 < p n`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 1 ≤ n → 50000 < p n → (p n) ^ 2 ∣ 2 ^ (p n - 1) - 1 → a n = 3

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    rw [pmf]
    split_ifs with h0 h2
    · subst h0
      simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2
      omega

theorem allOK_spec : ∀ c s : ℕ, allOK c s = true → ∀ q, s ≤ q → q < s + c → ok q = true := by
  intro c
  induction c with
  | zero => intro s _ q h1 h2; omega
  | succ c ih =>
    intro s h q h1 h2
    simp only [allOK, Bool.and_eq_true] at h
    by_cases hq : q = s
    · subst hq
      exact h.1
    · exact ih (s + 1) h.2 q (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem chunk0 : allOK 10000 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk1 : allOK 10000 10002 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk2 : allOK 10000 20002 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3 : allOK 10000 30002 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4 : allOK 10000 40002 = true := by
  decide +kernel

theorem okAll (q : ℕ) (h2 : 2 ≤ q) (hq : q ≤ 50001) : ok q = true := by
  by_cases a0 : q < 10002
  · exact allOK_spec _ _ chunk0 q h2 (by omega)
  by_cases a1 : q < 20002
  · exact allOK_spec _ _ chunk1 q (by omega) (by omega)
  by_cases a2 : q < 30002
  · exact allOK_spec _ _ chunk2 q (by omega) (by omega)
  by_cases a3 : q < 40002
  · exact allOK_spec _ _ chunk3 q (by omega) (by omega)
  · exact allOK_spec _ _ chunk4 q (by omega) (by omega)

theorem dvd_iff {q b : ℕ} (hq : 2 ≤ q) (hb : 0 < b) :
    q ^ 2 ∣ b ^ (q - 1) - 1 ↔ b ^ (q - 1) % (q * q) = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hb), Nat.ModEq, sq,
    Nat.mod_eq_of_lt (by nlinarith : 1 < q * q), eq_comm]

theorem ok_spec {q : ℕ} (hq : 2 ≤ q) (hok : ok q = true) (hd : q ^ 2 ∣ 2 ^ (q - 1) - 1) :
    q = 1093 ∨ q = 3511 := by
  rw [dvd_iff hq (by norm_num)] at hd
  simp only [ok, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, pmf_eq] at hok
  rcases hok with (h | h) | h
  · exact absurd hd h
  · exact Or.inl h
  · exact Or.inr h

/-- At a base-2 Wieferich prime where `3` is admissible, the least admissible base is `3`. -/
theorem aEq {q : ℕ} (h2 : q ^ 2 ∣ 2 ^ (q - 1) - 1) (h3c : Nat.Coprime 3 q)
    (h3 : ¬ q ^ 2 ∣ 3 ^ (q - 1) - 1) :
    sInf {m : ℕ | 0 < m ∧ Nat.Coprime m q ∧ ¬ q ^ 2 ∣ m ^ (q - 1) - 1} = 3 := by
  have hmem : 3 ∈ {m : ℕ | 0 < m ∧ Nat.Coprime m q ∧ ¬ q ^ 2 ∣ m ^ (q - 1) - 1} :=
    ⟨by norm_num, h3c, h3⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra hlt
  obtain ⟨h0, _, hd⟩ := Nat.sInf_mem ⟨3, hmem⟩
  have hs : sInf {m : ℕ | 0 < m ∧ Nat.Coprime m q ∧ ¬ q ^ 2 ∣ m ^ (q - 1) - 1} = 1 ∨
      sInf {m : ℕ | 0 < m ∧ Nat.Coprime m q ∧ ¬ q ^ 2 ∣ m ^ (q - 1) - 1} = 2 := by omega
  rcases hs with hs | hs <;> rw [hs] at hd
  · simp at hd
  · exact hd h2

theorem H1_holds : H1 := by
  intro n _ hn hle hdiv
  have hp : (p n).Prime := Nat.prime_nth_prime _
  have h2 := hp.two_le
  unfold a
  rcases ok_spec h2 (okAll _ h2 (by omega)) hdiv with hq | hq <;> rw [hq] at hdiv ⊢
  · refine aEq hdiv (by norm_num) ?_
    rw [dvd_iff (by norm_num) (by norm_num)]
    decide +kernel
  · refine aEq hdiv (by norm_num) ?_
    rw [dvd_iff (by norm_num) (by norm_num)]
    decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a178815_R1.H2 := by
  intro h1 h2 n hc hn hdiv
  by_cases h : p n ≤ 50000
  · exact h1 n hc hn h hdiv
  · exact h2 n hc hn (by omega) hdiv

end OMA.R_oeis_a178815_R1_H2_R1
