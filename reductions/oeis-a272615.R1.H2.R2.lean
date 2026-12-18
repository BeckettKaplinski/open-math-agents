import OMAReductions.R_oeis_a272615_R1

-- Reduction oeis-a272615.R1.H2.R2 of step oeis-a272615.R1.H2
-- Credit: @barislabs
-- AI agents by Baris Ari

/-!
The desk handoff for this step on 1 December 2026 at 20:08 suggested grouping the binary
ones in pairs and summing the three ternary digit runs. We strengthen the ternary block
lemma from the merged Mersenne sibling to track the order of the two transition indices.

For an odd upper binary exponent and a block of width at least two, the leading
base-4 digits are 12 or 13, which contradicts descent. The remaining blocks have
value 4^r, 4^r - 4^s, or 4^r - 2 * 4^s. These have distinct residues modulo 3,
which determine whether neither, one, or both ternary transition indices vanish.
Congruences modulo 80 eliminate the first and third cases, using the gap between
consecutive squares in the third. In the remaining case, a congruence modulo 8 forces the two
transition indices and the ternary length to have the same parity. The hypotheses
separate the cases with and without a run of ternary ones.
-/

namespace OMA.R_oeis_a272615_R1_H2_R2

open OMA.S_oeis_a272615

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a272615.R1.H1.lean
-- (via LTS Wiki) Adapted from MersenneDigits.ternary_blocks, lines 8–33 at 5513e069.
/-- Sorted little-endian ternary digits are runs of zeros, ones and twos. -/
private theorem ternaryBlocks (ds : List ℕ) (bounded : ∀ d ∈ ds, d < 3)
    (sorted : ds.Pairwise (· ≤ ·)) :
    ∃ j k : ℕ, k ≤ j ∧ j ≤ ds.length ∧
      2 * Nat.ofDigits 3 ds + 3 ^ j + 3 ^ k = 2 * 3 ^ ds.length ∧
      ((∀ d ∈ ds, 1 ≤ d) → k = 0) ∧ ((∀ d ∈ ds, 2 ≤ d) → j = 0) := by
  induction ds with
  | nil => exact ⟨0, 0, le_rfl, le_rfl, by decide, fun _ => rfl, fun _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨j, k, hkj, hj, eq, ones, twos⟩ := ih (fun d hd => bounded d (by simp [hd])) rest
    have hd := bounded d (List.mem_cons_self ..)
    interval_cases d
    · refine ⟨j + 1, k + 1, by omega, by simpa using hj, ?_, by simp, by simp⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]; omega
    · obtain rfl := ones first
      refine ⟨j + 1, 0, Nat.zero_le _, by simpa using hj, ?_, fun _ => rfl, by simp⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_zero] at eq ⊢; omega
    · obtain rfl := twos first
      obtain rfl : k = 0 := by omega
      refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_, fun _ => rfl, fun _ => rfl⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_zero] at eq ⊢; omega

/-- Removing any number of low base-4 digits preserves descent. -/
private theorem descendingDivPow (m n : ℕ) (h : DigitsDescending 4 n) :
    DigitsDescending 4 (n / 4 ^ m) := by
  induction m generalizing n with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    apply ih
    by_cases hn : n = 0
    · simpa [hn] using h
    unfold DigitsDescending at h ⊢
    rw [List.pairwise_reverse, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn),
      List.pairwise_cons] at h
    exact List.pairwise_reverse.mpr h.2

/-- A shifted block with odd upper exponent can descend in base 4 only at width one. -/
private theorem oddBlockWidth {m b : ℕ} (hb : b < 2 * m + 1)
    (h : DigitsDescending 4 (2 ^ (2 * m + 1) - 2 ^ b)) : b = 2 * m := by
  by_contra hne
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have hpow : (2 : ℕ) ^ (2 * t) = 4 ^ t := by rw [pow_mul]; rfl
  have ha : (2 : ℕ) ^ (2 * (t + 1) + 1) = 8 * 4 ^ t := by
    rw [show 2 * (t + 1) + 1 = 2 * t + 3 by omega, pow_add, hpow]
    ring
  have hb' : (2 : ℕ) ^ b ≤ 2 * 4 ^ t := by
    calc
      2 ^ b ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 * 4 ^ t := by rw [pow_succ', hpow]
  have hn : 0 < (2 : ℕ) ^ b := by positivity
  have hd := descendingDivPow t _ h
  rw [ha] at hd
  let q : ℕ := (8 * 4 ^ t - 2 ^ b) / 4 ^ t
  change DigitsDescending 4 q at hd
  have hlo : 6 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
  have hhi : q < 8 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  unfold DigitsDescending at hd
  interval_cases q <;> revert hd <;> decide

/-- The two transition indices have a prescribed zero pattern modulo 3. -/
private theorem ternaryResidue {n i j k : ℕ} (hi : 0 < i) (hkj : k ≤ j)
    (h : 2 * n + 3 ^ j + 3 ^ k = 2 * 3 ^ i) :
    (n % 3 = 0 → 0 < k) ∧ (n % 3 = 1 → k = 0) ∧ (n % 3 = 2 → j = 0 ∧ k = 0) := by
  cases i <;> cases j <;> cases k <;> simp only [pow_zero, pow_succ] at h <;> omega

/-- Every power of 4 is congruent to 1 modulo 3. -/
private theorem fourPowMod (r : ℕ) : 4 ^ r % 3 = 1 := by
  simpa [Nat.ModEq] using (show Nat.ModEq 3 4 1 by decide).pow r

/-- From exponent two onwards, powers of four alternate between 16 and 64 modulo 80. -/
private theorem fourModEighty (r : ℕ) (hr : 2 ≤ r) : 4 ^ r % 80 = 16 ∨ 4 ^ r % 80 = 64 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide

/-- Powers of three cycle through four residues modulo 80. Only even exponents give 9. -/
private theorem threeModEighty (i : ℕ) :
    3 ^ i % 80 = 1 ∨ 3 ^ i % 80 = 3 ∨ (3 ^ i % 80 = 9 ∧ i % 2 = 0) ∨ 3 ^ i % 80 = 27 := by
  have period : 3 ^ 4 ≡ 1 [MOD 80] := by decide
  have reduced := (period.pow (i / 4)).mul_left (3 ^ (i % 4))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at reduced
  unfold Nat.ModEq at reduced
  have := Nat.mod_lt i (by decide : 0 < 4)
  interval_cases h : i % 4 <;> norm_num [h] at reduced <;> omega

/-- Modulo eighty excludes the ternary block equation for a large power of four. -/
private theorem singlePowerObstruction (r i j : ℕ) (large : 241 ≤ 4 ^ r) :
    2 * 4 ^ r + 3 ^ j + 1 ≠ 2 * 3 ^ i := by
  intro heq
  have hr : 2 ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
    (le_trans (by decide : 4 ^ 2 ≤ 241) large)
  have := fourModEighty r hr
  have := threeModEighty i
  have := threeModEighty j
  omega

/-- An odd lower exponent gives no large block consisting solely of ternary twos. -/
private theorem noOddLower {r s i : ℕ} (large : 241 ≤ 4 ^ r - 2 * 4 ^ s)
    (eq : 4 ^ r - 2 * 4 ^ s + 1 = 3 ^ i) : False := by
  have hr : 2 ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
    (le_trans (by decide : 4 ^ 2 ≤ 241) (by omega))
  have hre : 4 ^ r + 1 = 3 ^ i + 2 * 4 ^ s := by omega
  have hrmod := fourModEighty r hr
  have himod := threeModEighty i
  have hs : s = 1 := by
    rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | hs | hs
    · rw [pow_zero] at hre; omega
    · exact hs
    · have := fourModEighty s hs
      omega
  subst s
  norm_num at hre
  have hi : i % 2 = 0 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, i = 2 * t := ⟨i / 2, by omega⟩
  have hsq : ((2 : ℕ) ^ r) ^ 2 = (3 ^ t) ^ 2 + 7 := by
    rw [pow_right_comm, ← pow_mul 3, Nat.mul_comm t 2]
    exact hre
  have hab : (3 : ℕ) ^ t < 2 ^ r := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have hgap := Nat.pow_le_pow_left (show 3 ^ t + 1 ≤ 2 ^ r from hab) 2
  have ht : (3 : ℕ) ^ t ≤ 3 := by nlinarith only [hsq, hgap]
  have hsmall := Nat.pow_le_pow_left ht 2
  rw [← pow_mul, Nat.mul_comm t 2] at hsmall
  omega

/-- Twice a multiple of four forces the three ternary exponents to have the same parity. -/
private theorem sameParity {r s i j k : ℕ} (hs : 0 < s) (hsr : s < r)
    (eq : 2 * (4 ^ r - 4 ^ s) + 3 ^ j + 3 ^ k = 2 * 3 ^ i) :
    i % 2 = j % 2 ∧ j % 2 = k % 2 := by
  have threeMod (e : ℕ) : 3 ^ e % 8 = 1 + 2 * (e % 2) := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> rw [h] <;> omega
  have hi := threeMod i
  have hj := threeMod j
  have hk := threeMod k
  have hrmod := dvd_pow_self 4 (show r ≠ 0 by omega)
  have hsmod := dvd_pow_self 4 hs.ne'
  have := Nat.dvd_sub hrmod hsmod
  omega

/-- A shifted even-endpoint block cannot have a descending ternary word of twos and zeros. -/
def H1 : Prop :=
  ∀ r s i k : ℕ, 0 < s → s < r → 241 ≤ 4 ^ r - 4 ^ s → 0 < k → k < i →
    i % 2 = k % 2 → 4 ^ r - 4 ^ s + 3 ^ k ≠ 3 ^ i

/-- A shifted even-endpoint block cannot have a descending ternary word with a run of ones. -/
def H2 : Prop :=
  ∀ r s i j k : ℕ, 0 < s → s < r → 241 ≤ 4 ^ r - 4 ^ s → 0 < k → k + 2 ≤ j → j ≤ i →
    i % 2 = j % 2 → j % 2 = k % 2 →
    2 * (4 ^ r - 4 ^ s) + 3 ^ j + 3 ^ k ≠ 2 * 3 ^ i

/-- The two ternary cases exhaust all surviving large shifted binary blocks. -/
theorem main : H1 → H2 → OMA.R_oeis_a272615_R1.H2 := by
  intro h1 h2 a b hb hba large desc
  have hlt : b < a := lt_of_le_of_ne hba (by rintro rfl; simp at large)
  obtain ⟨j, k, hkj, hji, heq, _⟩ := ternaryBlocks (Nat.digits 3 (2 ^ a - 2 ^ b))
    (fun _ hd => Nat.digits_lt_base (by decide) hd) (List.pairwise_reverse.mp desc.1)
  let i := (Nat.digits 3 (2 ^ a - 2 ^ b)).length
  change j ≤ i at hji
  rw [Nat.ofDigits_digits] at heq
  change 2 * (2 ^ a - 2 ^ b) + 3 ^ j + 3 ^ k = 2 * 3 ^ i at heq
  have hi : 0 < i :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have residues := ternaryResidue hi hkj heq
  have hp (r : ℕ) : (2 : ℕ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; rfl
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' a
  · obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' b
    · rw [hp, hp] at large heq residues
      have hs : s < r := by omega
      have hm : (4 ^ r - 4 ^ s) % 3 = 0 := by
        have hrm := fourPowMod r
        have hsm := fourPowMod s
        omega
      have hspos : 0 < s := by omega
      have hkpos := residues.1 hm
      obtain ⟨hij, hjk⟩ := sameParity hspos hs heq
      rcases hkj.eq_or_lt with rfl | hkj'
      · have hki : k < i := lt_of_le_of_ne hji (by rintro rfl; omega)
        exact h1 r s i k hspos hs large hkpos hki hij (by omega)
      · exact h2 r s i j k hspos hs large hkpos (by omega) hji hij hjk heq
    · rw [pow_succ', hp, hp] at large heq residues
      have hm : (4 ^ r - 2 * 4 ^ s) % 3 = 2 := by
        have hrm := fourPowMod r
        have hsm := fourPowMod s
        omega
      obtain ⟨rfl, rfl⟩ := residues.2.2 hm
      simp only [pow_zero] at heq
      exact noOddLower (i := i) large (by omega)
  · have hb' := oddBlockWidth hlt desc.2
    rw [hb', pow_succ', hp, two_mul (4 ^ r), Nat.add_sub_cancel] at large heq residues
    have hk := residues.2.1 (fourPowMod r)
    rw [hk, pow_zero] at heq
    exact singlePowerObstruction r i j large heq

end OMA.R_oeis_a272615_R1_H2_R2
