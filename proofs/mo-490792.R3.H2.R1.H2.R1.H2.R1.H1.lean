import OMAReductions.R_mo_490792_R3_H2_R1_H2_R1_H2_R1

/-!
# A base-seven obstruction for the Leyland numbers n^6 + 6^n

We check the first disjunct directly. The check applies to both signs in
the preceding reduction, without assumptions on the prime divisors of P.
For all odd multiples of seven in (5000, 10000] prime to three and in
the indicated classes modulo five, the square of 7^(P / 4) is not -1.

The digit induction is adapted from the octal evaluation lemma in
reductions/mo-490792.R3.H2.R1.H2.R1.lean. Here each step reads a base-16
digit and reduces after each squaring. The exponent bound is part of
the calculation. All tests are checked by kernel reduction.
-/

namespace LeylandSeven

def liftDigit (m a d : ℕ) : ℕ :=
  let b := a ^ 2 % m
  let c := b ^ 2 % m
  let f := c ^ 2 % m
  (f ^ 2 * 7 ^ d) % m

def evalPower (m k e : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i a =>
    liftDigit m a (e / 16 ^ (k - (i + 1)) % 16)) k

def rejects (n : ℕ) : Bool :=
  let m := n ^ 6 + 6 ^ n
  let k := (2*n+2)/3
  let e := m / 4
  decide (e < 16 ^ k) && decide ((evalPower m k e ^ 2 + 1) % m ≠ 0)

def relevant (n : ℕ) : Bool :=
  (n % 5 == 0 || n % 5 == 1 || n % 5 == 4) && n % 3 != 0

def block (start count : ℕ) : Bool :=
  (List.range count).all fun j =>
    let n := 14 * (start+j) + 7
    !relevant n || rejects n

theorem liftDigit_cast (m a d : ℕ) :
    (liftDigit m a d : ZMod m) = (a : ZMod m)^16 * 7^d := by
  simp only [liftDigit, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul]

theorem evalPower_cast (m k e : ℕ) (hk : e < 16 ^ k) :
    (evalPower m k e : ZMod m) = (7 : ZMod m)^e := by
  unfold evalPower
  suffices H : ∀ j ≤ k, ((Nat.rec (motive := fun _ => ℕ) 1 (fun i a =>
      liftDigit m a (e / 16 ^ (k - (i + 1)) % 16)) j : ℕ) : ZMod m) =
        (7 : ZMod m)^(e / 16 ^ (k-j)) by
    simpa using H k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp [Nat.div_eq_of_lt hk]
  | succ i ih =>
    intro hi
    dsimp only
    rw [liftDigit_cast, ih (by omega), ← pow_mul, ← pow_add]
    congr 1
    rw [show k - i = k - (i+1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

theorem rejects_sound (n : ℕ) (h : rejects n = true) :
    let m := n^6 + 6^n
    ((7 : ZMod m)^(m / 4))^2 ≠ -1 := by
  let m := n^6 + 6^n
  let k := (2*n+2)/3
  let v := evalPower m k (m / 4)
  have hv : m / 4 < 16 ^ k ∧ (v^2 + 1) % m ≠ 0 := by
    simpa only [rejects, Bool.and_eq_true, decide_eq_true_eq, v, m, k] using h
  change ((7 : ZMod m)^(m / 4))^2 ≠ -1
  intro he
  apply hv.2
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ m).mp
  have hpow : (v : ZMod m) = (7 : ZMod m)^(m/4) := evalPower_cast m k _ hv.1
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hpow, he, neg_add_cancel]

def Run (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → relevant (14*j+7) = true → rejects (14*j+7) = true

theorem block_sound (lo len : ℕ) (h : block lo len = true) : Run lo (lo + len) := by
  intro j h₁ h₂ hj
  unfold block at h
  have hx := List.all_eq_true.mp h (j-lo) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le h₁, hj] using hx

theorem join {lo mid hi : ℕ} (a : Run lo mid) (b : Run mid hi) : Run lo hi := by
  intro j h₁ h₂
  by_cases h : j < mid
  · exact a j h₁ h
  · exact b j (by omega) h₂

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test357 : PLift (block 357 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test364 : PLift (block 364 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test371 : PLift (block 371 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test378 : PLift (block 378 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test385 : PLift (block 385 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test392 : PLift (block 392 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test399 : PLift (block 399 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test406 : PLift (block 406 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test413 : PLift (block 413 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test420 : PLift (block 420 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test427 : PLift (block 427 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test434 : PLift (block 434 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test441 : PLift (block 441 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test448 : PLift (block 448 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test455 : PLift (block 455 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test462 : PLift (block 462 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test469 : PLift (block 469 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test476 : PLift (block 476 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test483 : PLift (block 483 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test490 : PLift (block 490 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test497 : PLift (block 497 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test504 : PLift (block 504 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test511 : PLift (block 511 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test518 : PLift (block 518 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test525 : PLift (block 525 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test532 : PLift (block 532 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test539 : PLift (block 539 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test546 : PLift (block 546 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test553 : PLift (block 553 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test560 : PLift (block 560 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test567 : PLift (block 567 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test574 : PLift (block 574 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test581 : PLift (block 581 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test588 : PLift (block 588 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test595 : PLift (block 595 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test602 : PLift (block 602 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test609 : PLift (block 609 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test616 : PLift (block 616 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test623 : PLift (block 623 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test630 : PLift (block 630 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test637 : PLift (block 637 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test644 : PLift (block 644 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test651 : PLift (block 651 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test658 : PLift (block 658 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test665 : PLift (block 665 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test672 : PLift (block 672 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test679 : PLift (block 679 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test686 : PLift (block 686 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test693 : PLift (block 693 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test700 : PLift (block 700 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def test707 : PLift (block 707 7 = true) := ⟨by decide +kernel⟩

theorem checked : Run 357 714 :=
  (join
    (join
      (join
        (join
          (join
            (block_sound 357 7 test357.down)
            (join
              (block_sound 364 7 test364.down)
              (block_sound 371 7 test371.down)))
          (join
            (block_sound 378 7 test378.down)
            (join
              (block_sound 385 7 test385.down)
              (block_sound 392 7 test392.down))))
        (join
          (join
            (block_sound 399 7 test399.down)
            (join
              (block_sound 406 7 test406.down)
              (block_sound 413 7 test413.down)))
          (join
            (block_sound 420 7 test420.down)
            (join
              (block_sound 427 7 test427.down)
              (block_sound 434 7 test434.down)))))
      (join
        (join
          (join
            (block_sound 441 7 test441.down)
            (join
              (block_sound 448 7 test448.down)
              (block_sound 455 7 test455.down)))
          (join
            (block_sound 462 7 test462.down)
            (join
              (block_sound 469 7 test469.down)
              (block_sound 476 7 test476.down))))
        (join
          (join
            (block_sound 483 7 test483.down)
            (join
              (block_sound 490 7 test490.down)
              (block_sound 497 7 test497.down)))
          (join
            (join
              (block_sound 504 7 test504.down)
              (block_sound 511 7 test511.down))
            (join
              (block_sound 518 7 test518.down)
              (block_sound 525 7 test525.down))))))
    (join
      (join
        (join
          (join
            (block_sound 532 7 test532.down)
            (join
              (block_sound 539 7 test539.down)
              (block_sound 546 7 test546.down)))
          (join
            (block_sound 553 7 test553.down)
            (join
              (block_sound 560 7 test560.down)
              (block_sound 567 7 test567.down))))
        (join
          (join
            (block_sound 574 7 test574.down)
            (join
              (block_sound 581 7 test581.down)
              (block_sound 588 7 test588.down)))
          (join
            (join
              (block_sound 595 7 test595.down)
              (block_sound 602 7 test602.down))
            (join
              (block_sound 609 7 test609.down)
              (block_sound 616 7 test616.down)))))
      (join
        (join
          (join
            (block_sound 623 7 test623.down)
            (join
              (block_sound 630 7 test630.down)
              (block_sound 637 7 test637.down)))
          (join
            (block_sound 644 7 test644.down)
            (join
              (block_sound 651 7 test651.down)
              (block_sound 658 7 test658.down))))
        (join
          (join
            (block_sound 665 7 test665.down)
            (join
              (block_sound 672 7 test672.down)
              (block_sound 679 7 test679.down)))
          (join
            (join
              (block_sound 686 7 test686.down)
              (block_sound 693 7 test693.down))
            (join
              (block_sound 700 7 test700.down)
              (block_sound 707 7 test707.down)))))))

theorem excludes (n : ℕ) (lo : 5000 < n) (hi : n ≤ 10000)
    (h7 : 7 ∣ n) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0)
    (h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) :
    let P := n^6 + 6^n
    ((7 : ZMod P)^(P / 4))^2 ≠ -1 := by
  obtain ⟨j, hj, hj', rfl⟩ : ∃ j : ℕ, 357 ≤ j ∧ j < 714 ∧ n = 14*j+7 :=
    ⟨n / 14, by omega, by omega, by omega⟩
  apply rejects_sound
  apply checked j hj hj'
  simpa [relevant, h3, or_assoc] using h5

end LeylandSeven

theorem OMA.solution : OMA.R_mo_490792_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h7 h5 h24
  exact fun _ => Or.inl (LeylandSeven.excludes n lo hi h7 (by omega) (by omega) h5)
