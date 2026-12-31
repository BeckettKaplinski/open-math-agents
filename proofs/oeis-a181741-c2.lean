import OMAStatements.S_oeis_a181741_c2

open OMA.S_oeis_a181741_c2
open Finset

namespace A181741Proof

private lemma ones_step (x : ℕ) : ones x = ones (x / 2) + x % 2 := by
  by_cases hx : x = 0
  · simp [hx]
  unfold ones
  rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hx)]
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h <;>
    simp [h]

private lemma ones_pos {x : ℕ} (hx : 0 < x) : 0 < ones x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [ones_step]
    by_cases h : x / 2 = 0
    · omega
    · have := ih (x / 2) (by omega) (by omega)
      omega

private lemma pow_of_one {x : ℕ} (hx : ones x = 1) : ∃ k : ℕ, x = 2 ^ k := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have xpos : 0 < x := by
      by_contra! hz
      simp [show x = 0 by omega, ones] at hx
    rw [ones_step] at hx
    by_cases h : x % 2 = 0
    · obtain ⟨k, hk⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      rw [pow_succ]
      omega
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      by_contra hne
      have := ones_pos (x := x / 2) (by omega)
      omega

private lemma ones_pow (k : ℕ) : ones (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ones_step]
    simp [ih]

/-- x 和 y 在补足到 t 位后逐位互补。 -/
private lemma complement {x y t : ℕ} (h : x + y + 1 = 2 ^ t) :
    ones x + ones y = t := by
  induction t generalizing x y with
  | zero =>
    rw [pow_zero] at h
    simp [show x = 0 by omega, show y = 0 by omega, ones]
  | succ t ih =>
    rw [pow_succ] at h
    have hhalf := ih (x := x / 2) (y := y / 2) (by omega)
    rw [ones_step x, ones_step y]
    omega

/-- 在 n+1 位中有 n 个 1 时，补数的唯一一个 1 标出了缺位。 -/
private lemma missing_bit {x n : ℕ} (hlt : x < 2 ^ (n + 1)) (hx : ones x = n) :
    ∃ k : ℕ, x + 2 ^ k + 1 = 2 ^ (n + 1) := by
  let y := 2 ^ (n + 1) - x - 1
  have he : x + y + 1 = 2 ^ (n + 1) := by dsimp [y]; omega
  have hc := complement he
  obtain ⟨k, hk⟩ := pow_of_one (x := y) (by omega)
  exact ⟨k, hk ▸ he⟩

private lemma binary_length (x : ℕ) : (Nat.digits 2 x).length = ones x + zeros x := by
  have hd : ∀ d ∈ Nat.digits 2 x, d < 2 := fun _ h => Nat.digits_lt_base (by decide) h
  unfold ones zeros
  generalize Nat.digits 2 x = ds at *
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hh := hd d (by simp)
    have ht := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
      simp <;> omega

private lemma binary_iff (x : ℕ) : IsA089633 x ↔ x < 2 ^ (ones x + 1) := by
  rw [← Nat.digits_length_le_iff (by decide : 1 < 2), binary_length]
  unfold IsA089633
  omega

private lemma two_le_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ (2 : ℕ) ^ k := by
  simpa using (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).monotone hk

/-- 截止到 2^(n+1) - 2 之前，缺位 k 恰能取 1 到 n。
    k = n 时，缺失的是补上的最高位。 -/
private lemma row_card (n : ℕ) :
    ((range (2 ^ (n + 1) - 2)).filter (fun j => ones j = n)).card = n := by
  have mono : StrictMono (fun k : ℕ => (2 : ℕ) ^ k) := pow_right_strictMono₀ (by decide)
  have bound (k : ℕ) (hk : k ∈ Icc 1 n) : 2 ^ k < 2 ^ (n + 1) := by
    exact mono (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  symm
  calc
    n = (Icc 1 n).card := by simp
    _ = _ := by
      refine card_bij (fun k _ => 2 ^ (n + 1) - 2 ^ k - 1) ?_ ?_ ?_
      · intro k hk
        have hlt := bound k hk
        have hlo := two_le_pow (mem_Icc.mp hk).1
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        have h := complement (x := 2 ^ (n + 1) - 2 ^ k - 1) (y := 2 ^ k)
          (t := n + 1) (by omega)
        rw [ones_pow] at h
        omega
      · intro i hi j hj he
        have hi' := bound i hi
        have hj' := bound j hj
        apply mono.injective
        change (2 : ℕ) ^ i = 2 ^ j
        omega
      · intro x hx
        obtain ⟨hlt, hones⟩ := mem_filter.mp hx
        rw [mem_range] at hlt
        obtain ⟨k, hk⟩ := missing_bit (by omega) hones
        have hkpos : 1 ≤ k := by
          by_contra! h
          rw [show k = 0 by omega, pow_zero] at hk
          omega
        have hklt : k < n + 1 := mono.lt_iff_lt.mp (by change 2 ^ k < (2 : ℕ) ^ (n + 1); omega)
        exact ⟨k, mem_Icc.mpr ⟨hkpos, by omega⟩, by omega⟩

/-- 利用行的精确大小，把按升序取前 n 项的条件化为一个严格上界。 -/
private lemma row_iff (m : ℕ) : IsA081118 m ↔ m + 2 < 2 ^ (ones m + 1) := by
  let b := 2 ^ (ones m + 1) - 2
  let S := fun a => (range a).filter (fun j => ones j = ones m)
  have hc : (S b).card = ones m := row_card (ones m)
  have hmono : Monotone S := fun _ _ h => filter_subset_filter _ (range_mono h)
  constructor
  · rintro ⟨_, hr⟩
    by_contra! h
    have hbm : b ≤ m := by dsimp [b]; omega
    have hle := card_le_card (hmono hbm)
    rw [hc] at hle
    exact (not_lt_of_ge hle) hr
  · intro h
    have hmb : m < b := by dsimp [b]; omega
    have hlt : (S m).card < (S b).card := by
      apply card_lt_card
      refine ⟨hmono hmb.le, fun hsub => ?_⟩
      have hm : m ∈ S b := mem_filter.mpr ⟨mem_range.mpr hmb, rfl⟩
      exact (lt_irrefl m) (mem_range.mp (mem_filter.mp (hsub hm)).1)
    rw [hc] at hlt
    exact ⟨by omega, hlt⟩

private lemma form_iff (p : ℕ) :
    IsA181741 p ↔ p.Prime ∧ p + 2 < 2 ^ (ones p + 1) := by
  unfold IsA181741
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨t, k, hk, he⟩
    have hz : (p : ℤ) + 2 ^ k + 1 = 2 ^ t := by omega
    have hn : p + 2 ^ k + 1 = 2 ^ t := by exact_mod_cast hz
    have ht := complement hn
    rw [ones_pow] at ht
    rw [ht]
    have := two_le_pow hk
    omega
  · intro h
    obtain ⟨k, hk⟩ := missing_bit (x := p) (n := ones p) (by omega) rfl
    refine ⟨ones p + 1, k, ?_, ?_⟩
    · by_contra! hzero
      rw [show k = 0 by omega, pow_zero] at hk
      omega
    · have hz : (p : ℤ) + 2 ^ k + 1 = 2 ^ (ones p + 1) := by exact_mod_cast hk
      omega

private lemma prime_binary_iff (p : ℕ) :
    IsA181741 p ↔ (p.Prime ∧ IsA089633 p) ∧ p ≠ 2 := by
  rw [form_iff, binary_iff]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨⟨hp, by omega⟩, ?_⟩
    rintro rfl
    rw [show ones 2 = 1 by decide] at h
    norm_num at h
  · rintro ⟨⟨hp, h⟩, hne⟩
    obtain ⟨k, hk⟩ := missing_bit h rfl
    refine ⟨hp, ?_⟩
    have hkpos : 1 ≤ k := by
      by_contra! hzero
      have hodd := hp.eq_two_or_odd.resolve_left hne
      rw [show k = 0 by omega, pow_zero, pow_succ] at hk
      omega
    have := two_le_pow hkpos
    omega

end A181741Proof

open A181741Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a181741_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    change IsA181741 p ↔ p.Prime ∧ IsA081118 p
    rw [form_iff, row_iff]
  · ext p
    exact prime_binary_iff p
  · exact ⟨Nat.prime_two, show zeros 2 ≤ 1 by decide⟩
