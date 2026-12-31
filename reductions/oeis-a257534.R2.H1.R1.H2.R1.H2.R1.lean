import OMAReductions.R_oeis_a257534_R2_H1_R1_H2_R1
import Mathlib

/-!
# Tightened repdigit interval and 26-digit elimination for 746776 and 746777

Credit: @Rave00
Source: https://github.com/lefttosolve2/open-math-agents/blob/bfedf1476d29bebd37e14527175f32bed464ce8b/reductions/oeis-a257534.R2.H1.R1.lean (via LTS Wiki)

Adapts the suffix recursion from @Deldor14 and the place-value lemmas from @diptobiswas,
and strengthens the prefix-square interval test using tight repdigit remainder bounds
4 * 10^k <= 9 * (n % 10^k) + 4 and 9 * (n % 10^k) + 7 <= 7 * 10^k. This prunes four of the
sixteen loose ten-digit prefixes outright and, paired with the eleven-digit suffix sieve,
eliminates all twenty-one through twenty-six digit candidates (10^20 <= n < 10^26).
-/

namespace OMA.R_oeis_a257534_R2_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a257534 OMA.R_oeis_a257534_R2

private theorem digit_formula (r d j : ℕ) :
    (r + 10^(j + 1) * d)^2 / 10^(j + 1) % 10 = ((r^2 / 10^(j + 1)) % 10 + 2 * (r % 10) * d) % 10 := by
  let M := 10^(j + 1)
  have hp : 0 < M := by positivity
  change (r + M * d)^2 / M % 10 = (r^2 / M % 10 + 2 * (r % 10) * d) % 10
  rw [show (r + M * d)^2 = r^2 + (2 * r * d + M * d^2) * M by ring, Nat.add_mul_div_right _ _ hp]
  simp [M, pow_succ, Nat.add_mod, Nat.mul_mod]

private theorem mod_repdigit_bounds {n : ℕ} (hr : P1 n) :
    ∀ k : ℕ, 10^k ≤ n → 4 * 10^k ≤ 9 * (n % 10^k) + 4 ∧ 9 * (n % 10^k) + 7 ≤ 7 * 10^k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, Nat.mod_one]
    omega
  | succ k ih =>
    intro hk
    have hk0 : 10^k ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ k)).trans hk
    have ihb := ih hk0
    have hd := hr.1 _ (at_place hk0)
    have hmod : n % 10^(k + 1) = n % 10^k + 10^k * (n / 10^k % 10) := by
      rw [pow_succ]
      exact Nat.mod_mul
    have hlo : 4 * 10^k ≤ 10^k * (n / 10^k % 10) := by
      rw [Nat.mul_comm 4 (10^k)]
      exact Nat.mul_le_mul_left (10^k) hd.1
    have hhi : 10^k * (n / 10^k % 10) ≤ 7 * 10^k := by
      rw [Nat.mul_comm 7 (10^k)]
      exact Nat.mul_le_mul_left (10^k) hd.2
    rw [hmod, pow_succ]
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem reduce_window :
    (∀ n k : ℕ, 10^26 ≤ n →
      n / 10^k ∈ ([7467767775, 7467767776, 7467767777] : List ℕ) →
      P1 n → P1 (n^2) → False) →
    (∀ n k : ℕ, 10^26 ≤ n →
      n / 10^k ∈ ([7467774464, 7467774465, 7467774477, 7467774544, 7467774545, 7467774546] : List ℕ) →
      P1 n → P1 (n^2) → False) →
    (∀ n k : ℕ, 10^26 ≤ n →
      n / 10^k ∈ ([7467775744, 7467775756, 7467775757] : List ℕ) →
      P1 n → P1 (n^2) → False) →
    OMA.R_oeis_a257534_R2_H1_R1_H2_R1.H2 := by
  intro h76 h774 h775
  let ds : List ℕ := [4, 5, 6, 7]
  let admissible (r c : ℕ) := ds.filter fun d =>
    let e := (c + 2 * r * d) % 10
    4 ≤ e && e ≤ 7

  let liftDigits (j r : ℕ) :=
    (admissible (r % 10) (r^2 / 10^(j + 1) % 10)).map fun d => r + 10^(j + 1) * d

  let suffixes : ℕ → List ℕ :=
    Nat.rec [4, 6] (fun j parents => parents.flatMap (liftDigits j))

  have covers {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) (j : ℕ) (size : 10^j ≤ n) :
      n % 10^(j + 1) ∈ suffixes j := by
    induction j with
    | zero =>
      have h := (units hr hs).1
      simpa [suffixes] using h
    | succ j ih =>
      let M := 10^(j + 1)
      let r := n % M
      let d := n / M % 10
      have small : 10^j ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)).trans size
      have old := ih small
      have extend : n % (M * 10) = r + M * d := Nat.mod_mul
      have sub : (r + M * d)^2 / M % 10 = n^2 / M % 10 := by
        rw [← extend, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
        exact congrArg (· / M) ((Nat.mod_modEq n (M * 10)).pow 2)
      have g := hr.1 _ (at_place size)
      have gd : d ∈ ds := by
        change n / M % 10 ∈ [4, 5, 6, 7]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        dsimp [M]
        omega
      have v := hs.1 _ (at_place (size.trans (Nat.le_self_pow (by decide) _)))
      have eql : ((r^2 / M) % 10 + 2 * (r % 10) * d) % 10 = n^2 / M % 10 :=
        (digit_formula r d j).symm.trans sub
      apply List.mem_flatMap.mpr
      refine ⟨r, old, List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨gd, ?_⟩, ?_⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [eql]
        exact v
      · exact extend.symm

  let allowed (n : ℕ) := ∀ d ∈ Nat.digits 10 n, 4 ≤ d ∧ d ≤ 7
  let (n : ℕ) : Decidable (allowed n) := by unfold allowed; infer_instance
  have keep_quotient {n : ℕ} (h : allowed n) (k : ℕ) : allowed (n / 10^k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases zero : n / 10^k = 0
      · simp [zero, allowed]
      · intro d hd
        apply ih d
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) zero]
        exact List.mem_cons_of_mem _ hd

  let possible (a h : ℕ) :=
    let low := (1000000 * a + 444444)^2 / (1000000000000 * 10^h)
    let high := (((9 * a + 7)^2 - 1) / 81) / 10^h
    (List.range (high + 1 - low)).any fun i => decide (allowed (low + i))

  have tight_square_possible {n : ℕ} (hr : P1 n) (g : allowed (n^2))
      (k h : ℕ) (hk6 : 6 ≤ k) (hkn : 10^k ≤ n) :
      possible (n / 10^k) h = true := by
    let T := 10^k
    let a := n / T
    let r := n % T
    let X := n^2 / T^2
    have tpos : 0 < T := by positivity
    have t2pos : 0 < T^2 := by positivity
    have hsplit : a * T + r = n := by
      dsimp [a, r, T]
      simpa only [Nat.mul_comm] using Nat.div_add_mod n (10^k)
    have hrep := mod_repdigit_bounds hr k hkn
    change 4 * T ≤ 9 * r + 4 ∧ 9 * r + 7 ≤ 7 * T at hrep
    have ht6 : 1000000 ≤ T := by
      dsimp [T]
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk6
    have hr_lo : 444444 * T ≤ 1000000 * r := by omega
    have hn_lo : (1000000 * a + 444444) * T ≤ 1000000 * n := by
      calc (1000000 * a + 444444) * T
          = 1000000 * (a * T) + 444444 * T := by ring
        _ ≤ 1000000 * (a * T) + 1000000 * r := Nat.add_le_add_left hr_lo _
        _ = 1000000 * (a * T + r) := by ring
        _ = 1000000 * n := by rw [hsplit]
    have hsq_lo : (1000000 * a + 444444)^2 * T^2 ≤ 1000000000000 * n^2 := by
      have hp := Nat.pow_le_pow_left hn_lo 2
      calc (1000000 * a + 444444)^2 * T^2
          = ((1000000 * a + 444444) * T)^2 := by ring
        _ ≤ (1000000 * n)^2 := hp
        _ = 1000000000000 * n^2 := by ring
    have hxl_mul : ((1000000 * a + 444444)^2 / 1000000000000) * T^2 ≤ n^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000000000)
      calc 1000000000000 * (((1000000 * a + 444444)^2 / 1000000000000) * T^2)
          = (1000000000000 * ((1000000 * a + 444444)^2 / 1000000000000)) * T^2 := by ring
        _ ≤ (1000000 * a + 444444)^2 * T^2 :=
            Nat.mul_le_mul_right (T^2) (Nat.mul_div_le _ 1000000000000)
        _ ≤ 1000000000000 * n^2 := hsq_lo
    have xl : (1000000 * a + 444444)^2 / 1000000000000 ≤ X :=
      (Nat.le_div_iff_mul_le t2pos).mpr hxl_mul
    have hn_hi : 9 * n < (9 * a + 7) * T := by
      have h9 : 9 * (a * T + r) < (9 * a + 7) * T := by
        calc 9 * (a * T + r) = 9 * a * T + 9 * r := by ring
          _ < 9 * a * T + 7 * T := by omega
          _ = (9 * a + 7) * T := by ring
      rwa [hsplit] at h9
    have hsq_hi : 81 * n^2 < (9 * a + 7)^2 * T^2 := by
      have hp := Nat.pow_lt_pow_left hn_hi (by decide : (2 : ℕ) ≠ 0)
      calc 81 * n^2 = (9 * n)^2 := by ring
        _ < ((9 * a + 7) * T)^2 := hp
        _ = (9 * a + 7)^2 * T^2 := by ring
    have hxh_81 : 81 * X < (9 * a + 7)^2 := by
      apply Nat.lt_of_mul_lt_mul_right (a := T^2)
      calc 81 * X * T^2 = 81 * (X * T^2) := by ring
        _ ≤ 81 * n^2 := Nat.mul_le_mul_left 81 (Nat.div_mul_le_self (n^2) (T^2))
        _ < (9 * a + 7)^2 * T^2 := hsq_hi
    have xh : X ≤ ((9 * a + 7)^2 - 1) / 81 := by omega
    have lower : (1000000 * a + 444444)^2 / (1000000000000 * 10^h) ≤ X / 10^h := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right xl
    have upper : X / 10^h ≤ (((9 * a + 7)^2 - 1) / 81) / 10^h :=
      Nat.div_le_div_right xh
    have good : allowed (X / 10^h) := by
      have H := keep_quotient (keep_quotient g (k * 2)) h
      simpa only [X, T, pow_mul] using H
    change (List.range (_ + 1 - _)).any _ = true
    apply List.any_eq_true.mpr
    refine ⟨X / 10^h - (1000000 * a + 444444)^2 / (1000000000000 * 10^h),
      List.mem_range.mpr (by dsimp only [a, T] at *; omega), ?_⟩
    apply decide_eq_true
    change allowed ((1000000 * a + 444444)^2 / (1000000000000 * 10^h) +
      (X / 10^h - (1000000 * a + 444444)^2 / (1000000000000 * 10^h)))
    rwa [Nat.add_sub_of_le lower]

  let prefixes : ℕ → List ℕ := Nat.rec [746776, 746777] (fun j parents =>
    parents.flatMap fun a => ([4, 5, 6, 7].map fun d => 10 * a + d).filter fun b => possible b (j + 7))

  have coversLeading {n : ℕ} (hr : P1 n) (hs : P1 (n^2)) (j k : ℕ) (hk6 : 6 ≤ k)
      (start : n / 10^(k + j) ∈ ([746776, 746777] : List ℕ)) :
      n / 10^k ∈ prefixes j := by
    induction j generalizing k with
    | zero => simpa [prefixes] using start
    | succ j ih =>
      have step : n / 10^((k + 1) + j) ∈ ([746776, 746777] : List ℕ) := by
        simpa only [show k + 1 + j = k + (j + 1) by omega] using start
      have parent := ih (k + 1) (by omega) step
      have bound : 10^(k + (j + 1)) ≤ n := by
        simpa only [one_mul] using
          (Nat.le_div_iff_mul_le (by positivity : 0 < 10^(k + (j + 1)))).mp
          (show 1 ≤ n / 10^(k + (j + 1)) by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at start
            omega)
      have small : 10^k ≤ n :=
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k (j + 1))).trans bound
      have digit := hr.1 _ (at_place small)
      have mem : n / 10^k % 10 ∈ [4, 5, 6, 7] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      apply List.mem_flatMap.mpr
      refine ⟨n / 10^(k + 1), parent,
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, mem, ?_⟩,
          tight_square_possible hr hs.1 k (j + 7) hk6 small⟩⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      omega

  have split : prefixes 4 =
      ([7467767775, 7467767776, 7467767777] ++
       ([7467774464, 7467774465, 7467774477, 7467774544, 7467774545, 7467774546] ++
        [7467775744, 7467775756, 7467775757]) : List ℕ) := by
    decide +kernel

  have separated : ∀ j ∈ ([4, 5, 6, 7, 8, 9] : List ℕ), ∀ h ∈ prefixes j, ∀ r ∈ suffixes 10,
      let sq := (h * 10^11 + r)^2
      ∃ i ∈ List.range 12, 10^(11 + i) ≤ sq ∧
        (sq / 10^(11 + i) % 10 < 4 ∨ 7 < sq / 10^(11 + i) % 10) := by
    decide +kernel

  intro n k size prior hr hs
  have bounds : 100000 ≤ n / 10^k ∧ n / 10^k < 1000000 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at prior
    omega
  have kl : 15 ≤ k := by
    by_contra! small
    have pow : 10^k ≤ (10 : ℕ)^14 := Nat.pow_le_pow_right (by decide) (by omega)
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^k)).mp bounds.2
    omega
  by_cases wide : 10^26 ≤ n
  · have mem := coversLeading hr hs 4 (k - 4) (by omega) (by
      rw [Nat.sub_add_cancel (by omega : 4 ≤ k)]
      exact prior)
    rw [split] at mem
    rcases List.mem_append.mp mem with a | rest
    · exact h76 n _ wide a hr hs
    · rcases List.mem_append.mp rest with b | c
      · exact h774 n _ wide b hr hs
      · exact h775 n _ wide c hr hs
  · have ku : k ≤ 20 := by
      by_contra! big
      have pow : (10 : ℕ)^21 ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
      have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 10^k)).mp bounds.1
      omega
    have idx : k - 11 ∈ ([4, 5, 6, 7, 8, 9] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have head := coversLeading hr hs (k - 11) 11 (by decide) (by
      rw [show 11 + (k - 11) = k by omega]
      exact prior)
    have tail := covers hr hs 10 (by omega)
    obtain ⟨i, _, sz, bad⟩ := separated _ idx _ head _ tail
    have join : n / 10^11 * 10^11 + n % 10^11 = n := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod n (10^11)
    rw [join] at sz bad
    have good := hs.1 _ (at_place sz)
    omega

/-- Remaining candidates in the 746776 branch above twenty-six digits. -/
def H1 : Prop := ∀ n k : ℕ, 10^26 ≤ n →
    n / 10^k ∈ ([7467767775, 7467767776, 7467767777] : List ℕ) →
    P1 n → P1 (n^2) → False

/-- Remaining candidates in the 7467774 sub-branch above twenty-six digits. -/
def H2 : Prop := ∀ n k : ℕ, 10^26 ≤ n →
    n / 10^k ∈ ([7467774464, 7467774465, 7467774477, 7467774544, 7467774545, 7467774546] : List ℕ) →
    P1 n → P1 (n^2) → False

/-- Remaining candidates in the 7467775 sub-branch above twenty-six digits. -/
def H3 : Prop := ∀ n k : ℕ, 10^26 ≤ n →
    n / 10^k ∈ ([7467775744, 7467775756, 7467775757] : List ℕ) →
    P1 n → P1 (n^2) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257534_R2_H1_R1_H2_R1.H2 := by
  exact reduce_window

end OMA.R_oeis_a257534_R2_H1_R1_H2_R1_H2_R1
