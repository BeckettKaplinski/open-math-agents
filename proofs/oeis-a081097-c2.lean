import OMAStatements.S_oeis_a081097_c2

/-
Adapted from Sarvesh Kapre, Periodic recurrences for Cloitre’s floor equation.
https://github.com/sarveshkapre/discoveries/tree/6b997fafe0057f19cc8f2349dac6f2498e7f29c1/solves/cloitre-floor-recurrences
Combined the five modules, omitted auxiliary results and connected the recurrence
directly to the irrationality hypothesis and original real equation.


MIT License

Copyright (c) 2026 Sarvesh Kapre

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Cloitre

open Real

/-- The equation on OEIS A081097, with its positive solution index. -/
def IsTerm (m n : ℤ) : Prop :=
  0 < n ∧ m * n ^ 2 = n + ⌊(n : ℝ) * sqrt m * ⌊(n : ℝ) * sqrt m⌋⌋

def center (m n : ℤ) : ℤ := m * n - 1

def normGap (m x y : ℤ) : ℤ := m * y ^ 2 - x ^ 2

theorem isTerm_iff_source {m n : ℤ} (hm : m ≠ 0) : IsTerm m n ↔ 0 < n ∧
    (n : ℝ) ^ 2 = (1 / (m : ℝ)) * ((n : ℝ) + ⌊(n : ℝ) * sqrt m * ⌊(n : ℝ) * sqrt m⌋⌋) := by
  unfold IsTerm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  refine and_congr_right (fun _ => ?_)
  let N : ℤ := ⌊(n : ℝ) * sqrt m * ⌊(n : ℝ) * sqrt m⌋⌋
  change m * n ^ 2 = n + N ↔ (n : ℝ) ^ 2 = (1 / (m : ℝ)) * ((n : ℝ) + (N : ℝ))
  rw [one_div_mul_eq_div, eq_div_iff hm', mul_comm ((n : ℝ) ^ 2)]
  exact_mod_cast (Iff.rfl : m * n ^ 2 = n + N ↔ m * n ^ 2 = n + N)

private theorem center_cast (m n : ℤ) :
    (center m n : ℝ) = (m : ℝ) * (n : ℝ) - 1 := by
  unfold center
  push_cast
  rfl

private theorem narrow_interval {m n y : ℤ} (hn : 0 < n) :
    ⌊(n : ℝ) * sqrt m * y⌋ = m * n ^ 2 - n ↔
      0 ≤ (y : ℝ) * sqrt m - center m n ∧
        (n : ℝ) * ((y : ℝ) * sqrt m - center m n) < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hid : (n : ℝ) * ((y : ℝ) * sqrt m - ((m : ℝ) * n - 1)) =
      (n : ℝ) * sqrt m * (y : ℝ) - ((m : ℝ) * n ^ 2 - n) := by ring
  rw [Int.floor_eq_iff, center_cast]
  push_cast
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · by_contra! h
      linarith only [hlo, mul_neg_of_pos_of_neg hn' h, hid]
    · linarith only [hhi, hid]
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith only [mul_nonneg hn'.le hlo, hid], by linarith only [hhi, hid]⟩

private theorem positive_center {m n : ℤ} (hm : 2 ≤ m) (hn : 0 < n) :
    (0 : ℝ) < center m n := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [center_cast]
  linarith [mul_le_mul_of_nonneg_left hN (by linarith : (0 : ℝ) ≤ m)]

private theorem normGap_cast {m x y : ℤ} (hm : 0 ≤ m) :
    (normGap m x y : ℝ) = ((y : ℝ) * sqrt m - x) * ((y : ℝ) * sqrt m + x) := by
  have hsq := sq_sqrt (show (0 : ℝ) ≤ m by exact_mod_cast hm)
  unfold normGap
  push_cast
  calc
    _ = (y : ℝ) ^ 2 * (sqrt m) ^ 2 - (x : ℝ) ^ 2 := by rw [hsq]; ring
    _ = _ := by ring

private theorem norm_class {m n y : ℤ} (hm : 2 ≤ m)
    (hK0 : 0 ≤ normGap m (center m n) y) (hK : normGap m (center m n) y < 2 * m) :
    normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1 := by
  let q := y ^ 2 - m * n ^ 2 + 2 * n
  have hq : normGap m (center m n) y + 1 = m * q := by unfold normGap center q; ring
  have hq1 : 1 ≤ q := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) (show q ≤ 0 by omega)]
  have hq2 : q ≤ 2 := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_left h (show 0 < m by omega)
    linarith
  interval_cases q <;> omega

private theorem norm_of_interval {m n y : ℤ} (hm : 2 ≤ m) (hn : 0 < n)
    (hlo : 0 ≤ (y : ℝ) * sqrt m - center m n)
    (hhi : (n : ℝ) * ((y : ℝ) * sqrt m - center m n) < 1) :
    normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let δ : ℝ := (y : ℝ) * sqrt m - center m n
  have hδ : δ < 1 := (le_mul_of_one_le_left hlo hn').trans_lt hhi
  have hx := positive_center hm hn
  have hc := normGap_cast (x := center m n) (y := y) (show 0 ≤ m by omega)
  have hK0 : (0 : ℝ) ≤ (normGap m (center m n) y : ℝ) := by
    rw [hc]
    exact mul_nonneg hlo (by linarith only [hlo, hx])
  have hK : (normGap m (center m n) y : ℝ) < 2 * (m : ℝ) := by
    rw [hc]
    change δ * ((y : ℝ) * sqrt m + center m n) < 2 * (m : ℝ)
    calc
      _ ≤ δ * (2 * (m : ℝ) * n) := by
        apply mul_le_mul_of_nonneg_left _ hlo
        have hδ' : (y : ℝ) * sqrt m - center m n < 1 := hδ
        linarith only [hδ', center_cast m n]
      _ = 2 * (m : ℝ) * ((n : ℝ) * δ) := by ring
      _ < _ := by simpa only [mul_one] using
        mul_lt_mul_of_pos_left hhi (show 0 < 2 * (m : ℝ) by linarith)
  exact norm_class hm (by exact_mod_cast hK0) (by exact_mod_cast hK)

private theorem interval_of_norm {m n y : ℤ} (hm : 2 ≤ m) (hn : 0 < n) (hy : 0 < y)
    (hns : ¬ IsSquare m)
    (hK : normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1) :
    0 < (y : ℝ) * sqrt m - center m n ∧
      (n : ℝ) * ((y : ℝ) * sqrt m - center m n) < 1 := by
  let x : ℝ := center m n
  let z : ℝ := (y : ℝ) * sqrt m
  let K : ℤ := normGap m (center m n) y
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx : x = (m : ℝ) * n - 1 := center_cast m n
  have hx0 : 0 < x := positive_center hm hn
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hprod : (K : ℝ) = (z - x) * (z + x) := normGap_cast (by omega)
  have hK0 : 0 < K := by rcases hK with h | h <;> change 0 < normGap m (center m n) y <;> omega
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hδ : 0 < z - x := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (add_nonneg hz hx0.le)]
  refine ⟨hδ, ?_⟩
  change (n : ℝ) * (z - x) < 1
  have hbound : (n : ℝ) * K < z + x := by
    rcases hK with h | h
    · have hR : (K : ℝ) = (m : ℝ) - 1 := by exact_mod_cast h
      rw [hR]
      have haux := mul_le_mul_of_nonneg_left hn' (show (0 : ℝ) ≤ (m : ℝ) + 1 by linarith)
      nlinarith only [hδ, hx, haux, hm']
    · have hn2 : 1 < n := by
        by_contra! h'
        have hn1 : n = 1 := by omega
        have hsq : m * (y ^ 2 - m) = 0 := by
          simp only [hn1, normGap, center, mul_one] at h
          nlinarith only [h]
        have hy2 : y ^ 2 = m := by
          rcases mul_eq_zero.mp hsq with hz' | hz'
          · omega
          · omega
        exact hns ⟨y, by nlinarith only [hy2]⟩
      have hn2' : (1 : ℝ) < n := by exact_mod_cast hn2
      have hR : (K : ℝ) = 2 * (m : ℝ) - 1 := by exact_mod_cast h
      have hs : 0 < (2 * (m : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 :=
        mul_pos (by linarith) (pow_pos (sub_pos.mpr hn2') _)
      have he : z ^ 2 - (((m : ℝ) - 1) * n + 1) ^ 2 =
          (2 * (m : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 := by
        linear_combination -hprod + hR + (x + (m : ℝ) * n - 1) * hx
      have hlt : ((m : ℝ) - 1) * n + 1 < z := by
        by_contra! h'
        linarith [pow_le_pow_left₀ hz h' 2]
      rw [hR]
      nlinarith only [hlt, hx]
  have hpos : 0 < z + x := add_pos_of_nonneg_of_pos hz hx0
  apply (lt_of_mul_lt_mul_right _ hpos.le)
  calc
    _ = (n : ℝ) * K := by rw [mul_assoc, ← hprod]
    _ < 1 * (z + x) := by simpa only [one_mul] using hbound

theorem inner_floor_of_norm {m n y : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m)
    (hn : 0 < n) (hy : 0 < y)
    (hK : normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1) :
    ⌊(n : ℝ) * sqrt m⌋ = y := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs' : 1 < sqrt (m : ℝ) := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ m by linarith)
    by_contra! h
    linarith [pow_le_pow_left₀ (sqrt_nonneg (m : ℝ)) h 2]
  obtain ⟨hlo, hhi⟩ := interval_of_norm hm hn hy hns hK
  have hdelta : (y : ℝ) * sqrt m - center m n < 1 :=
    (le_mul_of_one_le_left hlo.le hn').trans_lt hhi
  have hsq := sq_sqrt (show (0 : ℝ) ≤ m by linarith)
  have hid : (n : ℝ) * sqrt m * sqrt m = (m : ℝ) * n := by
    rw [mul_assoc, ← pow_two, hsq, mul_comm]
  apply Int.floor_eq_iff.mpr
  constructor
  · apply le_of_mul_le_mul_right _ (by linarith : 0 < sqrt (m : ℝ))
    rw [hid]
    linarith only [hdelta, center_cast m n]
  · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ sqrt (m : ℝ))
    rw [hid, add_mul, one_mul]
    linarith only [hlo, center_cast m n, hs']

/-- Every positive solution is described by exactly the two possible Pell norms. -/
theorem isTerm_iff_pell {m n : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) (hn : 0 < n) :
    IsTerm m n ↔ ∃ y : ℤ, 0 < y ∧
      (normGap m (center m n) y = m - 1 ∨ normGap m (center m n) y = 2 * m - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs' : 1 < sqrt (m : ℝ) := by
    have hs := sq_sqrt (show (0 : ℝ) ≤ m by linarith)
    by_contra! h
    linarith [pow_le_pow_left₀ (sqrt_nonneg (m : ℝ)) h 2]
  constructor
  · rintro ⟨_, h⟩
    let y : ℤ := ⌊(n : ℝ) * sqrt m⌋
    have hy : 0 < y := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) * sqrt m := hs'.le.trans
        (le_mul_of_one_le_left (sqrt_nonneg _) hn')
      have hy' : (1 : ℤ) ≤ y := Int.le_floor.mpr (by simpa only [Int.cast_one] using h1)
      omega
    have hfloor : ⌊(n : ℝ) * sqrt m * y⌋ = m * n ^ 2 - n := by
      change m * n ^ 2 = n + ⌊(n : ℝ) * sqrt m * y⌋ at h
      omega
    exact ⟨y, hy, norm_of_interval hm hn (narrow_interval hn |>.mp hfloor).1
      (narrow_interval hn |>.mp hfloor).2⟩
  · rintro ⟨y, hy, hK⟩
    obtain ⟨hlo, hhi⟩ := interval_of_norm hm hn hy hns hK
    have hyfloor := inner_floor_of_norm hm hns hn hy hK
    have ht := (narrow_interval hn).mpr ⟨hlo.le, hhi⟩
    refine ⟨hn, ?_⟩
    rw [hyfloor, ht]
    ring


end Cloitre

open scoped Zsqrtd

namespace Cloitre

/-- The positive real embedding of an integer in the quadratic ring. -/
noncomputable def value {m : ℤ} (hm : 0 ≤ m) : ℤ√m →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt m, Real.mul_self_sqrt (by exact_mod_cast hm)⟩

theorem value_eq {m : ℤ} (hm : 0 ≤ m) (z : ℤ√m) :
    value hm z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt m := rfl

def Admissible {m : ℤ} (z : ℤ√m) : Prop :=
  (m ∣ z.re + 1) ∧ (z.norm = -(m - 1) ∨ z.norm = -(2 * m - 1))

theorem norm_eq_gap {m : ℤ} (z : ℤ√m) : z.norm = -normGap m z.re z.im := by
  rw [Zsqrtd.norm_def, normGap]
  ring

private theorem norm_identity {m : ℤ} (hm : 0 ≤ m) (z : ℤ√m) :
    value hm z * (value hm z - 2 * (z.re : ℝ)) = -(z.norm : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ m by exact_mod_cast hm)
  rw [norm_eq_gap, value_eq, normGap]
  push_cast
  linear_combination ((z.im : ℝ) ^ 2) * hs

theorem admissible_mul {m : ℤ} {u : Pell.Solution₁ m} {z : ℤ√m}
    (hu : m ∣ u.x - 1) (hz : Admissible z) : Admissible ((u : ℤ√m) * z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := hu
    obtain ⟨l, hl⟩ := hz.1
    refine ⟨l + k * z.re + u.y * z.im, ?_⟩
    rw [Zsqrtd.re_mul]
    change u.x * z.re + m * u.y * z.im + 1 = _
    linear_combination z.re * hk + hl
  · have hu1 : (u : ℤ√m).norm = 1 := Zsqrtd.norm_eq_one_iff_mem_unitary.mpr u.property
    rw [Zsqrtd.norm_mul, hu1, one_mul]
    exact hz.2

theorem admissible_pow_mul {m : ℤ} {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (z : ℤ√m) (hz : Admissible z) (j : ℕ) :
    Admissible (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) := by
  induction j with
  | zero =>
    rw [pow_zero]
    change Admissible ((1 : ℤ√m) * z)
    simpa using hz
  | succ j ih =>
    rw [pow_succ', show (((u * u ^ j : Pell.Solution₁ m)) : ℤ√m) =
      (u : ℤ√m) * ((u ^ j : Pell.Solution₁ m) : ℤ√m) from rfl, mul_assoc]
    exact admissible_mul hu ih

/-- Interpreting Pell units in the quadratic ring respects their powers. -/
def unitMap (m : ℤ) : Pell.Solution₁ m →* ℤ√m where
  toFun u := u
  map_one' := rfl
  map_mul' _ _ := rfl

theorem value_pow_mul {m : ℤ} (hm : 0 ≤ m) (u : Pell.Solution₁ m) (z : ℤ√m) (j : ℕ) :
    value hm (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) =
      value hm (u : ℤ√m) ^ j * value hm z := by
  rw [map_mul]
  exact congrArg (· * value hm z) (map_pow ((value hm).toMonoidHom.comp (unitMap m)) u j)

theorem value_inv {m : ℤ} (hm : 0 ≤ m) (u : Pell.Solution₁ m) :
    value hm (↑(u⁻¹) : ℤ√m) = (value hm (u : ℤ√m))⁻¹ := by
  have h : value hm (↑(u⁻¹) : ℤ√m) * value hm (u : ℤ√m) = 1 := by
    rw [← map_mul]
    change value hm (unitMap m (u⁻¹ * u)) = 1
    simp
  exact eq_inv_of_mul_eq_one_left h

theorem exists_unit {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ u : Pell.Solution₁ m, 1 < value (show 0 ≤ m by omega) (u : ℤ√m) ∧ m ∣ u.x - 1 := by
  obtain ⟨w, hwx, hwy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by omega) hns
  let hm0 : 0 ≤ m := by omega
  have hw : 1 < value hm0 (w : ℤ√m) := by
    rw [value_eq]
    change 1 < (w.x : ℝ) + (w.y : ℝ) * Real.sqrt m
    have hwx' : (1 : ℝ) < w.x := by exact_mod_cast hwx
    have hwy' : (0 : ℝ) < w.y := by exact_mod_cast hwy
    exact hwx'.trans_le (le_add_of_nonneg_right (mul_nonneg hwy'.le (Real.sqrt_nonneg _)))
  refine ⟨w * w, ?_, ?_⟩
  · change 1 < value hm0 (unitMap m (w * w))
    rw [map_mul, map_mul]
    change 1 < value hm0 (w : ℤ√m) * value hm0 (w : ℤ√m)
    nlinarith [mul_lt_mul_of_pos_left hw (show 0 < value hm0 (w : ℤ√m) by linarith)]
  · refine ⟨2 * w.y ^ 2, ?_⟩
    rw [Pell.Solution₁.x_mul]
    linear_combination w.prop

private theorem norm_bound {m : ℤ} (hm : 2 ≤ m) {z : ℤ√m} (hz : Admissible z) :
    (0 : ℝ) < -(z.norm : ℝ) ∧ -(z.norm : ℝ) < 2 * (m : ℝ) := by
  have h : 0 < -z.norm ∧ -z.norm < 2 * m := by
    rcases hz.2 with h | h <;> omega
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- The same height cutoff distinguishes positive indices at both norms. -/
theorem positive_index_iff {m n : ℤ} (hm : 2 ≤ m) {z : ℤ√m} (hz : Admissible z)
    (hn : z.re + 1 = m * n) (hpos : 0 < value (show 0 ≤ m by omega) z) :
    0 < n ↔ (m : ℝ) ≤ value (show 0 ≤ m by omega) z := by
  let hm0 : 0 ≤ m := by omega
  let w : ℝ := value hm0 z
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (z.re : ℝ) + 1 = (m : ℝ) * n := by exact_mod_cast hn
  have hID : w * (w - 2 * (z.re : ℝ)) = -(z.norm : ℝ) := norm_identity hm0 z
  have hN := norm_bound hm hz
  change 0 < n ↔ (m : ℝ) ≤ w
  constructor
  · intro h
    have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hmle := mul_le_mul_of_nonneg_left h' (show (0 : ℝ) ≤ m by linarith)
    have hw : 0 < w - 2 * (z.re : ℝ) := by
      by_contra! hbad
      linarith only [hID, hN.1, mul_nonpos_of_nonneg_of_nonpos hpos.le hbad]
    linarith only [hw, hmle, hn', hm']
  · intro h
    by_contra! hbad
    have h' : (n : ℝ) ≤ 0 := by exact_mod_cast hbad
    have hx : (z.re : ℝ) ≤ -1 := by
      linarith only [hn', mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ m by linarith) h']
    have hlow : (m : ℝ) * ((m : ℝ) + 2) ≤ w * (w - 2 * (z.re : ℝ)) :=
      mul_le_mul h (by linarith only [h, hx]) (by linarith only [hm']) hpos.le
    nlinarith only [hlow, hID, hN.2, sq_nonneg (m : ℝ)]

theorem imag_pos_of_value {m : ℤ} (hm : 2 ≤ m) {z : ℤ√m} (hz : Admissible z)
    (hpos : 0 < value (show 0 ≤ m by omega) z) : 0 < z.im := by
  let hm0 : 0 ≤ m := by omega
  let w : ℝ := value hm0 z
  have hID : w * (w - 2 * (z.re : ℝ)) = -(z.norm : ℝ) := norm_identity hm0 z
  have hn := norm_bound hm hz
  have hw : 0 < w - 2 * (z.re : ℝ) := by
    by_contra! hbad
    linarith only [hID, hn.1, mul_nonpos_of_nonneg_of_nonpos hpos.le hbad]
  have hV : w = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt m := value_eq hm0 z
  by_contra! hi
  have hi' : (z.im : ℝ) ≤ 0 := by exact_mod_cast hi
  have hmul := mul_nonpos_of_nonpos_of_nonneg hi' (Real.sqrt_nonneg (m : ℝ))
  linarith only [hw, hpos, hV, hmul]

/-- Above the cutoff, the orbit point has exactly the floor coordinates of a source term. -/
theorem point_of_index {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) {z : ℤ√m}
    (hz : Admissible z) (hheight : (m : ℝ) ≤ value (show 0 ≤ m by omega) z) :
    ∃ n : ℤ, IsTerm m n ∧ z.re = center m n ∧ z.im = ⌊(n : ℝ) * Real.sqrt m⌋ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < value (show 0 ≤ m by omega) z := lt_of_lt_of_le (by linarith) hheight
  obtain ⟨n, hn⟩ := hz.1
  have hpN := (positive_index_iff hm hz hn hp).mpr hheight
  have hX : z.re = center m n := by unfold center; omega
  have hY := imag_pos_of_value hm hz hp
  have hNorm := hz.2
  rw [norm_eq_gap, hX] at hNorm
  have hK : normGap m (center m n) z.im = m - 1 ∨ normGap m (center m n) z.im = 2 * m - 1 := by
    rcases hNorm with h | h <;> omega
  exact ⟨n, (isTerm_iff_pell hm hns hpN).mpr ⟨z.im, hY, hK⟩, hX,
    (inner_floor_of_norm hm hns hpN hY hK).symm⟩


end Cloitre

open scoped Zsqrtd

namespace Cloitre

open Set

private theorem sqrt_large {m : ℤ} (hm : 2 ≤ m) : 1 < Real.sqrt (m : ℝ) := by
  apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr
  exact_mod_cast (show (1 : ℤ) ^ 2 < m by omega)

noncomputable def band {m : ℤ} (hm : 0 ≤ m) (u : Pell.Solution₁ m) : Set (ℤ√m) :=
  {z | Admissible z ∧ (m : ℝ) ≤ value hm z ∧ value hm z < (m : ℝ) * value hm (u : ℤ√m)}

theorem term_point {m n : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) (hn : IsTerm m n) :
    ∃ z : ℤ√m, Admissible z ∧ (m : ℝ) ≤ value (show 0 ≤ m by omega) z ∧ z.re = center m n := by
  let hm0 : 0 ≤ m := by omega
  obtain ⟨y, hy, hK⟩ := (isTerm_iff_pell hm hns hn.1).mp hn
  let z : ℤ√m := ⟨center m n, y⟩
  have hEq : z.re + 1 = m * n := by change center m n + 1 = _; unfold center; omega
  have hA : Admissible z := by
    refine ⟨⟨n, hEq⟩, ?_⟩
    rw [norm_eq_gap]
    change -normGap m (center m n) y = _ ∨ -normGap m (center m n) y = _
    rcases hK with h | h <;> simp [h]
  have hV : 0 < value hm0 z := by
    rw [value_eq]
    change 0 < (center m n : ℝ) + (y : ℝ) * Real.sqrt m
    have hC : 0 < center m n := by
      have hn0 := hn.1
      unfold center
      nlinarith only [hm, mul_nonneg hm0 (show 0 ≤ n - 1 by omega)]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hC)
      (mul_nonneg (by exact_mod_cast hy.le) (Real.sqrt_nonneg _))
  exact ⟨z, hA, (positive_index_iff hm hA hEq hV).mp hn.1, rfl⟩

theorem lift_band {m : ℤ} (hm : 2 ≤ m) {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (hU : 1 < value (show 0 ≤ m by omega) (u : ℤ√m))
    {z : ℤ√m} (hz : z ∈ band (show 0 ≤ m by omega) u) (j : ℕ) :
    Admissible (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) ∧
      (m : ℝ) ≤ value (show 0 ≤ m by omega) (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) := by
  refine ⟨admissible_pow_mul hu z hz.1 j, ?_⟩
  rw [value_pow_mul]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact hz.2.1.trans (le_mul_of_one_le_left (by linarith [hz.2.1]) (one_le_pow₀ hU.le))

/-- Every positive orbit point belongs to a translate of the first height band. -/
theorem normalize {m : ℤ} (hm : 2 ≤ m) {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (hU : 1 < value (show 0 ≤ m by omega) (u : ℤ√m))
    {z : ℤ√m} (hz : Admissible z) (hheight : (m : ℝ) ≤ value (show 0 ≤ m by omega) z) :
    ∃ (j : ℕ) (b : ℤ√m), b ∈ band (show 0 ≤ m by omega) u ∧
      (((u ^ j : Pell.Solution₁ m) : ℤ√m) * b) = z := by
  let hm0 : 0 ≤ m := by omega
  let U := value hm0 (u : ℤ√m)
  have hM : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hU0 : 0 < U := lt_trans zero_lt_one hU
  obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near
    ((le_div_iff₀ hM).mpr (by simpa only [one_mul] using hheight) : 1 ≤ value hm0 z / m) hU
  let b := (((u⁻¹ ^ j : Pell.Solution₁ m) : ℤ√m) * z)
  have hu' : m ∣ (u⁻¹).x - 1 := by simpa only [Pell.Solution₁.x_inv] using hu
  have hB : value hm0 b = value hm0 z / U ^ j := by
    dsimp only [b]
    rw [value_pow_mul, value_inv, inv_pow, div_eq_mul_inv, mul_comm]
  refine ⟨j, b, ⟨admissible_pow_mul hu' z hz j, ?_, ?_⟩, ?_⟩
  · rw [hB, le_div_iff₀ (pow_pos hU0 _), mul_comm]
    exact (le_div_iff₀ hM).mp hj₁
  · rw [hB, div_lt_iff₀ (pow_pos hU0 _)]
    change value hm0 z < (m : ℝ) * U * U ^ j
    calc
      _ < U ^ (j + 1) * (m : ℝ) := (div_lt_iff₀ hM).mp hj₂
      _ = _ := by rw [pow_succ]; ring
  · change unitMap m (u ^ j) * (unitMap m (u⁻¹ ^ j) * z) = z
    rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel, one_pow, map_one, one_mul]

theorem band_nonempty {m : ℤ} (hm : 2 ≤ m) {u : Pell.Solution₁ m}
    (hu : m ∣ u.x - 1) (hU : 1 < value (show 0 ≤ m by omega) (u : ℤ√m)) :
    (band (show 0 ≤ m by omega) u).Nonempty := by
  let hm0 : 0 ≤ m := by omega
  let z : ℤ√m := ⟨-1, 1⟩
  have hz : Admissible z := by
    refine ⟨⟨0, by simp [z]⟩, Or.inl ?_⟩
    rw [norm_eq_gap, normGap]
    change -(m * (1 : ℤ) ^ 2 - (-1 : ℤ) ^ 2) = -(m - 1)
    ring
  have hV : 0 < value hm0 z := by
    rw [value_eq]
    simp [z]
    linarith [sqrt_large hm]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((m : ℝ) / value hm0 z) hU
  have hw : (m : ℝ) ≤ value hm0 (((u ^ j : Pell.Solution₁ m) : ℤ√m) * z) := by
    rw [value_pow_mul]
    exact ((div_lt_iff₀ hV).mp hj).le
  obtain ⟨_, b, hb, _⟩ := normalize hm hu hU (admissible_pow_mul hu z hz j) hw
  exact ⟨b, hb⟩

theorem band_finite {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) (u : Pell.Solution₁ m) :
    (band (show 0 ≤ m by omega) u).Finite := by
  let hm0 : 0 ≤ m := by omega
  let M := ⌈(m : ℝ) * value hm0 (u : ℤ√m)⌉
  let coord : ℤ√m ↪ ℤ × ℤ := ⟨fun z => (z.re, z.im), fun _ _ h =>
    Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  have hf : (Icc (0 : ℤ) M ×ˢ Icc (0 : ℤ) M).Finite :=
    (Set.finite_Icc 0 M).prod (Set.finite_Icc 0 M)
  refine (hf.preimage_embedding coord).subset ?_
  intro z hz
  obtain ⟨n, hn, hX, hY⟩ := point_of_index hm hns hz.1 hz.2.1
  have hX0 : 0 ≤ z.re := by
    rw [hX, center]
    have hN := mul_le_mul_of_nonneg_left (show 1 ≤ n by have := hn.1; omega) hm0
    omega
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < value hm0 z := lt_of_lt_of_le (by linarith) hz.2.1
  have hY0 := (imag_pos_of_value hm hz.1 hV).le
  have hX0' : (0 : ℝ) ≤ z.re := by exact_mod_cast hX0
  have hY0' : (0 : ℝ) ≤ z.im := by exact_mod_cast hY0
  have hS := sqrt_large hm
  have hvEq := value_eq hm0 z
  have hcap : value hm0 z ≤ (M : ℝ) := hz.2.2.le.trans (Int.le_ceil _)
  have hXU : (z.re : ℝ) ≤ (M : ℝ) := by
    linarith only [hcap, hvEq, mul_nonneg hY0' (Real.sqrt_nonneg (m : ℝ))]
  have hYU : (z.im : ℝ) ≤ (M : ℝ) := by
    linarith only [hcap, hvEq, hX0', le_mul_of_one_le_right hY0' hS.le]
  exact ⟨⟨hX0, by exact_mod_cast hXU⟩, ⟨hY0, by exact_mod_cast hYU⟩⟩

/-- Height order and board-index order agree throughout the positive solution set. -/
theorem re_lt_of_value_lt {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) {a b : ℤ√m}
    (ha : Admissible a) (hb : Admissible b) (ha' : (m : ℝ) ≤ value (show 0 ≤ m by omega) a)
    (hb' : (m : ℝ) ≤ value (show 0 ≤ m by omega) b)
    (hlt : value (show 0 ≤ m by omega) a < value (show 0 ≤ m by omega) b) : a.re < b.re := by
  obtain ⟨i, _, hai, hai'⟩ := point_of_index hm hns ha ha'
  obtain ⟨j, _, hbj, hbj'⟩ := point_of_index hm hns hb hb'
  by_contra! h
  have hm0 : 0 < m := by omega
  have hij : j ≤ i := by
    rw [hai, hbj, center, center] at h
    by_contra! h'
    linarith only [h, mul_lt_mul_of_pos_left h' hm0]
  have hIm : b.im ≤ a.im := by
    rw [hai', hbj']
    exact Int.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (Real.sqrt_nonneg _))
  have hIm' : (b.im : ℝ) ≤ a.im := by exact_mod_cast hIm
  have hRe' : (b.re : ℝ) ≤ a.re := by exact_mod_cast h
  rw [value_eq, value_eq] at hlt
  exact hlt.not_ge (add_le_add hRe' (mul_le_mul_of_nonneg_right hIm' (Real.sqrt_nonneg _)))


end Cloitre

open scoped Zsqrtd

namespace Cloitre

/-- A single ordered block of Pell orbits, repeated by multiplication by a fixed unit. -/
structure OrbitOrder (m : ℤ) (hm : 2 ≤ m) where
  period : ℕ
  period_pos : 0 < period
  unit : Pell.Solution₁ m
  unit_residue : m ∣ unit.x - 1
  point : ℕ → ℤ√m
  admissible : ∀ k, Admissible (point k)
  height : ∀ k, (m : ℝ) ≤ value (show 0 ≤ m by omega) (point k)
  increasing : StrictMono fun k => (point k).re
  covers : ∀ z : ℤ√m, Admissible z → (m : ℝ) ≤ value (show 0 ≤ m by omega) z →
    ∃ k, point k = z
  translate : ∀ k, point (k + period) = (unit : ℤ√m) * point k

noncomputable def orbitOrder {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) : OrbitOrder m hm := by
  classical
  let hm0 : 0 ≤ m := by omega
  let unitExists := exists_unit hm hns
  let u := unitExists.choose
  have hU : 1 < value hm0 (u : ℤ√m) := unitExists.choose_spec.1
  have hu : m ∣ u.x - 1 := unitExists.choose_spec.2
  let U := value hm0 (u : ℤ√m)
  have hU0 : 0 < U := lt_trans zero_lt_one hU
  have hMr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hv : Function.Injective (value hm0) := by
    apply Zsqrtd.lift_injective
    intro a ha
    exact hns ⟨a, ha⟩
  letI : LinearOrder (ℤ√m) := LinearOrder.lift' (value hm0) hv
  let hf := band_finite hm hns u
  let s := hf.toFinset
  let L := s.card
  have hL : 0 < L := Finset.card_pos.mpr (hf.toFinset_nonempty.mpr (band_nonempty hm hu hU))
  let e : Fin L ≃o s := s.orderIsoOfFin rfl
  let rem (k : ℕ) : Fin L := ⟨k % L, Nat.mod_lt _ hL⟩
  let b (k : ℕ) : ℤ√m := (e (rem k)).val
  have hb (k : ℕ) : b k ∈ band hm0 u := hf.mem_toFinset.mp (e (rem k)).property
  let p (k : ℕ) : ℤ√m := ((u ^ (k / L) : Pell.Solution₁ m) : ℤ√m) * b k
  have hP (k : ℕ) : Admissible (p k) ∧ (m : ℝ) ≤ value hm0 (p k) :=
    lift_band hm hu hU (hb k) (k / L)
  have hval (k : ℕ) : value hm0 (p k) = U ^ (k / L) * value hm0 (b k) :=
    value_pow_mul hm0 u (b k) (k / L)
  have hinterval (k : ℕ) :
      (m : ℝ) * U ^ (k / L) ≤ value hm0 (p k) ∧
        value hm0 (p k) < (m : ℝ) * U ^ (k / L + 1) := by
    rw [hval k]
    constructor
    · simpa only [mul_comm (m : ℝ)] using
        mul_le_mul_of_nonneg_left (hb k).2.1 (pow_nonneg hU0.le _)
    · calc
        _ < U ^ (k / L) * ((m : ℝ) * U) := mul_lt_mul_of_pos_left (hb k).2.2 (pow_pos hU0 _)
        _ = _ := by rw [pow_succ]; ring
  refine ⟨L, hL, u, hu, p, fun k => (hP k).1, fun k => (hP k).2, ?_, ?_, ?_⟩
  · intro i j hij
    apply re_lt_of_value_lt hm hns (hP i).1 (hP j).1 (hP i).2 (hP j).2
    obtain hq | hq := (Nat.div_le_div_right (c := L) hij.le).lt_or_eq
    · calc
        _ < (m : ℝ) * U ^ (i / L + 1) := (hinterval i).2
        _ ≤ (m : ℝ) * U ^ (j / L) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU.le (by omega)) hMr.le
        _ ≤ _ := (hinterval j).1
    · have hR : rem i < rem j := by
        have hi := Nat.mod_add_div i L
        have hj := Nat.mod_add_div j L
        rw [hq] at hi
        change i % L < j % L
        omega
      have hB : value hm0 (b i) < value hm0 (b j) := e.strictMono hR
      rw [hval i, hval j, hq]
      exact mul_lt_mul_of_pos_left hB (pow_pos hU0 _)
  · intro z hz hheight
    obtain ⟨j, rep, hrep, heq⟩ := normalize hm hu hU hz hheight
    let rep' : s := ⟨rep, hf.mem_toFinset.mpr hrep⟩
    let i : Fin L := e.symm rep'
    let k : ℕ := i.val + j * L
    have hdiv : k / L = j := by
      dsimp [k]
      rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt i.isLt, zero_add]
    have hrem : rem k = i := by
      apply Fin.ext
      change (i.val + j * L) % L = i.val
      rw [Nat.add_comm, Nat.mul_add_mod', Nat.mod_eq_of_lt i.isLt]
    refine ⟨k, ?_⟩
    change ((u ^ (k / L) : Pell.Solution₁ m) : ℤ√m) * (e (rem k)).val = z
    rw [hdiv, hrem]
    change ((u ^ j : Pell.Solution₁ m) : ℤ√m) * (e (e.symm rep')).val = z
    rw [e.apply_symm_apply]
    exact heq
  · intro k
    have hrem : rem (k + L) = rem k := by apply Fin.ext; exact Nat.add_mod_right _ _
    change ((u ^ ((k + L) / L) : Pell.Solution₁ m) : ℤ√m) * (e (rem (k + L))).val =
      (u : ℤ√m) * (((u ^ (k / L) : Pell.Solution₁ m) : ℤ√m) * (e (rem k)).val)
    rw [hrem, Nat.add_div_right _ hL, pow_succ']
    rw [← mul_assoc]
    rfl

namespace OrbitOrder

variable {m : ℤ} {hm : 2 ≤ m} (e : OrbitOrder m hm)

/-- The increasing enumeration of positive solutions, with zero-based sequence indices. -/
def term (k : ℕ) : ℤ := ((e.point k).re + 1) / m

theorem re_eq (k : ℕ) : (e.point k).re + 1 = m * e.term k := by
  unfold term
  rw [mul_comm, Int.ediv_mul_cancel (e.admissible k).1]

theorem term_isTerm (hns : ¬ IsSquare m) (k : ℕ) : IsTerm m (e.term k) := by
  obtain ⟨n, hn, hn'⟩ := point_of_index hm hns (e.admissible k) (e.height k)
  have hEq : m * e.term k = m * n := by rw [← e.re_eq, hn'.1, center]; ring
  have hi := mul_left_cancel₀ (show m ≠ 0 by omega) hEq
  rwa [hi]

theorem term_strictMono : StrictMono e.term := by
  intro i j hij
  have hi := e.re_eq i
  have hj := e.re_eq j
  have h := e.increasing hij
  by_contra! hc
  linarith only [hi, hj, h, mul_le_mul_of_nonneg_left hc (show 0 ≤ m by omega)]

theorem term_range (hns : ¬ IsSquare m) (n : ℤ) : n ∈ Set.range e.term ↔ IsTerm m n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact e.term_isTerm hns k
  · intro hn
    obtain ⟨z, hz, hheight, hX⟩ := term_point hm hns hn
    obtain ⟨k, hk⟩ := e.covers z hz hheight
    have h : m * e.term k = m * n := by rw [← e.re_eq, hk, hX, center]; ring
    exact ⟨k, mul_left_cancel₀ (show m ≠ 0 by omega) h⟩

end OrbitOrder


end Cloitre

open scoped Zsqrtd

namespace Cloitre

def det {m : ℤ} (p q : ℤ√m) : ℤ := p.re * q.im - p.im * q.re

private theorem mixed_norm_independent {m : ℤ} (hm : 2 ≤ m) {p q : ℤ√m}
    (hp : Admissible p) (hq : Admissible q) (hx : 0 < p.re) (hy : 0 < q.re)
    (h : (m - 1) * q.re ^ 2 = (2 * m - 1) * p.re ^ 2) : False := by
  have hc : IsCoprime (m - 1) (2 * m - 1) := ⟨-2, 1, by ring⟩
  have hR : ((m : ℚ) - 1) * (q.re : ℚ) ^ 2 = (2 * (m : ℚ) - 1) * (p.re : ℚ) ^ 2 := by
    exact_mod_cast h
  have hX : (p.re : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hS : IsSquare ((m - 1) * (2 * m - 1)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨((m : ℚ) - 1) * (q.re : ℚ) / (p.re : ℚ), ?_⟩
    push_cast
    field_simp [hX]
    linear_combination -((m : ℚ) - 1) * hR
  obtain ⟨s, hs⟩ := hS
  have hSq : (m - 1) * (2 * m - 1) = s ^ 2 := by simpa only [pow_two] using hs
  obtain ⟨a, ha⟩ := Int.sq_of_isCoprime hc hSq
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hc.symm (by rwa [mul_comm])
  let A := |a|
  let B := |b|
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hA : A ^ 2 = m - 1 := by
    dsimp [A]
    rw [sq_abs]
    rcases ha with H | H
    · exact H.symm
    · nlinarith [sq_nonneg a]
  have hB : B ^ 2 = 2 * m - 1 := by
    dsimp [B]
    rw [sq_abs]
    rcases hb with H | H
    · exact H.symm
    · nlinarith [sq_nonneg b]
  have hAB : A < B := by
    by_contra! hc'
    nlinarith only [hA, hB, hm, pow_le_pow_left₀ hB0 hc' 2]
  have hBm : B < m := by
    by_contra! hc'
    have hm' : 0 ≤ m := by omega
    have hM : 0 < (m - 1) ^ 2 := pow_pos (by omega) _
    nlinarith only [pow_le_pow_left₀ hm' hc' 2, hB, hM]
  have hprod : A * q.re = B * p.re := by
    have heq : (A * q.re) ^ 2 = (B * p.re) ^ 2 := by rw [mul_pow, mul_pow, hA, hB, h]
    have hfac : (A * q.re - B * p.re) * (A * q.re + B * p.re) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hfac with H | H
    · omega
    · have hBpos : 0 < B := hA0.trans_lt hAB
      linarith only [H, mul_nonneg hA0 hy.le, mul_pos hBpos hx]
  obtain ⟨i, hi⟩ := hp.1
  obtain ⟨j, hj⟩ := hq.1
  have hdvd : m ∣ B - A := ⟨B * i - A * j, by
    linear_combination hprod + B * hi - A * hj⟩
  have hle := Int.le_of_dvd (sub_pos.mpr hAB) hdvd
  omega

theorem det_ne_zero {m : ℤ} (hm : 2 ≤ m) {p q : ℤ√m}
    (hp : Admissible p) (hq : Admissible q) (hx : 0 < p.re) (hxy : p.re < q.re) :
    det p q ≠ 0 := by
  intro hd
  have hy := hx.trans hxy
  have heq : p.re * q.im = p.im * q.re := sub_eq_zero.mp hd
  have hs : (p.re * q.im) ^ 2 = (p.im * q.re) ^ 2 := congrArg (· ^ 2) heq
  have hn : (-p.norm) * q.re ^ 2 = (-q.norm) * p.re ^ 2 := by
    rw [norm_eq_gap, norm_eq_gap, neg_neg, neg_neg, normGap, normGap]
    linear_combination -m * hs
  have hlt := pow_lt_pow_left₀ hxy hx.le (by norm_num : (2 : ℕ) ≠ 0)
  rcases hp.2 with hp' | hp' <;> rcases hq.2 with hq' | hq'
  · simp only [hp', hq', neg_neg] at hn
    exact (mul_lt_mul_of_pos_left hlt (by omega : 0 < m - 1)).ne hn.symm
  · simp only [hp', hq', neg_neg] at hn
    exact mixed_norm_independent hm hp hq hx hy hn
  · simp only [hp', hq', neg_neg] at hn
    exact mixed_norm_independent hm hq hp hy hx hn.symm
  · simp only [hp', hq', neg_neg] at hn
    exact (mul_lt_mul_of_pos_left hlt (by omega : 0 < 2 * m - 1)).ne hn.symm

theorem det_unit {m : ℤ} (u : Pell.Solution₁ m) (p q : ℤ√m) :
    det ((u : ℤ√m) * p) ((u : ℤ√m) * q) = det p q := by
  have hN : (u : ℤ√m).re ^ 2 - m * (u : ℤ√m).im ^ 2 = 1 := u.prop
  unfold det
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  linear_combination (p.re * q.im - p.im * q.re) * hN

namespace OrbitOrder

variable {m : ℤ} {hm : 2 ≤ m} (e : OrbitOrder m hm)

theorem re_pos (hns : ¬ IsSquare m) (k : ℕ) : 0 < (e.point k).re := by
  have hn := (e.term_isTerm hns k).1
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ e.term k by omega) (show 0 ≤ m by omega)
  linarith only [h, e.re_eq k, hm]

theorem lag_recurrence : ∃ c : ℤ, ∀ k : ℕ,
    e.term (k + e.period + e.period) = 2 * e.unit.x * e.term (k + e.period) - e.term k + c := by
  obtain ⟨q, hq⟩ := e.unit_residue
  refine ⟨-2 * q, ?_⟩
  intro k
  let U : ℤ√m := ↑e.unit
  have hN : U.re ^ 2 - m * U.im ^ 2 = 1 := e.unit.prop
  have hP : (U * (U * e.point k)).re + (e.point k).re = 2 * U.re * (U * e.point k).re := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    linear_combination -(e.point k).re * hN
  have hU : U.re = e.unit.x := rfl
  rw [hU] at hP
  change ((e.unit : ℤ√m) * ((e.unit : ℤ√m) * e.point k)).re + (e.point k).re =
    2 * e.unit.x * ((e.unit : ℤ√m) * e.point k).re at hP
  rw [← e.translate k, ← e.translate (k + e.period)] at hP
  apply mul_left_cancel₀ (show m ≠ 0 by omega)
  linear_combination hP - e.re_eq (k + e.period + e.period) - e.re_eq k +
    (2 * e.unit.x) * e.re_eq (k + e.period) - 2 * hq

def prevCoeff (gap k : ℕ) : ℚ :=
  (det (e.point k) (e.point (k + gap + 1)) : ℚ) / (det (e.point k) (e.point (k + gap)) : ℚ)

def olderCoeff (gap k : ℕ) : ℚ :=
  (det (e.point (k + gap + 1)) (e.point (k + gap)) : ℚ) /
    (det (e.point k) (e.point (k + gap)) : ℚ)

def constant (gap k : ℕ) : ℚ := (1 - e.prevCoeff gap k - e.olderCoeff gap k) / (m : ℚ)

theorem prevCoeff_periodic (gap : ℕ) : Function.Periodic (e.prevCoeff gap) e.period := by
  intro k
  have h (i : ℕ) : e.point (k + e.period + i) = (e.unit : ℤ√m) * e.point (k + i) := by
    rw [Nat.add_right_comm, e.translate]
  simp only [prevCoeff, Nat.add_assoc _ gap, e.translate, h, det_unit]

theorem olderCoeff_periodic (gap : ℕ) : Function.Periodic (e.olderCoeff gap) e.period := by
  intro k
  have h (i : ℕ) : e.point (k + e.period + i) = (e.unit : ℤ√m) * e.point (k + i) := by
    rw [Nat.add_right_comm, e.translate]
  simp only [olderCoeff, Nat.add_assoc _ gap, e.translate, h, det_unit]

theorem constant_periodic (gap : ℕ) : Function.Periodic (e.constant gap) e.period := by
  intro k
  simp only [constant, e.prevCoeff_periodic gap k, e.olderCoeff_periodic gap k]

private theorem det_cast_ne_zero (hns : ¬ IsSquare m) {i j : ℕ} (hij : i < j) :
    (det (e.point i) (e.point j) : ℚ) ≠ 0 := by
  exact_mod_cast det_ne_zero hm (e.admissible i) (e.admissible j) (e.re_pos hns i)
    (e.increasing hij)

theorem olderCoeff_ne_zero (hns : ¬ IsSquare m) {gap : ℕ} (hgap : 0 < gap) (k : ℕ) :
    e.olderCoeff gap k ≠ 0 := by
  have hNum := e.det_cast_ne_zero hns (Nat.lt_succ_self (k + gap))
  have hSwap : det (e.point (k + gap + 1)) (e.point (k + gap)) =
      -det (e.point (k + gap)) (e.point (k + gap + 1)) := by unfold det; ring
  unfold olderCoeff
  rw [hSwap, Int.cast_neg]
  exact div_ne_zero (neg_ne_zero.mpr hNum) (e.det_cast_ne_zero hns (by omega))

theorem re_recurrence (hns : ¬ IsSquare m) {gap : ℕ} (hgap : 0 < gap) (k : ℕ) :
    ((e.point (k + gap + 1)).re : ℚ) = e.prevCoeff gap k * ((e.point (k + gap)).re : ℚ) +
      e.olderCoeff gap k * ((e.point k).re : ℚ) := by
  have hn := e.det_cast_ne_zero hns (show k < k + gap by omega)
  unfold prevCoeff olderCoeff
  field_simp [hn]
  unfold det
  push_cast
  ring

theorem affine_recurrence (hns : ¬ IsSquare m) {gap : ℕ} (hgap : 0 < gap) (k : ℕ) :
    (e.term (k + gap + 1) : ℚ) = e.prevCoeff gap k * (e.term (k + gap) : ℚ) +
      e.olderCoeff gap k * (e.term k : ℚ) + e.constant gap k := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hR (i : ℕ) : ((e.point i).re : ℚ) + 1 = (m : ℚ) * (e.term i : ℚ) := by
    exact_mod_cast e.re_eq i
  have hc : (m : ℚ) * e.constant gap k = 1 - e.prevCoeff gap k - e.olderCoeff gap k := by
    unfold constant
    field_simp [hm0]
  apply mul_left_cancel₀ hm0
  linear_combination -hR (k + gap + 1) + e.prevCoeff gap k * hR (k + gap) +
    e.olderCoeff gap k * hR k - hc + e.re_recurrence hns hgap k

end OrbitOrder

/-- A single period works for every prescribed recurrence order. -/
theorem periodic_all_orders {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ (L : ℕ) (a : ℕ → ℤ),
      0 < L ∧ StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsTerm m n) ∧
      ∀ order : ℕ, 2 ≤ order → ∃ b c d : ℕ → ℚ,
        Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
        ∀ k : ℕ, c k ≠ 0 ∧ (a (k + order) : ℚ) =
          b k * (a (k + order - 1) : ℚ) + c k * (a k : ℚ) + d k := by
  let e := orbitOrder hm hns
  refine ⟨e.period, e.term, e.period_pos, e.term_strictMono, e.term_range hns, ?_⟩
  intro order horder
  let gap := order - 1
  have hg : 0 < gap := by dsimp [gap]; omega
  refine ⟨e.prevCoeff gap, e.olderCoeff gap, e.constant gap, e.prevCoeff_periodic gap,
    e.olderCoeff_periodic gap, e.constant_periodic gap, fun k => ⟨e.olderCoeff_ne_zero hns hg k, ?_⟩⟩
  have h1 : k + gap + 1 = k + order := by dsimp [gap]; omega
  have h2 : k + gap = k + order - 1 := by dsimp [gap]; omega
  have h := e.affine_recurrence hns hg k
  rwa [h1, h2] at h

/-- The recurrence of order `m` for the source's natural periodic-affine interpretation. -/
theorem periodic_order_m {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ (L : ℕ) (a : ℕ → ℤ) (b c d : ℕ → ℚ),
      0 < L ∧ StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsTerm m n) ∧
      Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
      ∀ k : ℕ, c k ≠ 0 ∧ (a (k + m.toNat) : ℚ) =
        b k * (a (k + m.toNat - 1) : ℚ) + c k * (a k : ℚ) + d k := by
  obtain ⟨L, a, hL, hInc, hRange, hOrders⟩ := periodic_all_orders hm hns
  obtain ⟨b, c, d, hb, hc, hd, h⟩ := hOrders m.toNat (by omega)
  exact ⟨L, a, b, c, d, hL, hInc, hRange, hb, hc, hd, h⟩


end Cloitre

theorem OMA.solution : type_of% @OMA.S_oeis_a081097_c2.main := by
  intro m hirr
  have hpos : 0 < m := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast h)] at hirr
    exact hirr ⟨0, by simp⟩
  have hns : ¬ IsSquare m := by
    rintro ⟨x, rfl⟩
    apply hirr
    refine ⟨(|x| : ℤ), ?_⟩
    push_cast
    rw [Real.sqrt_mul_self_eq_abs]
  have hm : 2 ≤ m := by
    by_contra! h
    exact hns ⟨1, by omega⟩
  obtain ⟨L, a, b, c, d, hL, ha, hr, hb, hc, hd, hrec⟩ :=
    Cloitre.periodic_order_m hm hns
  exact ⟨a, L, b, c, d, ha, fun n => (hr n).trans (Cloitre.isTerm_iff_source hpos.ne'),
    hL, hb, hc, hd, hrec⟩
