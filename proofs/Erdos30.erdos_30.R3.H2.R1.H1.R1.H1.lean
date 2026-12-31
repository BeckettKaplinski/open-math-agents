import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H1_R1

-- Step Erdos30.erdos_30.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R3.H2.R1.H1.R1
-- Credit: @PythonProgrammer77

/-!
# A two-scale estimate for the sumset of a Sidon set

Use the Erdős–Turán count of representations by a short shift at widths w and 2w.
At the left endpoint the first two blocks of w consecutive entries of the long
convolution are determined by the corresponding blocks of the short one. A weighted
sum of the four squared errors is bounded below pointwise. This gives enough slack
to absorb the lower-order terms in the exact formula for the sumset.

For context, the improvement of the unit coefficient in the cardinality bound is
known from Balogh, Füredi and Roy, *An upper bound on the size of Sidon sets*
(arXiv:2103.15850). For related smoothing bounds see also Hou and Zhao
(arXiv:2607.01169). We prove all needed moment estimates directly.
-/

namespace SidonHalfWindows

open Finset
open scoped Pointwise

def posn (p : ℕ × ℕ) : ℕ := p.1 + p.2

def code (p : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if p.1.2 = p.2.2 then .inr p.1 else .inl (p.1.2, p.2.2)

/-- For distinct shifts a collision determines an ordered difference of the
original set. For equal shifts the collision is diagonal. -/
lemma collisions (A : Finset ℕ) (hS : IsSidon (A : Set ℕ)) (t : ℕ) :
    let B := A ×ˢ range t
    ((B ×ˢ B).filter (fun p => posn p.1 = posn p.2)).card ≤ t * t + A.card * t := by
  intro B
  let C := (B ×ˢ B).filter (fun p => posn p.1 = posn p.2)
  have h : C.card ≤ ((range t ×ˢ range t).disjSum B).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨⟨a, i⟩, b, j⟩ hp
      simp only [C, B, mem_coe, mem_filter, mem_product] at hp
      apply mem_disjSum.mpr
      by_cases hij : i = j
      · exact Or.inr ⟨(a, i), mem_product.mpr hp.1.1, by simp [code, hij]⟩
      · exact Or.inl ⟨(i, j), mem_product.mpr ⟨hp.1.1.2, hp.1.2.2⟩, by simp [code, hij]⟩
    · rintro ⟨⟨a, i⟩, b, j⟩ hp ⟨⟨c, k⟩, d, l⟩ hq he
      simp only [C, B, mem_coe, mem_filter, mem_product] at hp hq
      simp only [posn] at hp hq
      simp only [code] at he
      split_ifs at he with hi hk hk
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        simp only [Prod.mk.injEq]
        omega
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
        have heq : a + d = b + c := by omega
        rcases hS a hp.1.1.1 b hp.1.2.1 d hq.1.2.1 c hq.1.1.1 heq with h | h
        · omega
        · simp only [Prod.mk.injEq]
          omega
  simpa only [C, B, card_disjSum, card_product, card_range] using h

noncomputable def occ (A : Finset ℕ) (t x : ℕ) : ℝ :=
  (((A ×ˢ range t).filter fun p => posn p = x).card : ℝ)

lemma mass {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range (N + 1)) (t : ℕ) :
    ∑ x ∈ range (N + t), occ A t x = A.card * (t : ℝ) := by
  have hm : ∀ p ∈ A ×ˢ range t, posn p ∈ range (N + t) := by
    rintro ⟨a, i⟩ hp
    obtain ⟨ha, hi⟩ := mem_product.mp hp
    have ha' := mem_range.mp (hA ha)
    have hi' := mem_range.mp hi
    apply mem_range.mpr
    change a + i < N + t
    omega
  unfold occ
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem hm,
    card_product, card_range, Nat.cast_mul]

lemma squares {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) (t n : ℕ) :
    ∑ x ∈ range n, occ A t x ^ 2 ≤ (t : ℝ) * t + A.card * (t : ℝ) := by
  let B := A ×ˢ range t
  let C := (B ×ˢ B).filter (fun p => posn p.1 = posn p.2)
  have h (x : ℕ) : C.filter (fun p => posn p.1 = x) =
      (B.filter fun p => posn p = x) ×ˢ (B.filter fun p => posn p = x) := by
    ext p
    simp only [C, mem_filter, mem_product]
    grind
  calc
    _ = ∑ x ∈ range n, ((C.filter (fun p => posn p.1 = x)).card : ℝ) := by
        apply sum_congr rfl
        intro x _
        rw [h, card_product, Nat.cast_mul, sq]
        rfl
    _ ≤ (C.card : ℝ) := by
        rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter C (range n) (fun p => posn p.1)]
        exact Nat.cast_le.mpr (card_filter_le _ _)
    _ ≤ _ := by exact_mod_cast collisions A hS t

noncomputable def energy (A : Finset ℕ) (N t : ℕ) (b : ℝ) : ℝ :=
  ∑ x ∈ range (N + t), (occ A t x - b) ^ 2

def upper (n k t b : ℝ) : ℝ :=
  t * t + k * t - 2 * b * (k * t) + (n + t) * b ^ 2

lemma energy_le {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range (N + 1))
    (hS : IsSidon (A : Set ℕ)) (t : ℕ) (b : ℝ) :
    energy A N t b ≤ upper N A.card t b := by
  unfold energy upper
  simp_rw [show ∀ z : ℝ, (z - b) ^ 2 = z ^ 2 - 2 * b * z + b ^ 2 from
    fun z => by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass hA, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add]
  linarith only [squares hS t (N + t)]

lemma expand (A : Finset ℕ) (t x : ℕ) :
    occ A t x = ∑ a ∈ A, ∑ i ∈ range t, if a + i = x then (1 : ℝ) else 0 := by
  unfold occ
  rw [← sum_boole, sum_product]
  rfl

lemma blocks {x w : ℕ} (hx : x < w) (A : Finset ℕ) :
    occ A (w + w) x = occ A w x ∧
    occ A (w + w) (w + x) = occ A w (w + x) + occ A w x := by
  simp only [expand, sum_range_add]
  constructor
  · apply sum_congr rfl
    intro a _
    rw [sum_eq_zero (s := range w) (f := fun i =>
      if a + (w + i) = x then (1 : ℝ) else 0) (fun i _ => if_neg (by omega)), add_zero]
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [show a + (w + i) = w + (a + i) by omega, Nat.add_right_inj]

/-- In the first two blocks the four errors cannot vanish simultaneously.
Completing the square gives the constant 2/5 with weight 10. -/
lemma four_errors (x y a : ℝ) :
    2 / 5 * a ^ 2 ≤ (x - a / 2) ^ 2 + (y - a / 2) ^ 2 +
      10 * ((x - a) ^ 2 + (y + x - a) ^ 2) := by
  linear_combination
    sq_nonneg (x - a / 2 - 2 * a / 5) +
    sq_nonneg (y - a / 2 + 2 * a / 5) +
    10 * sq_nonneg (x - a + 2 * a / 25) +
    10 * sq_nonneg (y + x - a - a / 25)

lemma prefix_le (A : Finset ℕ) (N t w : ℕ) (h : w + w ≤ N + t) (b : ℝ) :
    (∑ x ∈ range w, ((occ A t x - b) ^ 2 + (occ A t (w + x) - b) ^ 2)) ≤
      energy A N t b := by
  have hle := sum_le_sum_of_subset_of_nonneg
    (f := fun x => (occ A t x - b) ^ 2) (range_mono h)
    (fun x _ _ => sq_nonneg _)
  rw [sum_range_add] at hle
  rw [sum_add_distrib]
  exact hle

lemma combine {N w : ℕ} {A : Finset ℕ} (hA : A ⊆ range (N + 1))
    (hS : IsSidon (A : Set ℕ)) (hw : w ≤ N) (a : ℝ) :
    w * (2 / 5 * a ^ 2) ≤ upper N A.card w (a / 2) +
      10 * upper N A.card (2 * (w : ℝ)) a := by
  let err (t : ℕ) (b : ℝ) (x : ℕ) :=
    (occ A t x - b) ^ 2 + (occ A t (w + x) - b) ^ 2
  have hsum : (∑ _x ∈ range w, 2 / 5 * a ^ 2) ≤
      ∑ x ∈ range w, (err w (a / 2) x + 10 * err (w + w) a x) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨h₁, h₂⟩ := blocks (mem_range.mp hx) A
    unfold err
    rw [h₁, h₂]
    exact four_errors _ _ _
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  have hshort := (prefix_le A N w w (by omega) (a / 2)).trans (energy_le hA hS w (a / 2))
  have hlong := (prefix_le A N (w + w) w (by omega) a).trans (energy_le hA hS (w + w) a)
  rw [Nat.cast_add, ← two_mul (w : ℝ)] at hlong
  exact hsum.trans (add_le_add hshort (mul_le_mul_of_nonneg_left hlong (by norm_num)))

/-- The rounding loss in the combined upper bound is just
41 times the squared distance of w from a³/2. -/
lemma size_estimate {a w k : ℝ} (ha : 1000 ≤ a) (hw : 1 ≤ w)
    (hf : w ≤ a ^ 3 / 2) (hg : a ^ 3 / 2 < w + 1)
    (h : w * (2 / 5 * a ^ 2) ≤ upper (a ^ 4) k w (a / 2) +
      10 * upper (a ^ 4) k (2 * w) a) :
    k < a ^ 2 + 0.998 * a := by
  by_contra! hk
  have rounding : (w - a ^ 3 / 2) ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ w - a ^ 3 / 2 + 1 by linarith)
      (show 0 ≤ 1 - (w - a ^ 3 / 2) by linarith)]
  have slack : 41 < 0.068 * a ^ 2 - 20.958 * a := by
    nlinarith only [ha, sq_nonneg (a - 1000)]
  have small := mul_le_mul_of_nonneg_left hk
    (mul_nonneg (show 0 ≤ w by linarith) (show 0 ≤ 41 * a - 21 by linarith))
  have big := mul_lt_mul_of_pos_left slack (show 0 < w by linarith)
  unfold upper at h
  linarith only [small, big, rounding, hw, h]

lemma transfer {a k : ℝ} (ha : 1000 ≤ a) (hk : 0 ≤ k) (hb : k < a ^ 2 + 0.998 * a) :
    k * (k + 1) / 2 ≤ a ^ 4 / 2 + a ^ 3 := by
  have h := mul_le_mul hb.le (add_le_add_left hb.le 1)
    (show 0 ≤ k + 1 by linarith) (hk.trans hb.le)
  have h₂ : 1000 * a ≤ a ^ 2 := by nlinarith
  have h₃ : 1000 * a ^ 2 ≤ a ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  linarith only [ha, h₂, h₃, h]

end SidonHalfWindows

open SidonHalfWindows

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H1_R1.H1 := by
  refine ⟨1000 ^ 4, ?_⟩
  intro N hN A hS hA
  let a : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha4 : a ^ 4 = (N : ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have ha : 1000 ≤ a := by
    have h : (1000 : ℝ) ^ 4 ≤ a ^ 4 := by rw [ha4]; exact_mod_cast hN
    exact le_of_pow_le_pow_left₀ (by norm_num) ha0 h
  have ha3 : a ^ 3 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    unfold a
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  let w := ⌊a ^ 3 / 2⌋₊
  have hf : (w : ℝ) ≤ a ^ 3 / 2 := Nat.floor_le (by positivity)
  have hg : a ^ 3 / 2 < (w : ℝ) + 1 := Nat.lt_floor_add_one _
  have hw : 1 ≤ (w : ℝ) := by
    have h : (1000 : ℝ) ^ 3 ≤ a ^ 3 := by gcongr
    linarith
  have hwN : w ≤ N := by
    have hle : (w : ℝ) ≤ (N : ℝ) := by
      rw [← ha4]
      nlinarith only [hf, mul_nonneg (pow_nonneg ha0 3) (show 0 ≤ a - 1 / 2 by linarith)]
    exact_mod_cast hle
  have h := combine hA hS hwN a
  rw [← ha4] at h
  have hb := size_estimate ha hw hf hg h
  rw [OMA.R_Erdos30_erdos_30_R3_H2_R1.sumset_card_real A hS, ← ha3, ← ha4]
  exact transfer ha (by positivity) hb
