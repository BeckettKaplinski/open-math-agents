import OMAStatements.S_tcs500_7454_efficient_split_state_non_malleable_code

-- Reduction tcs500-7454-efficient-split-state-non-malleable-code.R1 of Efficient split-state non-malleable codes approaching capacity
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_tcs500_7454_efficient_split_state_non_malleable_code_R1

open OMA.S_tcs500_7454_efficient_split_state_non_malleable_code
open Finset
open scoped BigOperators
open Classical

/- The short tag and geometric mask are motivated by the abstract of
   Xukun Wang and Hu Tan, IACR ePrint 2026/3647, version 1.
   The lemmas below prove the transfer to one simulator for every message.
   Both construction hypotheses remain open in this reduction.

   For H1 see Xin Li, ECCC TR26-350, Theorem 1.9. Take a short prefix.
   For the first estimate partition by the distinct rows or columns of w.
   For the second, partition by the predicted tag and the first coordinate
   that moved. On each large rectangle the fiber bounds retain min-entropy
   in both transformed sources. Use non-malleable extraction on the original
   pair and ordinary extraction on the transformed pair. -/

def H1 : Prop :=
  let r := fun k => k / Nat.sqrt (Nat.log 2 k)
  let b := fun k => (Nat.log 2 k)^2
  let S := fun k => Block (k + 2*r k)
  let U := fun k => Block (b k)
  ∃ (T : ∀ k, S k → S k → U k), (∃ p, polyTime p ∧ ∀ k x y, p (pack [ones k, List.ofFn x, List.ofFn y]) = List.ofFn (T k x y)) ∧
  ∃ N, ∀ k ≥ N,
    let q := (2:ℝ)^b k
    let h := (2:ℝ)^(r k/8)
    let I := Block (r k)
    q^2 ≤ h ∧ ∀ (X Y : I → S k), Function.Injective X → Function.Injective Y → ∀ t : U k,
    (∀ w : S k → S k → ℝ, (∀ x y, |w x y| ≤ 1) →
      ((#(univ.image w):ℝ) ≤ 3*h^2*q ∨ (#(univ.image (flip w)):ℝ) ≤ 3*h^2*q) →
      |(𝔼 i, 𝔼 j, if T k (X i) (Y j) = t then w (X i) (Y j) else 0) -
        q⁻¹ * (𝔼 i, 𝔼 j, w (X i) (Y j))| ≤ (q^2)⁻¹) ∧
    ∀ (f g : S k → S k) (a : S k → U k),
      let thin := fun (v : I → S k) i => (𝔼 j, if v j = v i then (1:ℝ) else 0) ≤ h⁻¹
      (𝔼 i, 𝔼 j, let x := X i; let y := Y j
        if T k x y = t ∧ (f x ≠ x ∨ g y ≠ y) ∧ T k (f x) (g y) = a x ∧
          thin (f ∘ X) i ∧ thin (g ∘ Y) j then (1:ℝ) else 0) ≤ 2*(q^2)⁻¹

/- H2 asks only for sampling, correctness and efficient implementation.
   A candidate uses a uniform offset and two points on translates of the
   plane u ↦ (u, au, a²u, ...) over the binary field of dimension r.
   Truncate the tail to k bits. Translate the second tail by the message.
   Average over slopes a and offsets for the variance bound. -/
def H2 : Prop :=
  let r := fun k => k / Nat.sqrt (Nat.log 2 k)
  let b := fun k => (Nat.log 2 k)^2
  let S := fun k => Block (k + 2*r k)
  let U := fun k => Block (b k)
  let w := fun k => k + 2*r k + b k
  ∀ (T : ∀ k, S k → S k → U k), (∃ p, polyTime p ∧ ∀ k x y, p (pack [ones k, List.ofFn x, List.ofFn y]) = List.ofFn (T k x y)) →
  ∃ e d, (∃ p, polyTime p ∧ ∀ k, p (ones k) = ones (w k)) ∧ efficientEncoder e ∧ polyTime d ∧
    (∀ k ≥ 1, exactCode e d k (w k)) ∧
    ∃ N, ∀ k ≥ N,
    let h := (2:ℝ)^(r k/8)
    let I := Block (r k)
    ∃ (s : ℕ) (X Y : Block k → Block s → I → S k)
      (D : S k → S k → Option (Block k)),
    (∀ m z i j, D (X m z i) (Y m z j) = some m) ∧
    (∀ m, ∀ V ∈ ({X m,Y m} : Set (Block s → I → S k)),
      (∀ z, Function.Injective (V z)) ∧
      ∀ a : S k → ℝ, (∀ x, |a x| ≤ 1) →
        (𝔼 z, ((𝔼 i, a (V z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹) ∧
    ∃ (L : S k → U k → Bits) (R : S k → Bits) (P : Bits → S k × U k) (Q : Bits → S k),
      (∀ x t, (L x t).length = w k) ∧ (∀ y, (R y).length = w k) ∧
      (∀ l r : Bits, l.length = w k → r.length = w k → ∀ o : Option (Block k),
        decodeAs d l r o ↔
          (if T k (P l).1 (Q r) = (P l).2 then D (P l).1 (Q r) else none) = o) ∧
      ∀ (m : Block k) (v : Bits → Bits → ℝ),
        (𝔼 c : Block (budget e (List.ofFn m).length), let u := e.encode (List.ofFn m) (List.ofFn c); v u.1 u.2) =
        𝔼 z, 𝔼 i, 𝔼 j, let x := X m z i; let y := Y m z j; v (L x (T k x y)) (R y)

-- Bounded real tests recover the sum of absolute deviations by choosing signs.
lemma simul_sign {O : Type} [Fintype O] (u v : O → ℝ) (δ : ℝ)
    (h : ∀ s : O → ℝ, (∀ x, |s x| ≤ 1) →
      (∑ x, s x * u x) - (∑ x, s x * v x) ≤ δ) :
    (∑ x, |u x - v x|) ≤ δ := by
  let s := fun x => if v x ≤ u x then (1 : ℝ) else -1
  have hs : ∀ x, |s x| ≤ 1 := by intro x; dsimp [s]; split <;> simp
  refine le_trans ?_ (h s hs)
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  dsimp [s]
  split
  · next ht => rw [abs_of_nonneg (sub_nonneg.mpr ht)]; simp
  · next ht => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ht))]; linarith


variable {S Z I U M : Type} [Fintype S] [Fintype Z] [Fintype I] [Fintype U] [Fintype M]
  [Nonempty S] [Nonempty Z] [Nonempty I] [Nonempty U]

lemma mean_abs_bound {A : Type} [Fintype A] [Nonempty A] {a : A → ℝ} {c : ℝ}
    (ha : ∀ i, |a i| ≤ c) : |𝔼 i, a i| ≤ c :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => ha i)

lemma bar_diff {A : Type} [Fintype A] [Nonempty A] (u : A → ℝ) {h : ℝ}
    (hpos : 0 < h) (hu : (𝔼 i, u i ^ 2) ≤ (h^6)⁻¹) :
    (𝔼 i, |u i|) ≤ (h^3)⁻¹ := by
  have p : 0 < h^3 := by positivity
  have w : (𝔼 i, |u i|) ≤ 𝔼 i, (h^3 * u i ^ 2 + (h^3)⁻¹)/2 := by
    apply expect_le_expect
    intro i _
    have he := sq_nonneg (|u i| - (h^3)⁻¹)
    rw [sub_sq, sq_abs] at he
    field_simp at he ⊢
    nlinarith
  refine w.trans ?_
  simp only [div_eq_mul_inv, ← expect_mul, expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
  have ee : h^3 * (h^6)⁻¹ = (h^3)⁻¹ := by field_simp
  linarith [mul_le_mul_of_nonneg_left hu p.le]

-- Compare one conditional product average with an independent uniform pair.
omit [Nonempty I] in
lemma panel_bar (X : Z → I → S) {h : ℝ} (hp : 0 < h)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (a : S → ℝ) (ha : ∀ x, |a x| ≤ 1) :
    (𝔼 z, |(𝔼 i, a (X z i)) - 𝔼 x, a x|) ≤ (h^3)⁻¹ := by
  apply bar_diff (fun z => (𝔼 i, a (X z i)) - 𝔼 x, a x) hp
  refine (hX a ha).trans ?_
  exact mul_le_of_le_one_left (by positivity) (expect_le univ_nonempty fun i _ => ha i)

lemma panel_box (X Y : Z → I → S) {h : ℝ} (hp : 0 < h)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (hY : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (Y z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (a b : S → ℝ) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1) :
    |(𝔼 z, 𝔼 i, 𝔼 j, a (X z i) * b (Y z j)) - (𝔼 x, 𝔼 y, a x * b y)| ≤ 2*(h^3)⁻¹ := by
  simp only [← mul_expect, ← expect_mul]
  rw [← Fintype.expect_const (ι := Z) ((𝔼 x, a x) * (𝔼 y, b y)), ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  have g := add_le_add (panel_bar X hp hX a ha) (panel_bar Y hp hY b hb)
  rw [← expect_add_distrib, ← two_mul] at g
  apply le_trans _ g
  apply expect_le_expect
  intro z _
  generalize hh : (𝔼 i, a (X z i)) = u
  generalize hh' : (𝔼 i, b (Y z i)) = v
  generalize ha' : (𝔼 x, a x) = A
  generalize hb' : (𝔼 x, b x) = B
  have hv : |v| ≤ 1 := hh' ▸ mean_abs_bound (a := fun i => b (Y z i)) fun i => hb _
  have hA : |A| ≤ 1 := ha' ▸ mean_abs_bound ha
  rw [show u*v-A*B = (u-A)*v+A*(v-B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hv)
    (mul_le_of_le_one_left (abs_nonneg _) hA)

-- Expand a table as a sum over its distinct rows, then allow transposition.
lemma panel_rows (X Y : Z → I → S) {h : ℝ} (hp : 0 < h)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (hY : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (Y z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (w : S → S → ℝ) (hw : ∀ x y, |w x y| ≤ 1) :
    |(𝔼 z, 𝔼 i, 𝔼 j, w (X z i) (Y z j)) - (𝔼 x, 𝔼 y, w x y)| ≤
       (#(univ.image w):ℝ) * (2*(h^3)⁻¹) := by
  let A := univ.image w
  have de (x y : S) : w x y = ∑ a ∈ A, (if w x = a then (1:ℝ) else 0) * a y := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq]
    rw [if_pos (show w x ∈ A from mem_image_of_mem w (mem_univ x))]
  conv_lhs =>
    arg 1
    lhs
    arg 2; ext z; arg 2; ext i; arg 2; ext j
    rw [de]
  conv_lhs =>
    arg 1
    rhs
    arg 2; ext x; arg 2; ext y
    rw [de]
  simp only [expect_sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  apply panel_box X Y hp hX hY (fun x => if w x = a then 1 else 0) a
  · intro x; split <;> simp
  · obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact hw x

lemma panel_mix (X Y : Z → I → S) {h q : ℝ} (hq : 0 < q) (hq2 : q^2 ≤ h)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (hY : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (Y z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (w : S → S → ℝ) (hw : ∀ x y, |w x y| ≤ 1)
    (hc : (#(univ.image w):ℝ) ≤ 3*h^2*q ∨ (#(univ.image (flip w)):ℝ) ≤ 3*h^2*q) :
    |(𝔼 z, 𝔼 i, 𝔼 j, w (X z i) (Y z j)) - (𝔼 x, 𝔼 y, w x y)| ≤ 6*q⁻¹ := by
  have hp := lt_of_lt_of_le (by positivity : 0 < q^2) hq2
  have hj : 3*h^2*q * (2*(h^3)⁻¹) ≤ 6*q⁻¹ := by
    field_simp
    nlinarith
  rcases hc with h1|h1
  · exact (panel_rows X Y hp hX hY w hw).trans
      ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans hj)
  · have hh := panel_rows Y X hp hY hX (flip w) (fun x y => hw y x)
    have he : (𝔼 z, 𝔼 i, 𝔼 j, flip w (Y z i) (X z j)) =
        (𝔼 z, 𝔼 i, 𝔼 j, w (X z i) (Y z j)) :=
      expect_congr rfl fun _ _ => expect_comm _ _ _
    rw [he, expect_comm univ univ (flip w)] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans hj)

-- Count heavy outputs under the uniform measure, independent of the message.
variable [DecidableEq S] [DecidableEq U] [DecidableEq M]

lemma fiber_heavy (f : S → S) {h : ℝ} (hp : 0 < h) :
    let p := fun y => 𝔼 x, if f x = y then (1:ℝ) else 0
    ((#(univ.filter (fun y => (h^2)⁻¹ ≤ p y))):ℝ) ≤ h^2 := by
  intro p
  have pt : (∑ y, p y) = 1 := by
    dsimp [p]; rw [← expect_sum_comm]; simp
  have ho : ∀ y, 0 ≤ p y := fun y => expect_nonneg fun x _ => by split <;> simp
  let A := univ.filter (fun y => (h^2)⁻¹ ≤ p y)
  have e : (∑ _y ∈ A, (h^2)⁻¹) ≤ 1 := by
    rw [← pt]
    exact (sum_le_sum (s:=A) (g:=p) fun y hy => (mem_filter.mp hy).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ho i)
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at e
  exact e

-- The second moment controls the mass of unusually large conditional fibers.
lemma light_local {h p : ℝ} (hh : 1 ≤ h) (hp : 0 ≤ p) (hl : p < (h^2)⁻¹)
    (b : Z → ℝ) (hb : (𝔼 z, (b z - p)^2) ≤ p*(h^6)⁻¹) :
    (𝔼 z, if h⁻¹ < b z then b z else 0) ≤ 4*h⁻¹*p := by
  have h0 : 0 < h := by linarith
  have h6 : (h^6)⁻¹ ≤ (h^2)⁻¹ := by
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hh (by decide : 2 ≤ 6))
  have hsq : (𝔼 z, b z ^ 2) ≤ 4 * ((h^2)⁻¹ * p) := by
    calc
      _ ≤ 𝔼 z, (2*(b z - p)^2 + 2*p^2) := expect_le_expect fun z _ => by nlinarith [sq_nonneg (b z - 2*p)]
      _ ≤ _ := by
        rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
        nlinarith [mul_le_mul_of_nonneg_left h6 hp, mul_le_mul_of_nonneg_right hl.le hp]
  calc
    _ ≤ 𝔼 z, h*b z ^ 2 := by
      apply expect_le_expect
      intro z _
      split
      · next hz =>
        have h1 := (inv_lt_iff_one_lt_mul₀ h0).mp hz
        nlinarith [mul_le_mul_of_nonneg_right h1.le ((by positivity : 0 < h⁻¹).trans hz).le]
      · positivity
    _ ≤ _ := by
      rw [← mul_expect]
      apply (mul_le_mul_of_nonneg_left hsq h0.le).trans
      apply le_of_eq
      field_simp

omit [Nonempty I] in
lemma trim_panel (X : Z → I → S) {h q : ℝ} (hq : 1 ≤ q) (hq2 : q^2 ≤ h)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (f : S → S) :
    let A := univ.filter (fun y => (h^2)⁻¹ ≤ 𝔼 x, if f x = y then (1:ℝ) else 0)
    (𝔼 z, 𝔼 i, if f (X z i) ∉ A ∧
        ¬ (𝔼 j, if f (X z j) = f (X z i) then (1:ℝ) else 0) ≤ h⁻¹
        then (1:ℝ) else 0) ≤ 4*(q^2)⁻¹ := by
  have hh : 1 ≤ h := (one_le_pow₀ hq).trans hq2
  let p := fun y => 𝔼 x, if f x = y then (1:ℝ) else 0
  let A := univ.filter (fun y => (h^2)⁻¹ ≤ p y)
  let b := fun z y => 𝔼 i, if f (X z i) = y then (1:ℝ) else 0
  dsimp only
  have hsum : (∑ y, p y) = 1 := by dsimp [p]; rw [← expect_sum_comm]; simp
  let c := fun z y => if y ∉ A ∧ ¬ b z y ≤ h⁻¹ then (1:ℝ) else 0
  have hz (z : Z) : (𝔼 i, c z (f (X z i))) = ∑ y, b z y * c z y := by
    dsimp only [b]
    simp_rw [expect_mul, ← expect_sum_comm, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq]
  change (𝔼 z, 𝔼 i, c z (f (X z i))) ≤ _
  simp_rw [hz, expect_sum_comm]
  calc
    _ ≤ ∑ y, 4*h⁻¹*p y := by
      refine sum_le_sum fun y _ => ?_
      have h0 : 0 ≤ p y := expect_nonneg fun x _ => by split <;> norm_num
      by_cases hy : y ∈ A
      · simp [c, hy]; positivity
      have hl : p y < (h^2)⁻¹ := by simpa [A] using hy
      have hv := hX (fun x => if f x = y then 1 else 0) (by intro x; split <;> simp)
      simp only [apply_ite abs, abs_one, abs_zero] at hv
      simpa only [c, hy, not_false_eq_true, true_and, not_le, mul_ite, mul_one, mul_zero] using
        (light_local hh h0 hl (fun z => b z y) hv)
    _ ≤ _ := by
      rw [← mul_sum, hsum, mul_one]
      gcongr

-- First condition on a single tag. Pay for the distinct rows only in the mixing step.
omit [DecidableEq S] [Fintype U] [Nonempty U] in
lemma tagged_rows (X Y : Z → I → S) {h q : ℝ} (hq : 0 < q) (hq2 : q^2 ≤ h)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (hY : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (Y z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (T : S → S → U) (t : U)
    (he : (∀ (z : Z) (w : S → S → ℝ), (∀ x y, |w x y| ≤ 1) →
      ((#(univ.image w):ℝ) ≤ 3*h^2*q ∨ (#(univ.image (flip w)):ℝ) ≤ 3*h^2*q) →
      |(𝔼 i, 𝔼 j, (if T (X z i) (Y z j) = t then w (X z i) (Y z j) else 0)) -
        q⁻¹ * (𝔼 i, 𝔼 j, w (X z i) (Y z j))| ≤ (q^2)⁻¹))
    (w : S → S → ℝ) (hw : ∀ x y, |w x y| ≤ 1)
    (hc : ((#(univ.image w):ℝ) ≤ 3*h^2*q ∨ (#(univ.image (flip w)):ℝ) ≤ 3*h^2*q)) :
    |(𝔼 z, 𝔼 i, 𝔼 j, (if T (X z i) (Y z j) = t then w (X z i) (Y z j) else 0)) -
      q⁻¹ * (𝔼 x, 𝔼 y, w x y)| ≤ 7*(q^2)⁻¹ := by
  have h₁ := mean_abs_bound fun z => he z w hw hc
  rw [expect_sub_distrib, ← mul_expect] at h₁
  have h₂ := panel_mix X Y hq hq2 hX hY w hw hc
  refine (abs_sub_le _ (q⁻¹ * (𝔼 z, 𝔼 i, 𝔼 j, w (X z i) (Y z j))) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < q⁻¹)]
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ q⁻¹))).trans
  apply le_of_eq; ring

omit [Nonempty S] [DecidableEq S] in
lemma restricted_range {α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset α) (f : S → α) (v : α → β) (b : β)
    (w : S → β) (hw : ∀ x, w x = if f x ∈ A then v (f x) else b) :
    (univ.image w).card ≤ A.card + 1 := by
  have sub : univ.image w ⊆ insert b (A.image v) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [hw]; split
    · next h => exact mem_insert_of_mem (mem_image_of_mem v h)
    · exact mem_insert_self _ _
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

-- Split into heavy left, heavy right with light left, and copy or failure.
omit [Fintype M] [DecidableEq M] [Nonempty U] in
lemma ideal_rows (X Y : Z → I → S) {h q : ℝ} (hq : 1 ≤ q) (hq2 : q^2 ≤ h)
    (hcard : (Fintype.card U:ℝ) = q)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (hY : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (Y z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (T : S → S → U) (t : U)
    (f g : S → S) (a : S → U) (A B : Finset S) (D : S → S → Option M)
    (hA : (#A:ℝ) ≤ h^2) (hB : (#B:ℝ) ≤ h^2)
    (he : (∀ (z : Z) (w : S → S → ℝ), (∀ x y, |w x y| ≤ 1) →
      ((#(univ.image w):ℝ) ≤ 3*h^2*q ∨ (#(univ.image (flip w)):ℝ) ≤ 3*h^2*q) →
      |(𝔼 i, 𝔼 j, (if T (X z i) (Y z j) = t then w (X z i) (Y z j) else 0)) -
        q⁻¹ * (𝔼 i, 𝔼 j, w (X z i) (Y z j))| ≤ (q^2)⁻¹))
    (m : M) (V : Option M → ℝ) (hV : ∀ o, |V o| ≤ 1) :
    let P : S → S → Option (Option M) := (fun x y =>
      if f x ∈ A ∨ g y ∈ B then some (if T (f x) (g y) = a x then D (f x) (g y) else none)
      else if f x = x ∧ g y = y ∧ a x = t then none else some none)
    let w := fun x y => V ((P x y).getD (some m))
    |(𝔼 z, 𝔼 i, 𝔼 j, (if T (X z i) (Y z j) = t then w (X z i) (Y z j) else 0)) -
      q⁻¹ * (𝔼 x, 𝔼 y, w x y)| ≤ 21*(q^2)⁻¹ := by
  intro P w
  have hh : 1 ≤ h := (one_le_pow₀ hq).trans hq2
  let dec := fun u t' v => if T u v = t' then D u v else none
  let l := fun x y => if f x ∈ A then V (dec (f x) (a x) (g y)) else 0
  let r := fun x y => if g y ∈ B then (if f x ∈ A then 0 else V (dec (f x) (a x) (g y))) else 0
  let c := fun x y => if f x ∈ A ∨ g y ∈ B then 0
      else if f x = x ∧ g y = y ∧ a x = t then V (some m) else V none
  have hleft : (#(univ.image l):ℝ) ≤ 3*h^2*q := by
    have e := restricted_range (A ×ˢ (univ : Finset U)) (fun x => (f x, a x))
      (fun p y => V (dec p.1 p.2 (g y))) (fun _ => 0) l (by intro x; funext y; by_cases hv : f x ∈ A <;> simp [l, hv])
    rw [card_product, card_univ] at e
    apply (Nat.cast_le.mpr e).trans
    push_cast
    rw [hcard]
    nlinarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ q), mul_le_mul_of_nonneg_right hq (sq_nonneg h)]
  have hright : (#(univ.image (flip r)):ℝ) ≤ 3*h^2*q := by
    have e := restricted_range B g (fun v x => if f x ∈ A then 0 else V (dec (f x) (a x) v))
      (fun _ => 0) (flip r) (by intro y; funext x; by_cases hv : g y ∈ B <;> simp [flip, r, hv])
    apply (Nat.cast_le.mpr e).trans
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg h)]
  have hcopy : (#(univ.image c):ℝ) ≤ 3*h^2*q := by
    let C := fun (b : Bool) y => if g y ∈ B then 0
      else if b = true ∧ g y = y then V (some m) else V none
    have sub : univ.image c ⊆ insert (fun _ => 0) (univ.image C) := by
      intro w hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      by_cases hx : f x ∈ A
      · apply mem_insert.mpr; left; funext y; simp [c,hx]
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨decide (f x = x ∧ a x = t),mem_univ _,?_⟩
      funext y; simp [c,C,hx, and_left_comm,and_comm]
    have hz := (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right card_image_le _))
    simp only [card_univ, Fintype.card_bool] at hz
    apply (Nat.cast_le.mpr hz).trans
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg h)]
  have test := tagged_rows X Y (by linarith : 0 < q) hq2 hX hY T t he
  have t₁ := test l (by intro x y; dsimp [l]; split <;> simp [hV]) (.inl hleft)
  have t₂ := test r (by intro x y; dsimp [r]; split_ifs <;> simp [hV]) (.inr hright)
  have t₃ := test c (by intro x y; dsimp [c]; split_ifs <;> simp [hV]) (.inl hcopy)
  have de (x y : S) : w x y = l x y + r x y + c x y := by
    by_cases hx : f x ∈ A <;> by_cases hy : g y ∈ B <;>
      simp [w, P, l, r, c, hx, hy, dec]
    split <;> rfl
  have ad (p : Prop) [Decidable p] (u v : ℝ) : (if p then u+v else 0) =
      (if p then u else 0) + (if p then v else 0) := by split <;> simp
  simp only [de, ad, expect_add_distrib, mul_add]
  rw [abs_le] at t₁ t₂ t₃ ⊢
  constructor <;> linarith

-- Pointwise disagreement requires a changed valid tag or one of the two large local fibers.
omit [Fintype M] [DecidableEq M] [Fintype S] [Fintype U] [Nonempty S] [Nonempty U] in
lemma branch_bound (T : S → S → U) (t : U)
    (f g : S → S) (a : S → U) (A B : Finset S) (D : S → S → Option M)
    (m : M) (V : Option M → ℝ) (hV : ∀ o, |V o| ≤ 1) (x y : S) (hd : D x y = some m)
    (L R : Prop) [Decidable L] [Decidable R] :
    let P : S → S → Option (Option M) := (fun x y =>
      if f x ∈ A ∨ g y ∈ B then some (if T (f x) (g y) = a x then D (f x) (g y) else none)
      else if f x = x ∧ g y = y ∧ a x = t then none else some none)
    let out := (fun x y => if T (f x) (g y) = a x then D (f x) (g y) else none)
    (if T x y = t then V (out x y) else 0) -
    (if T x y = t then V ((P x y).getD (some m)) else 0) ≤
      2 * ((if T x y = t ∧ (f x ≠ x ∨ g y ≠ y) ∧ T (f x) (g y) = a x ∧ L ∧ R then (1:ℝ) else 0) +
        (if f x ∉ A ∧ ¬ L then 1 else 0) + (if g y ∉ B ∧ ¬ R then 1 else 0)) := by
  intro P out
  have e : V (out x y) - V ((P x y).getD (some m)) ≤ 2 := by
    linarith [(abs_le.mp (hV (out x y))).2, (abs_le.mp (hV ((P x y).getD (some m)))).1]
  have ep (p : Prop) [Decidable p] : (0:ℝ) ≤ if p then 1 else 0 := by split <;> norm_num
  by_cases ht : T x y = t
  · rw [if_pos ht,if_pos ht]
    by_cases h : f x ∈ A ∨ g y ∈ B
    · simp only [P, h, if_true, Option.getD_some, out, sub_self]
      exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (ep _) (ep _)) (ep _))
    by_cases hg : f x ≠ x ∨ g y ≠ y
    · by_cases hc : T (f x) (g y) = a x
      · obtain ⟨ha,hb⟩ := not_or.mp h
        apply e.trans
        by_cases hl : L <;> by_cases hr : R <;> norm_num [ht, hg, hc, hl, hr, ha, hb]
      · have hn : ¬(f x = x ∧ g y = y ∧ a x = t) := by grind
        simp only [P, h, hn, if_false, Option.getD_some, out, hc, sub_self]
        exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (ep _) (ep _)) (ep _))
    · push Not at hg
      obtain ⟨hx,hy⟩ := hg
      have hz : out x y = (P x y).getD (some m) := by
        simp only [P, out, h, if_false]
        simp only [hx, hy, hd, ht, true_and]
        by_cases hr : a x = t
        · simp [hr]
        · simp [hr, Ne.symm hr]
      rw [hz,sub_self]
      exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (ep _) (ep _)) (ep _))
  · rw [if_neg ht,if_neg ht,sub_self]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (ep _) (ep _)) (ep _))

-- For one tag the three table tests cost 21/q² and the exceptional cases cost 20/q².
omit [Fintype M] [DecidableEq M] [Nonempty U] in
lemma one_tag (X Y : Z → I → S) {h q : ℝ} (hq : 1 ≤ q) (hq2 : q^2 ≤ h)
    (hcard : (Fintype.card U:ℝ) = q)
    (hX : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (X z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (hY : (∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
      (𝔼 z, ((𝔼 i, a (Y z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹))
    (T : S → S → U) (t : U)
    (f g : S → S) (a : S → U) (A B : Finset S) (D : S → S → Option M)
    (hA : (#A:ℝ) ≤ h^2) (hB : (#B:ℝ) ≤ h^2)
    (he : (∀ (z : Z) (w : S → S → ℝ), (∀ x y, |w x y| ≤ 1) →
      ((#(univ.image w):ℝ) ≤ 3*h^2*q ∨ (#(univ.image (flip w)):ℝ) ≤ 3*h^2*q) →
      |(𝔼 i, 𝔼 j, (if T (X z i) (Y z j) = t then w (X z i) (Y z j) else 0)) -
        q⁻¹ * (𝔼 i, 𝔼 j, w (X z i) (Y z j))| ≤ (q^2)⁻¹))
    (m : M) (V : Option M → ℝ) (hV : ∀ o, |V o| ≤ 1)
    (hd : ∀ z i j, D (X z i) (Y z j) = some m)
    (ht : (∀ z, (𝔼 i, 𝔼 j, if T (X z i) (Y z j) = t ∧
      (f (X z i) ≠ X z i ∨ g (Y z j) ≠ Y z j) ∧ T (f (X z i)) (g (Y z j)) = a (X z i) ∧
      (𝔼 j', if f (X z j') = f (X z i) then (1:ℝ) else 0) ≤ h⁻¹ ∧
      (𝔼 j', if g (Y z j') = g (Y z j) then (1:ℝ) else 0) ≤ h⁻¹ then (1:ℝ) else 0) ≤ 2*(q^2)⁻¹))
    (hu : (𝔼 z, 𝔼 i, if f (X z i) ∉ A ∧ ¬ (𝔼 j', if f (X z j') = f (X z i) then (1:ℝ) else 0) ≤ h⁻¹ then (1:ℝ) else 0) ≤ 4*(q^2)⁻¹)
    (hv : (𝔼 z, 𝔼 j, if g (Y z j) ∉ B ∧ ¬ (𝔼 j', if g (Y z j') = g (Y z j) then (1:ℝ) else 0) ≤ h⁻¹ then (1:ℝ) else 0) ≤ 4*(q^2)⁻¹) :
    let P : S → S → Option (Option M) := (fun x y =>
      if f x ∈ A ∨ g y ∈ B then some (if T (f x) (g y) = a x then D (f x) (g y) else none)
      else if f x = x ∧ g y = y ∧ a x = t then none else some none)
    let out := (fun x y => if T (f x) (g y) = a x then D (f x) (g y) else none)
    (𝔼 z, 𝔼 i, 𝔼 j, if T (X z i) (Y z j) = t then V (out (X z i) (Y z j)) else 0) -
      q⁻¹ * (𝔼 x, 𝔼 y, V ((P x y).getD (some m))) ≤ 41*(q^2)⁻¹ := by
  intro P out
  have lo := (abs_le.mp (ideal_rows X Y hq hq2 hcard hX hY T t f g a A B D hA hB he m V hV)).2
  have hi := expect_le_expect (s := univ) fun z _ =>
    expect_le_expect (s := univ) fun i _ =>
      expect_le_expect (s := univ) fun j _ =>
        branch_bound T t f g a A B D m V hV (X z i) (Y z j) (hd z i j)
          ((𝔼 j', if f (X z j') = f (X z i) then (1:ℝ) else 0) ≤ h⁻¹) ((𝔼 j', if g (Y z j') = g (Y z j) then (1:ℝ) else 0) ≤ h⁻¹)
  have hvv := expect_le univ_nonempty (fun z _ => ht z)
  dsimp only at hi lo
  simp only [expect_sub_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const] at hi
  linarith only [hi,lo,hvv,hu,hv]

lemma payoff {A B C W : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype W]
    [DecidableEq W] (r : A → B → C → W) (v : W → ℝ) :
    (∑ w, v w * (𝔼 i, 𝔼 j, 𝔼 k, if r i j k = w then (1:ℝ) else 0)) =
      𝔼 i, 𝔼 j, 𝔼 k, v (r i j k) := by
  simp_rw [mul_expect, ← expect_sum_comm, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]

lemma copy_payoff (p : Option (Option M) → ℝ) (m : M) (V : Option M → ℝ) :
    (∑ u, V u * (p (some u) + if u = some m then p none else 0)) =
      ∑ a : Option (Option M), V (a.getD (some m)) * p a := by
  rw [Fintype.sum_option (fun a : Option (Option M) => V (a.getD (some m)) * p a)]
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, Fintype.sum_ite_eq',
    Option.getD_some, Option.getD_none, add_comm]

omit [Nonempty Z] [Nonempty I] [Nonempty S] [DecidableEq S] in
lemma sum_tags (X Y : Z → I → S) (T : S → S → U) (P : U → S → S → ℝ)
    (w : U → S → S → ℝ) (q : ℝ) (hcard : (Fintype.card U:ℝ) = q)
    (h : ∀ t, (𝔼 z, 𝔼 i, 𝔼 j, if T (X z i) (Y z j) = t then w t (X z i) (Y z j) else 0) -
      q⁻¹ * (𝔼 x, 𝔼 y, P t x y) ≤ 41*(q^2)⁻¹) :
    (𝔼 z, 𝔼 i, 𝔼 j, w (T (X z i) (Y z j)) (X z i) (Y z j)) -
      (𝔼 t, 𝔼 x, 𝔼 y, P t x y) ≤ 41*q⁻¹ := by
  have hs := sum_le_sum (s:=univ) (fun t _ => h t)
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, hcard] at hs
  simp_rw [← expect_sum_comm, Fintype.sum_ite_eq] at hs
  have eq : q * (41*(q^2)⁻¹) = 41*q⁻¹ := by
    have hp : 0 < q := by rw [← hcard]; positivity
    field_simp
  rw [eq, mul_comm q⁻¹, ← div_eq_mul_inv] at hs
  rw [Fintype.expect_eq_sum_div_card (fun t => 𝔼 x, 𝔼 y, P t x y), hcard]
  simp_rw [← expect_sum_comm]
  exact hs

-- Draw independent uniform shares and a uniform tag to define the common simulator.
set_option maxHeartbeats 1600000 in
lemma finite_simulator (X Y : M → Z → I → S) {h q : ℝ}
    (hq : 1 ≤ q) (hq2 : q^2 ≤ h) (hcard : (Fintype.card U:ℝ) = q)
    (T : S → S → U) (D : S → S → Option M)
    (he : ∀ (X Y : I → S), Function.Injective X → Function.Injective Y → ∀ t : U,
    (∀ w : S → S → ℝ, (∀ x y, |w x y| ≤ 1) →
      ((#(univ.image w):ℝ) ≤ 3*h^2*q ∨ (#(univ.image (flip w)):ℝ) ≤ 3*h^2*q) →
      |(𝔼 i, 𝔼 j, if T (X i) (Y j) = t then w (X i) (Y j) else 0) -
        q⁻¹ * (𝔼 i, 𝔼 j, w (X i) (Y j))| ≤ (q^2)⁻¹) ∧
    ∀ (f g : S → S) (a : S → U),
      let thin := fun (v : I → S) i => (𝔼 j, if v j = v i then (1:ℝ) else 0) ≤ h⁻¹
      (𝔼 i, 𝔼 j, let x := X i; let y := Y j
        if T x y = t ∧ (f x ≠ x ∨ g y ≠ y) ∧ T (f x) (g y) = a x ∧
          thin (f ∘ X) i ∧ thin (g ∘ Y) j then (1:ℝ) else 0) ≤ 2*(q^2)⁻¹)
    (hd : ∀ m z i j, D (X m z i) (Y m z j) = some m)
    (hm : ∀ m, ∀ V ∈ ({X m,Y m} : Set (Z → I → S)),
      (∀ z, Function.Injective (V z)) ∧
      ∀ a : S → ℝ, (∀ x, |a x| ≤ 1) →
        (𝔼 z, ((𝔼 i, a (V z i)) - 𝔼 x, a x)^2) ≤ (𝔼 x, |a x|)*(h^6)⁻¹)
    (F : U → S → S) (a : U → S → U) (G : S → S) (obs : M → Option M → ℝ)
    (ho : ∀ m o, obs m o =
       𝔼 z, 𝔼 i, 𝔼 j,
        let x := X m z i
        let y := Y m z j
        let t := T x y
        if (if T (F t x) (G y) = a t x then D (F t x) (G y) else none) = o
          then (1:ℝ) else 0) :
    ∃ p : Option (Option M) → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      ∀ m, (∑ u, |obs m u - (p (some u) + if u = some m then p none else 0)|)/2 ≤ 41*q⁻¹ := by
  let large := fun (v : S → S) => univ.filter (fun y =>
    (h^2)⁻¹ ≤ 𝔼 x, if v x = y then (1:ℝ) else 0)
  let A := fun t => large (F t)
  let B := large G
  let P : U → S → S → Option (Option M) := (fun t x y =>
      if F t x ∈ A t ∨ G y ∈ B then some (if T (F t x) (G y) = a t x then D (F t x) (G y) else none)
      else if F t x = x ∧ G y = y ∧ a t x = t then none else some none)
  let R : U → S → S → Option M := (fun t x y => if T (F t x) (G y) = a t x then D (F t x) (G y) else none)
  let p := fun u => 𝔼 t, 𝔼 x, 𝔼 y, if P t x y = u then (1:ℝ) else 0
  refine ⟨p, fun u => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => by split <;> simp, ?_, ?_⟩
  · dsimp [p]; simp_rw [← expect_sum_comm, Fintype.sum_ite_eq, Fintype.expect_const]
  intro m
  have hX := hm m (X m) (by simp)
  have hY := hm m (Y m) (by simp)
  have hp : 0 < h := by nlinarith
  have hq0 : 0 < q := by linarith
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply simul_sign
  intro V hV
  have w := sum_tags (X m) (Y m) T (fun t x y => V ((P t x y).getD (some m)))
    (fun t x y => V (R t x y)) q hcard fun t => by
      have ht := fun z => he (X m z) (Y m z) (hX.1 z) (hY.1 z) t
      exact one_tag (X m) (Y m) hq hq2 hcard hX.2 hY.2 T t (F t) G (a t) (A t) B D
        (fiber_heavy _ hp) (fiber_heavy _ hp) (fun z => (ht z).1) m V hV (hd m)
        (fun z => (ht z).2 (F t) G (a t)) (trim_panel _ hq hq2 hX.2 _) (trim_panel _ hq hq2 hY.2 _)
  rw [copy_payoff, show (∑ u, V u * obs m u) =
      𝔼 z, 𝔼 i, 𝔼 j, V (R (T (X m z i) (Y m z j)) (X m z i) (Y m z j)) from by
        simp_rw [ho]; exact payoff (fun z i j =>
          R (T (X m z i) (Y m z j)) (X m z i) (Y m z j)) V,
    show (∑ u, V (u.getD (some m)) * p u) = _ from payoff P (fun u => V (u.getD (some m)))]
  exact w.trans (by linarith [inv_pos.mpr hq0])

-- Only finitely many lengths precede the two construction thresholds.
lemma fallback_code (e : CoinsEncoder) (d : Bits → Bits) (k n : ℕ) :
    secureAt e d k n (Fintype.card (Option (Block k))) := by
  intro f g _
  refine ⟨fun o => if o = none then 1 else 0, fun o => ?_, ?_, fun m => ?_⟩
  · dsimp only; split <;> simp
  · simp
  have rms (u : Option (Block k)) : |observed e d f g m u -
      ((if (some u : Option (Option (Block k))) = none then (1:ℝ) else 0) +
      if u = some m then (if (none : Option (Option (Block k))) = none then 1 else 0) else 0)| ≤ 1 := by
    have h : 0 ≤ observed e d f g m u := by
      unfold observed
      dsimp only
      exact div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (by positivity)
    have h' : observed e d f g m u ≤ 1 := by
      unfold observed
      dsimp only
      rw [div_le_iff₀ (by positivity),one_mul]
      apply le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => by split <;> simp)
      simp [Block]
    simp only [reduceCtorEq, if_false, if_true]
    rw [abs_le]; split <;> constructor <;> linarith
  have hw := sum_le_sum (s:=univ) (fun u _ => rms u)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_one] at hw
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact hw.trans (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Option (Block k)))])

lemma tag_error (j k : ℕ) (hk : 2^(2*j+6) ≤ k) :
    41*((2:ℝ)^((Nat.log 2 k)^2))⁻¹ ≤ 1/(k:ℝ)^j := by
  let d := Nat.log 2 k
  have hd : 2*j+6 ≤ d := Nat.le_log_of_pow_le (by norm_num) hk
  have k0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have e : 6+(d+1)*j ≤ d^2 := by
    nlinarith [Nat.mul_le_mul_right d hd]
  have hk' : k ≤ 2^(d+1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k).le
  have h : 41*k^j ≤ 2^(d^2) := calc
    _ ≤ 2^6*(2^(d+1))^j :=
      Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hk' j)
    _ = 2^(6+(d+1)*j) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) e
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

lemma panel_rate (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hd : 0 < δ)
    (hs : 3 ≤ δ * (Nat.sqrt (Nat.log 2 k) : ℝ))
    (he : ((2:ℝ)^((Nat.log 2 k)^2))^2 ≤ (2:ℝ)^(k / Nat.sqrt (Nat.log 2 k) / 8)) :
    let r := k / Nat.sqrt (Nat.log 2 k)
    let b := (Nat.log 2 k)^2
    |(k:ℝ)/(2*((k+2*r+b:ℕ):ℝ))-1/2| ≤ δ := by
  intro r b
  rw [← pow_mul] at he
  have hb : b*2 ≤ r/8 := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp he
  have hb' : (b:ℝ) ≤ r := by exact_mod_cast (show b ≤ r by omega)
  have k0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : (r:ℝ) * (Nat.sqrt (Nat.log 2 k) : ℝ) ≤ k := by
    exact_mod_cast Nat.div_mul_le_self k (Nat.sqrt (Nat.log 2 k))
  have hkr : 3*(r:ℝ) ≤ δ*k := by
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg r), mul_le_mul_of_nonneg_left hr hd.le]
  push_cast
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [mul_nonneg hd.le (Nat.cast_nonneg b),
    mul_nonneg hd.le (Nat.cast_nonneg r), mul_nonneg hd.le k0.le]

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → type_of% @OMA.S_tcs500_7454_efficient_split_state_non_malleable_code.main := by
  intro h₁ h₂
  obtain ⟨T,ht,n₁,hT⟩ := h₁
  obtain ⟨e,d,hw,he,hd,exactAll,n₂,hD⟩ := h₂ T ht
  let r := fun k => k / Nat.sqrt (Nat.log 2 k)
  let b := fun k => (Nat.log 2 k)^2
  let W := fun k => k + 2*r k + b k
  let N := max n₁ n₂
  let err := fun k => if N ≤ k then 41*((2:ℝ)^b k)⁻¹ else (Fintype.card (Option (Block k)):ℝ)
  refine ⟨W, e, d, err, hw, he, hd, ?_, ?_, ?_⟩
  · intro j _
    refine ⟨max N (2^(2*j+6)), fun k hk => ?_⟩
    dsimp only [err]
    rw [if_pos (max_le_iff.mp hk).1]
    exact tag_error j k (max_le_iff.mp hk).2
  · intro δ hδ
    obtain ⟨l,hl⟩ := exists_nat_gt (3/δ)
    refine ⟨max N (2^(l^2)), fun k hk => ?_⟩
    obtain ⟨hN,hk'⟩ := max_le_iff.mp hk
    have hs : l ≤ Nat.sqrt (Nat.log 2 k) :=
      Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by norm_num) hk')
    apply panel_rate k (le_trans (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)) hk') δ hδ _ (hT k (by unfold N at hN; omega)).1
    have l' : (l:ℝ) ≤ (Nat.sqrt (Nat.log 2 k) : ℝ) := by exact_mod_cast hs
    nlinarith [(div_lt_iff₀ hδ).mp hl, mul_le_mul_of_nonneg_left l' hδ.le]
  · intro k hk
    refine ⟨exactAll k hk, ?_⟩
    by_cases hn : N ≤ k
    · obtain ⟨hq2, different⟩ := hT k (by unfold N at hn; omega)
      obtain ⟨s,X,Y,D,hc,hm,ho⟩ := hD k (by unfold N at hn; omega)
      intro f g hfg
      obtain ⟨L,R,P,Q,hL,hR,hdc,law⟩ := ho
      let F := fun t x => (P (f (L x t))).1
      let a := fun t x => (P (f (L x t))).2
      let G := fun y => Q (g (R y))
      have obs (m : Block k) (o : Option (Block k)) : observed e d f g m o =
          𝔼 z, 𝔼 i, 𝔼 j, let x := X m z i; let y := Y m z j; let t := T k x y; if (if T k (F t x) (G y) = a t x then D (F t x) (G y) else none) = o
              then (1:ℝ) else 0 := by
        let v := fun l r => if decodeAs d (f l) (g r) o then (1:ℝ) else 0
        have hmean := law m v
        have init : observed e d f g m o =
            𝔼 c : Block (budget e (List.ofFn m).length), let u := e.encode (List.ofFn m) (List.ofFn c); v u.1 u.2 := by
          rw [Fintype.expect_eq_sum_div_card]
          simp only [observed, v, Block, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat]
        refine init.trans (hmean.trans ?_)
        refine expect_congr rfl fun z _ => expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
        dsimp only [v, F, G, a]
        rw [hdc _ _ (hfg _ (hL _ _)).1 (hfg _ (hR _)).2 o]
        split <;> simp
      have hcard : (Fintype.card (Block (b k)):ℝ) = (2:ℝ)^b k := by
        simp [Block]
      dsimp only [err]
      rw [if_pos hn]
      exact finite_simulator X Y (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hq2 hcard
        (T k) D different hc hm F a G (observed e d f g) obs
    · dsimp only [err]
      rw [if_neg hn]
      exact fallback_code e d k (W k)

end OMA.R_tcs500_7454_efficient_split_state_non_malleable_code_R1
