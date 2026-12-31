import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic

/-!
# Eleven classes for a small core, high interaction envelope

Credit: @planet-poler-egion. This proves H2 of @damred's #331196, under
@sbeurms #191470 and the prior Vega reductions. @doncan-orozco has also
reported numerical exploration of the parent on its public board.
This proof increases the low coefficient from 235 to 240 per thousand,
drops the negative correction, and covers the resulting real simplex.
The sibling H1 and the unrestricted conjecture are outside this proof.

For each of three induced matchings with an isolated core cell, either
an edge is short or greedy filling on both edges gives two new affine
inequalities. Test these alternatives in order and split the first short
case once more by a linear sign. The eight resulting trees use scaling,
single pivots and retention of an independent subset. The certificate
compares homogeneous quadratics using products of nonnegative linear
forms, squares, and a coefficient test with a proved carry bound.
No numerical search or external data is used by the proof.
-/

/-!
# Eleven-cell Vega price envelopes
Real-weight certificate arithmetic adapted from planet-poler-egion
(#388152 and #420594), DonnieFi (#261787) and its credited W22Vega13,
lefttosolve2/open-math-agents, Apache-2.0. Copyright 2026 Guillaume
Baud and the Left to Solve contributors. The number of variables is
eleven and the Sidon marks and bit packing have been changed accordingly.
-/
namespace VPrice.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
end VPrice.AffineSelectors
namespace VPrice.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
end VPrice.PackedRadix
namespace VPrice.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
end VPrice.QuadraticCertificate
namespace VPrice.AffineEnergy
open scoped BigOperators
open VPrice.QuadraticCertificate
open VPrice.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
end VPrice.AffineEnergy
namespace VPrice
def z11 (f : Fin 11 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
theorem z11_eq (f : Fin 11 → ℤ) : z11 f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, z11, ← add_assoc]
  rfl
end VPrice

namespace VPrice.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 11) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 11) : ℤ := z11 fun i => |l i|
def matNorm (A : Quadratic 11) : ℤ := z11 fun i => linNorm (A i)
theorem norm_nonneg (l : Linear 11) : 0 ≤ linNorm l := by
  rw [linNorm, z11_eq]
  exact Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 11) (i : Fin 11) : |l i| ≤ linNorm l := by
  rw [linNorm, z11_eq]
  exact Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 11) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 11} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 11} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 11} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 11) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 11 → Fin 11 → Prop) [DecidableRel R] (A : Quadratic 11) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, z11_eq, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 11) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 11) (pt : List (ProductTerm m))
    (st : List (SquareTerm 11)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 11) (pt : List (ProductTerm m))
    (st : List (SquareTerm 11)) (d : ℕ) (density : Quadratic 11) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end VPrice.AffineCoeffBound

namespace VPrice.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 11
abbrev L := QuadraticCertificate.Linear 11
def mark : Fin 11 → ℕ := ![0,1,4,13,28,33,47,54,64,70,72]
theorem mark_le (i : Fin 11) : mark i ≤ 72 := by revert i; decide
def slot (i j : Fin 11) : Fin 145 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem marks_sidon : ∀ i j a b : Fin 11,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 11) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 145) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := z11 fun i => l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  simp only [z11_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 11) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 11) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 11) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end VPrice.SidonPacking

namespace VPrice.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 11 → Fin 11 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  z11 fun i => z11 fun j => if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 11 → Fin 11 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  simp only [z11_eq]
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 11)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 11)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end VPrice.AffinePackedValue

namespace VPrice.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end VPrice.PackedGuardMask

namespace VPrice.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
end VPrice.FastPacked
namespace VPrice.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 145) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 11), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 11) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 145 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 145 (maskedValue bits q) = true)
    (x : Fin 11 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 145 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 145 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end VPrice.SidonResidual

/-! A two-edge selection with one isolated class. All costs in this module count
each undirected edge once. The prices of the other edges are immaterial. -/
namespace VPrice.Block
noncomputable section

theorem edge (x y r : ℝ) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (nr : 0 ≤ r) (enough : r ≤ 2*(x+y)) :
    ∃ a b : ℝ, (0 ≤ a ∧ a ≤ x) ∧ (0 ≤ b ∧ b ≤ y) ∧ a+b=r/2 ∧
      4*a*b ≤ max ((x+y)*(r-(x+y))) 0 := by
  have zz := le_max_right ((x+y)*(r-(x+y))) 0
  have bb := le_max_left ((x+y)*(r-(x+y))) 0
  rcases le_total x y with h|h
  · by_cases k : r/2 ≤ y
    · exact ⟨0,r/2,⟨le_rfl,nx⟩,⟨by linarith only [nr],k⟩,zero_add _,
        by simpa only [mul_zero,zero_mul] using zz⟩
    refine ⟨r/2-y,y,⟨by linarith only [k],by linarith only [enough]⟩,⟨ny,le_rfl⟩,
      sub_add_cancel _ _,?_⟩
    have z := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+3*y-r by linarith only [h,enough])
    nlinarith only [z,bb]
  · by_cases k : r/2 ≤ x
    · exact ⟨r/2,0,⟨by linarith only [nr],k⟩,⟨le_rfl,ny⟩,add_zero _,
        by simpa only [mul_zero] using zz⟩
    refine ⟨x,r/2-x,⟨nx,le_rfl⟩,⟨by linarith only [k],by linarith only [enough]⟩,
      add_sub_cancel _ _,?_⟩
    have z := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*x+y-r by linarith only [h,enough])
    nlinarith only [z,bb]

lemma one_price {r : ℝ} (nr : 0 ≤ r) (ur : r ≤ 1/2) (p : ℝ) :
    max (p*(r-p)) 0 ≤ 1/16 := by
  apply max_le
  · nlinarith only [sq_nonneg (r-2*p),
      mul_nonneg (sub_nonneg.mpr ur) (show 0 ≤ 1/2+r by linarith only [nr])]
  · norm_num

lemma equation {p q r : ℝ} (nr : 0 ≤ r) (ur : r ≤ 1/2)
    (price : 2/25 < max (p*(r-p)) 0 + max (q*(r-q)) 0) :
    2/25 < r*(p+q)-(p+q)^2/2 := by
  have a : 0 ≤ p*(r-p) := by
    by_contra! k
    rw [max_eq_right k.le] at price
    linarith only [price,one_price nr ur q]
  have b : 0 ≤ q*(r-q) := by
    by_contra! k
    rw [max_eq_right k.le] at price
    linarith only [price,one_price nr ur p]
  rw [max_eq_left a,max_eq_left b] at price
  nlinarith only [price,sq_nonneg (p-q)]

theorem skew (x y z u c : ℝ) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (nz : 0 ≤ z) (nu : 0 ≤ u) (nc : 0 ≤ c) (uc : c ≤ 1/2)
    (a : 1/2-c ≤ 2*(x+y)) (b : 1/2-c ≤ 2*(z+u))
    (none : ∀ i j k l : ℝ, (0 ≤ i ∧ i ≤ x) → (0 ≤ j ∧ j ≤ y) →
      (0 ≤ k ∧ k ≤ z) → (0 ≤ l ∧ l ≤ u) → c+i+j+k+l=1/2 → 1/50 < i*j+k*l)
    (t : ℝ) :
    c + (1/2-2*t^2/25)*(x+y+(z+u)) < 1/2-4*t/25 := by
  let r := 1/2-c
  have nr : 0 ≤ r := sub_nonneg.mpr uc
  have ur : r ≤ 1/2 := sub_le_self _ nc
  obtain ⟨i,j,ix,jy,s1,v1⟩ := edge x y r nx ny nr a
  obtain ⟨k,l,kz,lu,s2,v2⟩ := edge z u r nz nu nr b
  have high := none i j k l ix jy kz lu (by unfold r at s1 s2; linarith only [s1,s2])
  have q : 2/25 < max ((x+y)*(r-(x+y))) 0 + max ((z+u)*(r-(z+u))) 0 := by
    linarith only [v1,v2,high]
  have e := equation nr ur q
  have pos : 0 < x+y+(z+u) := by
    by_contra! h
    nlinarith only [e,sq_nonneg (x+y+(z+u)),mul_nonpos_of_nonneg_of_nonpos nr h]
  apply lt_of_mul_lt_mul_right _ pos.le
  unfold r at e
  nlinarith only [e,sq_nonneg (1-t*(x+y+(z+u)))]

end
end VPrice.Block

/-! The three core coordinates and four vertices on each external shore.
A unit of price is 1/50 of the unscaled pair coefficient. -/
namespace VPrice
open Finset
abbrev V := Fin 11
abbrev Load := V → ℝ
structure Rate where
  a : ℕ
  b : ℕ
  c : ℕ

noncomputable section

def cost (d : Rate) (w : Load) : ℝ :=
  d.a*w 0*w 1 + d.b*w 1*w 2 + d.c*w 2*w 0 +
    50*(w 0*(w 3+w 7)+w 1*(w 4+w 8)+w 2*(w 5+w 9)+
      (w 3+w 4+w 5+w 6)*(w 7+w 8+w 9+w 10) -
      (w 3*w 7+w 4*w 8+w 5*w 9))

def Good (d : Rate) (w : Load) : Prop :=
  ∃ s : Load, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i)=1/2 ∧ cost d s ≤ 1

structure Bounds (w : Load) : Prop where
  nn : ∀ i, 0 ≤ w i
  mass : (∑ i, w i) = 1
  core : w 0+w 1+w 2 ≤ 1/3
  lean : w 7+w 8+w 9+w 10 ≤ w 3+w 4+w 5+w 6
  left : w 3+w 4+w 5+w 6 < 2/5
  right : w 7+w 8+w 9+w 10 < 2/5
  x0 : w 0+w 4+w 5+w 6 < 2/5
  x1 : w 1+w 3+w 5+w 6 < 2/5
  x2 : w 2+w 3+w 4+w 6 < 2/5
  y0 : w 0+w 8+w 9+w 10 < 2/5
  y1 : w 1+w 7+w 9+w 10 < 2/5
  y2 : w 2+w 7+w 8+w 10 < 2/5
  z0 : w 1+w 3+w 7 < 2/5
  z1 : w 2+w 3+w 7 < 2/5
  z2 : w 0+w 4+w 8 < 2/5
  z3 : w 2+w 4+w 8 < 2/5
  z4 : w 0+w 5+w 9 < 2/5
  z5 : w 1+w 5+w 9 < 2/5
  p : 1/52 ≤ w 0+w 1
  q : 1/52 ≤ w 1+w 2
  r : 1/52 ≤ w 2+w 0

theorem half {w : Load} {d : Rate} (bad : ¬Good d w)
    {s : Load} (fit : ∀ i, 0 ≤ s i ∧ s i ≤ w i) (m : (∑ i, s i)=1/2) :
    1 < cost d s := lt_of_not_ge fun e => bad ⟨s,fit,m,e⟩

theorem cost_scale (d : Rate) (w : Load) (r : ℝ) :
    cost d (fun i => r*w i)=r^2 * cost d w := by
  unfold cost
  ring

theorem line_cost (d : Rate) (v u : Load) (t : ℝ) :
    cost d (fun i => t*v i+(1-t)*u i) =
      t*cost d v+(1-t)*cost d u-t*(1-t)*cost d (fun i => v i-u i) := by
  unfold cost
  ring

theorem split_cost (d : Rate) (w : Load) :
    cost d w =
      d.a*w 0*w 1+d.b*w 1*w 2+d.c*w 2*w 0+
      50*(w 0*(w 3+w 7)+w 1*(w 4+w 8)+w 2*(w 5+w 9)+
        w 3*(w 8+w 9+w 10)+w 4*(w 7+w 9+w 10)+
        w 5*(w 7+w 8+w 10)+w 6*(w 7+w 8+w 9+w 10)) := by
  unfold cost
  ring

theorem cost_nn (d : Rate) (w : Load) (h : ∀ i, 0 ≤ w i) : 0 ≤ cost d w := by
  rw [split_cost]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  positivity

end
end VPrice

namespace VPrice
open Finset
noncomputable section
variable {w : Load} {d : Rate}

theorem normalize (bad : ¬Good d w) {v : Load}
    (fit : ∀ i, 0 ≤ v i ∧ v i ≤ w i) (large : 1/2 ≤ ∑ i, v i) :
    4*(∑ i, v i)^2 < cost d v := by
  let a := ∑ i, v i
  have pos : 0 < 2*a := by unfold a; linarith only [large]
  let t : ℝ := 1/(2*a)
  have ut : t ≤ 1 := (div_le_iff₀ pos).mpr (by unfold a; linarith only [large])
  have nt : 0 ≤ t := by unfold t; positivity
  have p : 1 < cost d (fun i => t*v i) := by
    apply half bad
    · exact fun i => ⟨mul_nonneg nt (fit i).1,
        (mul_le_of_le_one_left (fit i).1 ut).trans (fit i).2⟩
    rw [← Finset.mul_sum]
    change 1/(2*a)*a=1/2
    have ha : 0 < a := by linarith only [pos]
    field_simp
  rw [cost_scale] at p
  unfold t at p
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul] at p
  have h := (lt_div_iff₀ (pow_pos pos 2)).mp p
  change 4*a^2 < _
  linarith only [h]

theorem tangent (bad : ¬Good d w) {v u : Load}
    (nu : ∀ i, 0 ≤ u i) (uv : ∀ i, u i ≤ v i) (vw : ∀ i, v i ≤ w i)
    (free : cost d u=0) (large : 1/2 ≤ ∑ i, v i) (t : ℝ) :
    4-4*cost d v+(2*(∑ i, v i)-1)*(4*t+t^2*(2*(∑ i, u i)-1)) < 0 := by
  let h := ∑ i, v i
  let a := ∑ i, u i
  change 1/2 ≤ h at large
  have small : a < 1/2 := by
    by_contra! hn
    have c := normalize bad (v:=u) (fun i => ⟨nu i,(uv i).trans (vw i)⟩) hn
    rw [free] at c
    nlinarith only [c,sq_nonneg a]
  let s := (1/2-a)/(h-a)
  have hd : 0 < h-a := by linarith only [small,large]
  have ns : 0 ≤ s := div_nonneg (sub_nonneg.mpr small.le) hd.le
  have us : s ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [large])
  have ms : s*(h-a)=1/2-a := div_mul_cancel₀ _ hd.ne'
  have nu' := sub_nonneg.mpr us
  have z : 1 < cost d (fun i => s*v i+(1-s)*u i) := by
    apply half bad
    · intro i
      refine ⟨add_nonneg (mul_nonneg ns ((nu i).trans (uv i))) (mul_nonneg nu' (nu i)),?_⟩
      linarith only [mul_le_mul_of_nonneg_left (uv i) nu',vw i]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    change s*h+(1-s)*a=1/2
    linarith only [ms]
  rw [line_cost,free] at z
  have zz : 1 < s*cost d v := by
    have rem := cost_nn d (fun i => v i-u i) (fun i => sub_nonneg.mpr (uv i))
    linarith only [z,mul_nonneg (mul_nonneg ns nu') rem]
  have bill : h-a < (1/2-a)*cost d v := by
    rw [← ms,mul_right_comm]
    simpa only [one_mul] using mul_lt_mul_of_pos_right zz hd
  have sq := mul_nonneg (show 0 ≤ 2*h-1 by linarith only [large])
    (sq_nonneg (2-t*(1-2*a)))
  change 4-4*cost d v+(2*h-1)*(4*t+t^2*(2*a-1)) < 0
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-2*a by linarith only [small])
  nlinarith only [sq,bill]

end
end VPrice

/-! Bounded quadratic forms and their one-point Sidon encodings. -/
namespace VPrice
open Finset QuadraticCertificate AffinePackedValue AffineCoeffBound SidonPacking
noncomputable section

structure Poly where
  raw : Q
  bound : ℤ
  fast : ℤ → ℤ
  cap : Cap raw bound
  fast_ok : ∀ k : ℤ, matrixValue k raw = fast k

namespace Poly

def ev (p : Poly) (w : Load) := eval p.raw w

def duo (a b : L) : Poly :=
  ⟨outer a b,linNorm a*linNorm b,fun k => linearValue k a*linearValue k b,
   cap_outer a b,fun k => matrixValue_outer k _ _⟩

def plus (p q : Poly) : Poly :=
  ⟨add p.raw q.raw,p.bound+q.bound,fun k => p.fast k+q.fast k,
   cap_add p.cap q.cap,by intro k; rw [mv_add,p.fast_ok,q.fast_ok]⟩

def less (p q : Poly) : Poly :=
  ⟨QuadraticCertificate.sub p.raw q.raw,p.bound+q.bound,fun k => p.fast k-q.fast k,
   cap_sub p.cap q.cap,by intro k; rw [mv_sub,p.fast_ok,q.fast_ok]⟩

def mulN (n : ℕ) (p : Poly) : Poly :=
  ⟨scale n p.raw,(n:ℤ)*p.bound,fun k => n*p.fast k,
   cap_scale _ p.cap,by intro k; rw [mv_scale,p.fast_ok]⟩

variable (w : Load) (p q : Poly) (x y : L)
@[simp] theorem ev_duo : ev (duo x y) w = evalLinear x w * evalLinear y w :=
  eval_outer x y w
@[simp] theorem ev_plus : ev (plus p q) w = ev p w + ev q w := eval_add _ _ _
@[simp] theorem ev_less : ev (less p q) w = ev p w - ev q w := eval_sub _ _ _
@[simp] theorem ev_mulN (n : ℕ) : ev (mulN n p) w = n * ev p w := eval_scale _ _ _

def krow (k : ℤ) : L := fun _ => k
def site (i : V) : L := fun j => if i=j then 1 else 0
def times (k : ℤ) (x : L) : L := fun i => k*x i

@[simp] lemma site_ev (i : V) : evalLinear (site i) w=w i := by
  simp [evalLinear,site,ite_mul]

lemma krow_ev (mw : ∑ i,w i=1) (k : ℤ) : evalLinear (krow k) w=k := by
  simp only [evalLinear,krow,← mul_sum,mw,mul_one]

@[simp] lemma times_ev (k : ℤ) : evalLinear (times k x) w=k*evalLinear x w := by
  simp only [evalLinear,times,Int.cast_mul,mul_assoc,mul_sum]

@[simp] lemma plus_ev : evalLinear (x+y) w=evalLinear x w+evalLinear y w := by
  simp [evalLinear,add_mul,sum_add_distrib]

@[simp] lemma less_ev : evalLinear (x-y) w=evalLinear x w-evalLinear y w := by
  simp [evalLinear,sub_mul,sum_sub_distrib]

def price (d : Rate) (a : V → L) : Poly :=
  plus (plus (plus (mulN d.a (duo (a 0) (a 1))) (mulN d.b (duo (a 1) (a 2))))
    (mulN d.c (duo (a 2) (a 0))))
    (mulN 50 (plus (plus (plus (duo (a 0) (a 3+a 7)) (duo (a 1) (a 4+a 8)))
       (duo (a 2) (a 5+a 9))) (plus (plus (plus (duo (a 3) (a 8+a 9+a 10))
       (duo (a 4) (a 7+a 9+a 10))) (duo (a 5) (a 7+a 8+a 10)))
       (duo (a 6) (a 7+a 8+a 9+a 10)))))

theorem price_ev (d : Rate) (a : V → L) :
    (price d a).ev w = cost d (fun i => evalLinear (a i) w) := by
  rw [split_cost]
  simp only [price,ev_plus,ev_duo,ev_mulN,plus_ev]
  push_cast
  ring

end Poly
end
end VPrice

namespace VPrice
open Finset SidonPacking QuadraticCertificate Poly
abbrev Bits := V → Bool
def keys (m : ℕ) : Bits := fun i => m.testBit i.val
def onSet (m : Bits) : L := fun i => if m i then 1 else 0
def diff (m : Bits) : L := fun i => if m i then 1 else -1
def cut (m : Bits) : V → L := fun i => if m i then site i else 0
def flip (m : Bits) : Bits := fun i => !(m i)
def grow (m : Bits) (j : V) : Bits := fun i => m i || decide (i=j)

noncomputable section
def keep (m : Bits) (w : Load) : Load := fun i => if m i then w i else 0
def mass (m : Bits) (w : Load) := ∑ i, keep m w i
def Heavy (m : Bits) (w : Load) : Prop := 1/2 ≤ mass m w

variable (m : Bits) (w : Load)
theorem mass_ev : evalLinear (onSet m) w=mass m w := by
  simp [evalLinear,onSet,mass,keep,ite_mul]

theorem diff_ev (h : ∑ i,w i=1) : evalLinear (diff m) w=2*mass m w-1 := by
  have r : diff m = times 2 (onSet m)-krow 1 := by
    funext i
    cases e : m i <;> simp [diff,onSet,times,krow,e]
  rw [r,less_ev,times_ev,mass_ev,krow_ev w h]
  norm_num

theorem cut_ev : (fun i => evalLinear (cut m i) w)=keep m w := by
  funext i
  by_cases e : m i
  · simp [cut,keep,e]
  · simp [cut,keep,e,evalLinear]

lemma keep_fit (h : ∀ i,0 ≤ w i) (i : V) : 0 ≤ keep m w i ∧ keep m w i ≤ w i := by
  unfold keep
  split <;> simp [h i]

lemma cmp_mass (h : ∑ i,w i=1) :
    mass (flip m) w=1-mass m w := by
  apply eq_sub_of_add_eq
  rw [mass,mass,← sum_add_distrib,← h]
  apply sum_congr rfl
  intro i _
  cases e : m i <;> simp [keep,flip,e]

lemma grow_mass (j : V) (hj : m j=false) :
    mass (grow m j) w=mass m w+w j := by
  have e : keep (grow m j) w = fun i => keep m w i+(if j=i then w j else 0) := by
    funext i
    by_cases eq : j=i
    · subst i; simp [grow,keep,hj]
    · simp [grow,keep,eq,Ne.symm eq]
  rw [mass,e,sum_add_distrib]
  simp [mass]

def Clear : Prop :=
  ¬(m 0=true ∧ m 1=true) ∧
  ¬(m 1=true ∧ m 2=true) ∧
  ¬(m 2=true ∧ m 0=true) ∧
  ¬(m 0=true ∧ m 3=true) ∧
  ¬(m 0=true ∧ m 7=true) ∧
  ¬(m 1=true ∧ m 4=true) ∧
  ¬(m 1=true ∧ m 8=true) ∧
  ¬(m 2=true ∧ m 5=true) ∧
  ¬(m 2=true ∧ m 9=true) ∧
  ¬(m 3=true ∧ m 8=true) ∧
  ¬(m 3=true ∧ m 9=true) ∧
  ¬(m 3=true ∧ m 10=true) ∧
  ¬(m 4=true ∧ m 7=true) ∧
  ¬(m 4=true ∧ m 9=true) ∧
  ¬(m 4=true ∧ m 10=true) ∧
  ¬(m 5=true ∧ m 7=true) ∧
  ¬(m 5=true ∧ m 8=true) ∧
  ¬(m 5=true ∧ m 10=true) ∧
  ¬(m 6=true ∧ m 7=true) ∧
  ¬(m 6=true ∧ m 8=true) ∧
  ¬(m 6=true ∧ m 9=true) ∧
  ¬(m 6=true ∧ m 10=true)

instance : Decidable (Clear m) := by unfold Clear; infer_instance

lemma zero_term (i j : V) (h : ¬(m i=true ∧ m j=true)) :
    keep m w i*keep m w j=0 := by
  by_cases a : m i
  · have b : ¬ m j=true := fun k => h ⟨a,k⟩
    simp [keep,b]
  · simp [keep,a]

theorem cost_clear (d : Rate) (h : Clear m) : cost d (keep m w)=0 := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21⟩ := h
  have p0 := zero_term m w 0 1 e0
  have p1 := zero_term m w 1 2 e1
  have p2 := zero_term m w 2 0 e2
  have p3 := zero_term m w 0 3 e3
  have p4 := zero_term m w 0 7 e4
  have p5 := zero_term m w 1 4 e5
  have p6 := zero_term m w 1 8 e6
  have p7 := zero_term m w 2 5 e7
  have p8 := zero_term m w 2 9 e8
  have p9 := zero_term m w 3 8 e9
  have p10 := zero_term m w 3 9 e10
  have p11 := zero_term m w 3 10 e11
  have p12 := zero_term m w 4 7 e12
  have p13 := zero_term m w 4 9 e13
  have p14 := zero_term m w 4 10 e14
  have p15 := zero_term m w 5 7 e15
  have p16 := zero_term m w 5 8 e16
  have p17 := zero_term m w 5 10 e17
  have p18 := zero_term m w 6 7 e18
  have p19 := zero_term m w 6 8 e19
  have p20 := zero_term m w 6 9 e20
  have p21 := zero_term m w 6 10 e21
  rw [split_cost]
  simp only [mul_add,mul_assoc,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,mul_zero,add_zero]

end
end VPrice

namespace VPrice
open Finset SidonPacking QuadraticCertificate Poly
noncomputable section

def portion (m : Bits) (j : V) : V → L :=
  fun i => times 2 (cut m i) + if j=i then (krow 1-times 2 (onSet m)) else 0

def normMargin (d : Rate) (m : Bits) : Poly :=
  less (mulN 4 (duo (onSet m) (onSet m))) (price d (cut m))

def pivotMargin (d : Rate) (m : Bits) (j : V) : Poly :=
  less (mulN 4 (duo (krow 1) (krow 1))) (price d (portion m j))

def trimMargin (d : Rate) (m i : Bits) (k : ℕ) : Poly :=
  plus (less (mulN 4 (duo (krow 1) (krow 1))) (mulN 4 (price d (cut m))))
    (duo (diff m) (krow (4*k)+times ((k:ℤ)^2) (diff i)))

variable {w : Load} {d : Rate}

theorem norm_neg (bad : ¬Good d w) (nw : ∀ i, 0 ≤ w i)
    (m : Bits) (h : Heavy m w) : (normMargin d m).ev w < 0 := by
  have e := normalize bad (keep_fit m w nw) h
  rw [normMargin,ev_less,ev_mulN,ev_duo,mass_ev,price_ev,cut_ev]
  unfold mass
  norm_num
  linarith only [e]

theorem trim_neg (bad : ¬Good d w) (nw : ∀ i,0 ≤ w i) (mw : ∑ i,w i=1)
    (m i : Bits) (h : Heavy m w) (incl : ∀ j, i j=true → m j=true)
    (safe : Clear i) (k : ℕ) : (trimMargin d m i k).ev w < 0 := by
  have u : ∀ j,keep i w j ≤ keep m w j := by
    intro j
    by_cases e : i j
    · simp [keep,e,incl j e]
    · simpa [keep,e] using (keep_fit m w nw j).1
  have e := tangent bad (fun j => (keep_fit i w nw j).1) u
    (fun j => (keep_fit m w nw j).2) (cost_clear i w d safe) h (k:ℝ)
  simp only [trimMargin,ev_plus,ev_less,ev_mulN,ev_duo,price_ev,cut_ev,plus_ev,
    times_ev,krow_ev w mw,diff_ev m w mw,diff_ev i w mw,mass]
  push_cast
  linarith only [e]

theorem pivot_neg (bad : ¬Good d w) (nw : ∀ i,0 ≤ w i) (mw : ∑ i,w i=1)
    (m : Bits) (j : V) (out : m j=false) (a : Heavy (flip m) w)
    (b : Heavy (grow m j) w) : (pivotMargin d m j).ev w < 0 := by
  unfold Heavy at a b
  rw [cmp_mass m w mw] at a
  rw [grow_mass m w j out] at b
  let s : Load := fun i => keep m w i + if j=i then 1/2-mass m w else 0
  have need : 1 < cost d s := by
    apply half bad
    · intro i
      by_cases eq : j=i
      · subst i
        simp only [s,keep,out,Bool.false_eq_true,↓reduceIte,zero_add]
        constructor <;> linarith only [a,b]
      · simpa only [s,if_neg eq,add_zero] using keep_fit m w nw i
    · simp only [s,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,mass]
      ring
  have eq : (fun i => evalLinear (portion m j i) w) = fun i => 2*s i := by
    funext i
    have k := congrFun (cut_ev m w) i
    by_cases ji : j=i
    · simp only [portion,if_pos ji,plus_ev,less_ev,krow_ev w mw,times_ev,mass_ev,s,k]
      push_cast
      ring
    · simp only [portion,if_neg ji,add_zero,times_ev,k,s]
      norm_num
  unfold pivotMargin
  rw [ev_less,ev_mulN,ev_duo,krow_ev w mw,price_ev,eq,cost_scale]
  norm_num
  linarith only [need]

end
end VPrice

/-! Linear implications and selector checks. The weighted objectives are
independent of the sector and of the encoding of a certificate. -/
namespace VPrice
open QuadraticCertificate AffinePackedValue AffineCoeffBound SidonPacking
noncomputable section
variable {m : ℕ}
structure Imp (m : ℕ) where
  den : ℕ := 1
  terms : List (ℕ × Fin m) := []
def lin (f : Fin m → L) (ts : List (ℕ × Fin m)) : L :=
  fun i => (ts.map fun t => (t.1 : ℤ) * f t.2 i).sum
def Imp.check (c : Imp m) (f : Fin m → L) (goal : L) : Bool :=
  decide (0 < c.den ∧ ∀ i, lin f c.terms i ≤ (c.den : ℤ) * goal i)
theorem lin_pos (f : Fin m → L) (ts : List (ℕ × Fin m)) (x : V → ℝ)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : 0 ≤ evalLinear (lin f ts) x := by
  induction ts with
  | nil => simp [lin, evalLinear]
  | cons t ts ih =>
    have e : evalLinear (lin f (t::ts)) x =
        (t.1 : ℝ) * evalLinear (f t.2) x + evalLinear (lin f ts) x := by
      simp only [lin, evalLinear, List.map_cons, List.sum_cons, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf _)) ih
theorem Imp.sound {c : Imp m} {f : Fin m → L} {goal : L} {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : c.check f goal = true) : 0 ≤ evalLinear goal x := by
  obtain ⟨hd, h⟩ := of_decide_eq_true hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < (c.den : ℝ) from Nat.cast_pos.mpr hd)
  apply (lin_pos f c.terms x hf).trans
  simp only [evalLinear, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (hx i)

theorem Imp.heavy {c : Imp m} {f : Fin m → L} {t : Bits} {w : Load}
    (x : ∀ i, 0 ≤ w i) (z : ∑ i,w i=1) (hf : ∀ j, 0 ≤ evalLinear (f j) w)
    (hc : c.check f (diff t) = true) : Heavy t w := by
  have h := Imp.sound x hf hc
  rw [diff_ev t w z] at h
  unfold Heavy
  linarith only [h]

inductive Pick (m : ℕ)
  | norm (w : ℕ) (a : Bits) (h : Imp m)
  | pivot (w : ℕ) (a : Bits) (j : V) (l h : Imp m)
  | trim (w : ℕ) (a b : Bits) (t : ℕ) (h : Imp m)

def Pick.weight : Pick m → ℕ
  | .norm w _ _ | .pivot w _ _ _ _ | .trim w _ _ _ _ => w

def Pick.gap (d : Rate) : Pick m → Poly
  | .norm _ a _ => normMargin d a
  | .pivot _ a j _ _ => pivotMargin d a j
  | .trim _ a b t _ => trimMargin d a b t

def Pick.check (p : Pick m) (f : Fin m → L) : Bool :=
  match p with
  | .norm w a h => decide (0 < w ∧ h.check f (diff a)=true)
  | .pivot w a j l h => decide (0 < w ∧ a j=false ∧ l.check f (diff (flip a))=true ∧
      h.check f (diff (grow a j))=true)
  | .trim w a b _ h => decide (0 < w ∧ h.check f (diff a)=true ∧
      (∀ j, b j=true → a j=true) ∧ Clear b)

theorem Pick.neg {p : Pick m} {f : Fin m → L} {d : Rate} {x : Load}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i,x i=1) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : p.check f=true) (bad : ¬Good d x) :
    (p.weight:ℝ)*eval (p.gap d).raw x < 0 := by
  cases p with
  | norm w a h =>
    rw [check] at hc
    obtain ⟨pw,z⟩ := of_decide_eq_true hc
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr pw)
      (norm_neg bad hx a (Imp.heavy hx hs hf z))
  | pivot w a j l h =>
    rw [check] at hc
    obtain ⟨pw,out,lo,hi⟩ := of_decide_eq_true hc
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr pw) (pivot_neg bad hx hs a j out
      (Imp.heavy hx hs hf lo) (Imp.heavy hx hs hf hi))
  | trim w a b t h =>
    rw [check] at hc
    obtain ⟨pw,hi,inc,clr⟩ := of_decide_eq_true hc
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr pw)
      (trim_neg bad hx hs a b (Imp.heavy hx hs hf hi) inc clr t)
end
end VPrice

namespace VPrice
open QuadraticCertificate AffinePackedValue AffineCoeffBound SidonPacking
noncomputable section
variable {m : ℕ}
def left (d : Rate) (ps : List (Pick m)) : Q :=
  combination (ps.map fun p => (p.weight,(p.gap d).raw))

lemma negative_sum (s : List ℝ) (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.sum_cons]
    exact add_nonpos (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem mixture (d : Rate) (ps : List (Pick m)) (f : Fin m → L) (x : Load)
    (hs : ∑ i,x i=1) (hx : ∀ i,0 ≤ x i) (hf : ∀ j,0 ≤ evalLinear (f j) x)
    (hn : ps ≠ []) (hc : ∀ p ∈ ps,p.check f=true) (hg : 0 ≤ eval (left d ps) x) : Good d x := by
  by_contra h
  have bad (p : Pick m) (hp : p ∈ ps) :
      (p.weight:ℝ)*eval (p.gap d).raw x < 0 := Pick.neg hx hs hf (hc p hp) h
  have neg : eval (left d ps) x < 0 := by
    simp only [left,eval_combination,List.map_map,Function.comp_def]
    cases ps with
    | nil => exact (hn rfl).elim
    | cons t ts =>
      rw [List.map_cons,List.sum_cons]
      apply add_neg_of_neg_of_nonpos (bad t List.mem_cons_self)
      apply negative_sum
      intro u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact (bad p (List.mem_cons_of_mem _ hp)).le
  exact (not_lt_of_ge hg) neg

structure Packet (m : ℕ) where
  bits : ℕ
  ps : List (Pick m)
  pt : List (ProductTerm m)
  st : List (SquareTerm 11)
def Packet.bound (d : Rate) (c : Packet m) (f : Fin m → L) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * (p.gap d).bound).sum + genBound f c.pt c.st 0 0
def Packet.masked (d : Rate) (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 145 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * (p.gap d).fast (FastPacked.base c.bits)).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)
def Packet.check (d : Rate) (c : Packet m) (f : Fin m → L) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check f) &&
    decide (2 * c.bound d f < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 145 (c.masked d f)
theorem Packet.sound (d : Rate) (c : Packet m) (f : Fin m → L) (hc : c.check d f = true)
    (x : Load) (hs : ∑ i,x i=1) (hx : ∀ i,0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : Good d x := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true,
    decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hn,hp⟩,hguard⟩,hmask⟩
  apply mixture d c.ps f x hs hx hf hn hp
  let den : Q := fun _ _ => 0
  let q := sub (left d c.ps) (generators f c.pt c.st 0 den)
  have hcap : Cap q (c.bound d f) := by
    apply cap_sub _ (cap_generators f c.pt c.st 0 den 0 (fun _ _ => le_of_eq abs_zero))
    exact cap_combination c.ps Pick.weight (fun p => (p.gap d).raw) (fun p => (p.gap d).bound)
      fun p _ => (p.gap d).cap
  have hm : PackedGuardMask.check c.bits 145 (SidonResidual.maskedValue c.bits q) = true := by
    have hZ : matrixValue (FastPacked.base c.bits) den = 0 := by simp [matrixValue,den]
    simpa only [q,left,SidonResidual.maskedValue,mv_sub,mv_combination,Poly.fast_ok,List.map_map,
      Function.comp_def,mv_generators,hZ,masked] using hmask
  have hM0 : 0 ≤ c.bound d f := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask c.bits (c.bound d f) q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hm x hx
  unfold q at hpos
  rw [eval_sub] at hpos
  exact (eval_generators_nonneg f c.pt c.st 0 den x hf (by simp [den,eval])).trans (sub_nonneg.mp hpos)

end
end VPrice

/-! Packed binary branching trees. The only accepted leaves invoke Packet.sound. -/
namespace VPrice
open QuadraticCertificate SidonPacking
noncomputable section
def unpack (stride data : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => data % stride :: unpack stride (data/stride) n

def deltas (n small wide skip : ℕ) (data index : ℕ) : ℕ → List (ProductTerm (n+1))
  | 0 => []
  | k+1 =>
    let a := if data%2=0 then 2^skip else (n+1)*(n+1)
    let b := if data/2%2=0 then 2^small else 2^wide
    let idx := index+data/4%a
    let weight := data/(4*a)%b+1
    (weight,Fin.ofNat (n+1) (idx/(n+1)),Fin.ofNat (n+1) idx) ::
      deltas n small wide skip (data/(4*a*b)) (idx+1) k

def products (n data : ℕ) : List (ProductTerm (n+1)) :=
  deltas n (data/256%512) (data/131072%512) (data/67108864%16)
    (data/1073741824) 0 (data%256)

def signed (b d : ℕ) : ℤ := ((d % (2^(b+1)) : ℕ) : ℤ) - (2^b : ℕ)
def table (n b t : ℕ) (i : Fin n) (j : V) : ℤ :=
  signed b (t / 2^((11*i.val+j.val)*(b+1)))
def unpackL (b t : ℕ) : L := fun j => signed b (t / 2^(j.val*(b+1)))
def insert (b p t : ℕ) : ℕ := p%2^(11*(b+1)) + 2^(11*(b+1))*t
theorem lowDigit (b p t j : ℕ) (hj : j < 11) :
    signed b (insert b p t / 2^(j*(b+1))) = signed b (p / 2^(j*(b+1))) := by
  have h : j*(b+1) + (b+1) + ((10-j)*(b+1)) = 11*(b+1) := by
    have e : j + 1 + (10-j) = 11 := by omega
    simpa only [add_mul, one_mul] using congrArg (fun a => a * (b+1)) e
  have hmod (z : ℕ) :
      (z%2^(11*(b+1))) / 2^(j*(b+1)) % 2^(b+1) = z / 2^(j*(b+1)) % 2^(b+1) := by
    rw [← h,pow_add 2 (j*(b+1)+(b+1)),pow_add 2 (j*(b+1)),
      mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  unfold signed
  have u : insert b p t % 2^(11*(b+1)) = p % 2^(11*(b+1)) := by
    rw [insert,Nat.add_mul_mod_self_left,Nat.mod_mod]
  rw [← hmod (insert b p t), u, hmod]
theorem table_first (n b p t : ℕ) :
    table (n+1) b (insert b p t) 0 = unpackL b p := by
  funext j
  simp only [table, Fin.val_zero, mul_zero, zero_add, unpackL, lowDigit _ _ _ _ j.isLt]
theorem table_rest (n b p t : ℕ) (i : Fin n) :
    table (n+1) b (insert b p t) i.succ = table n b t i := by
  funext j
  have h : (11*i.succ.val+j.val)*(b+1)=11*(b+1)+(11*i.val+j.val)*(b+1) := by
    rw [Fin.val_succ]; ring
  have he : insert b p t / 2^(11*(b+1)) = t := by
    rw [insert, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
  simp only [table,h,pow_add,← Nat.div_div_eq_div_mul,he]
theorem table_ok (n b p t : ℕ) (x : V → ℝ) (h : 0 ≤ evalLinear (unpackL b p) x)
    (hf : ∀ i, 0 ≤ evalLinear (table n b t i) x) :
    ∀ i, 0 ≤ evalLinear (table (n+1) b (insert b p t) i) x := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [table_first] using h
  | succ j => simpa only [table_rest] using hf j

def readImp (n d : ℕ) : Imp (n+1) × ℕ :=
  if d%2 = 0 then (⟨1,[(1,Fin.ofNat (n+1) (d/2))]⟩,d/(2*(n+1)))
  else
    let count := d/2%16
    if count = 0 then (⟨1,[]⟩,d/32)
    else
      let w := d/32%64+1
      let den := d/2048%2^w+1
      let rest := d/(2048*2^w)
      let stride := (n+1)*2^w
      (⟨den,(unpack stride rest count).map fun u => (u/(n+1)+1,Fin.ofNat (n+1) u)⟩,rest / stride^count)
def policy (n d : ℕ) : Pick (n+1) :=
  let tag := d%16
  let m := keys (d/16%2048)
  let a := readImp n (d/32768)
  if tag = 0 then .norm a.2 m a.1
  else if tag = 12 then .trim (a.2/32768) m (keys (a.2%2048)) (a.2/2048%16) a.1
  else
    let b := readImp n a.2
    .pivot b.2 m (Fin.ofNat 11 (tag-1)) a.1 b.1

def sqrs (d : ℕ) : List (SquareTerm 11) :=
  let count := d%128
  let b := d/128%64
  let w := d/8192%512
  let Q := 2^(11*(b+1))
  (unpack (Q*2^w) (d/4194304) count).map fun u => (u/Q,unpackL b u)

def decode (n : ℕ) (ps : List ℕ) (pt st : ℕ) : Packet (n+1) :=
  ⟨64+32*(pt%4),ps.map (policy n),products n (pt/4),sqrs st⟩

variable (R : Rate)
def negative (b p : ℕ) : ℕ :=
  2^(b+1)*((2^(11*(b+1))-1)/(2^(b+1)-1))-p
inductive Tree where
  | win (ps : List ℕ) (pt st : ℕ)
  | cut (p : ℕ) (l r : Tree)

def Tree.check (b n t : ℕ) : Tree → Bool
  | .win ps pt st => (decode n ps pt st).check R (table (n+1) b t)
  | .cut p l r =>
    let q := negative b p
    decide (∀ j, unpackL b q j = -unpackL b p j) &&
      l.check b (n+1) (insert b p t) && r.check b (n+1) (insert b q t)
theorem Tree.sound (tree : Tree) (b n t : ℕ) (hc : tree.check R b n t = true)
    (x : V → ℝ) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (table (n+1) b t j) x) : Good R x := by
  induction tree generalizing n t with
  | win ps pt st =>
    exact Packet.sound R (decode n ps pt st) (table (n+1) b t) hc x hs hx hf
  | cut p l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : 0 ≤ evalLinear (unpackL b p) x
    · exact il _ _ hc.1.2 (table_ok _ _ _ _ _ h hf)
    · have he : evalLinear (unpackL b (negative b p)) x = -evalLinear (unpackL b p) x := by
        unfold evalLinear
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hc.1.1 j, Int.cast_neg, neg_mul]
      exact ir _ _ hc.2 (table_ok _ _ _ _ _ (he.ge.trans' (neg_nonneg.mpr (le_of_not_ge h))) hf)
end
end VPrice

namespace VPrice
abbrev State := ℕ × ℕ
def lsplit (s : State) (p : ℕ) : State := (s.1+1,insert 6 p s.2)
def rsplit (s : State) (p : ℕ) : State := lsplit s (negative 6 p)
def Covers (d : Rate) (s : State) : Prop := ∃ t : Tree, Tree.check d 6 s.1 s.2 t = true
theorem join (d : Rate) (s : State) (p : ℕ)
    (e : ∀ j,unpackL 6 (negative 6 p) j = -unpackL 6 p j)
    (l : Covers d (lsplit s p)) (r : Covers d (rsplit s p)) : Covers d s := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨.cut p x y,?_⟩
  simp only [Tree.check,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true e,hx⟩,hy⟩

theorem close (d : Rate) (s : State) (t : Tree)
    (h : Tree.check d 6 s.1 s.2 t = true) : Covers d s := ⟨t,h⟩

theorem Covers.sound {d : Rate} {s : State} (c : Covers d s)
    (w : Load) (hw : Bounds w)
    (hf : ∀ i, 0 ≤ QuadraticCertificate.evalLinear (table (s.1+1) 6 s.2 i) w) :
    Good d w := by
  obtain ⟨t,e⟩ := c
  exact Tree.sound d t _ _ _ e w hw.mass hw.nn hf

def upper : Rate := ⟨12,50,50⟩
end VPrice

/-! Matching the packed rows to the mathematical domain. -/
namespace VPrice
open SidonPacking QuadraticCertificate Poly

def Holds (w : Load) (xs : List L) : Prop :=
  ∀ r ∈ xs, 0 ≤ evalLinear r w

theorem holds_cons (w : Load) (x : L) (xs : List L) :
    Holds w (x::xs) ↔ 0 ≤ evalLinear x w ∧ Holds w xs := by
  simp [Holds]

theorem holds_nil (w : Load) : Holds w [] := by simp [Holds]
theorem Holds.comb {w : Load} {a b : List L} (x : Holds w a) (y : Holds w b) :
    Holds w (a++b) := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact x r h
  · exact y r h

def Matches (s : State) (xs : List L) : Prop :=
  ∀ (i : Fin (s.1+1)) (j : V),table (s.1+1) 6 s.2 i j=(xs[i.val]?.getD 0) j

instance (s : State) (xs : List L) : Decidable (Matches s xs) := by
  unfold Matches; infer_instance

theorem covered {w : Load} {d : Rate} {s : State} {xs : List L}
    (c : Covers d s) (h : Matches s xs) (hw : Bounds w) (e : Holds w xs) : Good d w := by
  apply c.sound w hw
  intro i
  have eq : table (s.1+1) 6 s.2 i = xs[i.val]?.getD 0 := funext (h i)
  rw [eq]
  cases hq : xs[i.val]? with
  | none => simp [evalLinear]
  | some l =>
    apply e
    exact List.mem_of_getElem? hq

def sectors : List L := [
  site 0, site 1, site 2, site 3, site 4, site 5, site 6, site 7, site 8, site 9, site 10,
  krow 2-times 5 (site 2+site 3+site 4+site 6),
  krow 2-times 5 (site 1+site 3+site 5+site 6),
  krow 2-times 5 (site 0+site 4+site 5+site 6),
  krow 2-times 5 (site 3+site 4+site 5+site 6),
  krow 2-times 5 (site 1+site 3+site 7),
  krow 2-times 5 (site 2+site 3+site 7),
  krow 2-times 5 (site 0+site 4+site 8),
  krow 2-times 5 (site 2+site 4+site 8),
  krow 2-times 5 (site 0+site 5+site 9),
  krow 2-times 5 (site 1+site 5+site 9),
  krow 2-times 5 (site 2+site 7+site 8+site 10),
  krow 2-times 5 (site 1+site 7+site 9+site 10),
  krow 2-times 5 (site 0+site 8+site 9+site 10),
  krow 2-times 5 (site 7+site 8+site 9+site 10),
  krow 1-times 3 (site 0+site 1+site 2),
  site 3+site 4+site 5+site 6-(site 7+site 8+site 9+site 10)]
def pairedRows : List L := [
  times 52 (site 0+site 1)-krow 1,
  times 52 (site 0+site 2)-krow 1,
  times 52 (site 1+site 2)-krow 1]

variable {w : Load}

set_option maxHeartbeats 450000 in
lemma sectors_ok (h : Bounds w) : Holds w sectors := by
  simp only [sectors,holds_cons,holds_nil,and_true,plus_ev,less_ev,times_ev,site_ev,krow_ev w h.mass]
  push_cast
  refine ⟨h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7,h.nn 8,h.nn 9,h.nn 10,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h.x2]
  · linarith only [h.x1]
  · linarith only [h.x0]
  · linarith only [h.left]
  · linarith only [h.z0]
  · linarith only [h.z1]
  · linarith only [h.z2]
  · linarith only [h.z3]
  · linarith only [h.z4]
  · linarith only [h.z5]
  · linarith only [h.y2]
  · linarith only [h.y1]
  · linarith only [h.y0]
  · linarith only [h.right]
  · linarith only [h.core]
  · exact sub_nonneg.mpr h.lean

lemma pairs_ok (h : Bounds w) : Holds w pairedRows := by
  simp only [pairedRows,holds_cons,holds_nil,and_true,plus_ev,less_ev,times_ev,site_ev,krow_ev w h.mass]
  push_cast
  exact ⟨by linarith only [h.p],by linarith only [h.r],by linarith only [h.q]⟩

def common : List L := sectors++[site 0-site 1]++pairedRows

theorem common_ok (h : Bounds w) (s : w 1 ≤ w 0) : Holds w common := by
  refine ((sectors_ok h).comb ?_).comb (pairs_ok h)
  simp only [holds_cons,holds_nil,and_true,less_ev,site_ev]
  exact sub_nonneg.mpr s

end VPrice

/-! Uniform bounds for the magnitudes in the packed coefficient test. Each
bound is at least the quantity used in the original, unoptimized proof. -/
namespace VPrice.Quick
open QuadraticCertificate AffineCoeffBound SidonPacking Finset Poly
variable {m : ℕ}

lemma abs_sum (l : L) (b : ℤ) (h : ∀ i, |l i| ≤ b) : linNorm l ≤ 11*b := by
  rw [linNorm,z11_eq]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans
  simp

def charge (d : Rate) : ℤ := ((d.a:ℤ)+d.b+d.c+350)*(132*132)

set_option maxHeartbeats 900000 in
lemma price_cap (d : Rate) (a : V → L) (h : ∀ i j, |a i j| ≤ 3) :
    (price d a).bound ≤ charge d := by
  let M : ℤ := 132*132
  have one (i : V) : linNorm (a i) ≤ 132 := by
    exact (abs_sum _ _ (h i)).trans (by norm_num)
  have two (i j : V) : linNorm (a i+a j) ≤ 132 := by
    apply (abs_sum _ 6 ?_).trans (by norm_num)
    intro r
    exact (abs_add_le _ _).trans (add_le_add (h i r) (h j r))
  have three (i j k : V) : linNorm (a i+a j+a k) ≤ 132 := by
    apply (abs_sum _ 9 ?_).trans (by norm_num)
    intro r
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h i r) (h j r))) (h k r))
  have four (i j k l : V) : linNorm (a i+a j+a k+a l) ≤ 132 := by
    apply (abs_sum _ 12 ?_).trans (by norm_num)
    intro r
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h i r) (h j r))) (h k r))) (h l r))
  have pay (i : V) {r : L} (hr : linNorm r ≤ 132) :
      linNorm (a i)*linNorm r ≤ M :=
    mul_le_mul (one i) hr (norm_nonneg _) (by norm_num)
  have z : (price d a).bound ≤ (d.a:ℤ)*M+d.b*M+d.c*M+
      (↑(50:ℕ):ℤ)*(M+M+M+(M+M+M+M)) := by
    simp only [price,plus,mulN,duo]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact mul_le_mul_of_nonneg_left (pay 0 (one 1)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (pay 1 (one 2)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (pay 2 (one 0)) (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (add_le_add (add_le_add (pay 0 (two 3 7)) (pay 1 (two 4 8))) (pay 2 (two 5 9)))
        (add_le_add (add_le_add (add_le_add (pay 3 (three 8 9 10)) (pay 4 (three 7 9 10)))
          (pay 5 (three 7 8 10))) (pay 6 (four 7 8 9 10)))
  apply z.trans
  unfold charge M
  norm_num
  exact le_of_eq (by ring)

lemma cut_cap (a : Bits) (i j : V) : |cut a i j| ≤ 3 := by
  by_cases e : a i
  · simp only [cut,e,↓reduceIte,site]
    split <;> norm_num
  · simp [cut,e]

lemma portion_cap (a : Bits) (i j l : V) : |portion a i j l| ≤ 3 := by
  simp only [portion,times,cut,Pi.add_apply]
  split_ifs <;> norm_num [site,krow,times,onSet] <;> split_ifs <;> norm_num

lemma diff_cap (a : Bits) : linNorm (diff a) ≤ 11 := by
  apply (abs_sum _ 1 ?_).trans (by norm_num)
  intro i
  unfold diff
  split <;> norm_num

def ceiling (d : Rate) : Pick m → ℤ
  | .norm _ _ _ | .pivot _ _ _ _ _ => 484+charge d
  | .trim _ _ _ k _ => 484+4*charge d+121*(4*(k:ℤ)+(k:ℤ)^2)

lemma ceiling_ok (d : Rate) (p : Pick m) : (p.gap d).bound ≤ ceiling d p := by
  have ho : linNorm (krow 1)=11 := by decide +kernel
  cases p with
  | norm w a h =>
    have hm : linNorm (onSet a) ≤ 11 := by
      apply (abs_sum _ 1 ?_).trans (by norm_num)
      intro i
      unfold onSet
      split <;> norm_num
    have hh := mul_self_le_mul_self (norm_nonneg _) hm
    simp only [Pick.gap,normMargin,less,mulN,duo,ceiling]
    push_cast
    exact add_le_add (by linarith only [hh]) (price_cap d _ (cut_cap a))
  | pivot w a i l h =>
    simp only [Pick.gap,pivotMargin,less,mulN,duo,ho,ceiling]
    exact add_le_add (by norm_num) (price_cap d _ (portion_cap a i))
  | trim w a b k h =>
    have h1 : linNorm (krow (4*k)+times ((k:ℤ)^2) (diff b)) ≤
        11*(4*(k:ℤ)+(k:ℤ)^2) := by
      apply abs_sum
      intro i
      simp only [krow,times,diff,Pi.add_apply]
      split <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (k:ℤ)]
    have h2 := mul_le_mul (diff_cap a) h1 (norm_nonneg _) (by norm_num)
    simp only [Pick.gap,trimMargin,plus,less,mulN,duo,ho,ceiling]
    push_cast
    exact add_le_add (add_le_add (by norm_num)
      (mul_le_mul_of_nonneg_left (price_cap d _ (cut_cap a)) (by norm_num)))
      (by linarith only [h2])

lemma cell_le (t : ℕ) (i : Fin m) (j : V) : |table m 6 t i j| ≤ 64 := by
  have h (z : ℕ) : |((z % 128 : ℕ) : ℤ) - 64| ≤ 64 := by
    rw [abs_le]
    omega
  exact h (t / 2^((11*i.val+j.val)*7))

def productsCap (ts : List (ProductTerm m)) : ℤ := 495616 * ((ts.map Prod.fst).sum : ℕ)

lemma productsCap_ok (t : ℕ) (ts : List (ProductTerm m)) :
    (ts.map (fun u => (u.1 : ℤ) * (linNorm (table m 6 t u.2.1) * linNorm (table m 6 t u.2.2)))).sum
      ≤ productsCap ts := by
  have h (i : Fin m) : linNorm (table m 6 t i) ≤ 704 := abs_sum _ _ (cell_le t i)
  unfold productsCap
  induction ts with
  | nil => simp
  | cons u ts ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    apply add_le_add _ ih
    rw [mul_comm (495616 : ℤ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (h _) (h _) (norm_nonneg _) (by norm_num)

def cap (d : Rate) (c : Packet m) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * ceiling d p).sum +
    (productsCap c.pt + (c.st.map (fun u => (u.1 : ℤ)*(linNorm u.2*linNorm u.2))).sum)

lemma cap_ge (d : Rate) (t : ℕ) (c : Packet m) : c.bound d (table m 6 t) ≤ cap d c := by
  simp only [Packet.bound,genBound,cap,Nat.cast_zero,zero_mul,add_zero]
  refine add_le_add ?_ (add_le_add_left (productsCap_ok t _) _)
  suffices ∀ ps : List (Pick m), (ps.map fun p => (p.weight : ℤ) * (p.gap d).bound).sum ≤
      (ps.map fun p => (p.weight : ℤ) * ceiling d p).sum from this c.ps
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (ceiling_ok _ _) (by positivity)) ih

end VPrice.Quick

/-! Compute the packed value by evaluating selectors at their Sidon powers. -/
namespace VPrice.Quick
open QuadraticCertificate SidonPacking AffinePackedValue Finset Poly
variable {m : ℕ}

def cash (d : Rate) (x : V → ℤ) : ℤ :=
  d.a*(x 0*x 1) + d.b*(x 1*x 2) + d.c*(x 2*x 0) +
    50*(x 0*(x 3+x 7) + x 1*(x 4+x 8) + x 2*(x 5+x 9) +
      (x 3*(x 8+x 9+x 10) + x 4*(x 7+x 9+x 10) +
        x 5*(x 7+x 8+x 10) + x 6*(x 7+x 8+x 9+x 10)))
def fund (u : ℤ) : ℤ := z11 fun i => u^mark i
def coin (u : ℤ) (a : Bits) (i : V) := if a i then u^mark i else 0
def purse (u : ℤ) (a : Bits) : ℤ := z11 (coin u a)
def rest (u : ℤ) (a : Bits) (j i : V) :=
  2*coin u a i + if j=i then fund u - 2*purse u a else 0

variable (u : ℤ)

lemma lv_add (a b : L) : linearValue u (a+b)=linearValue u a+linearValue u b := by
  simp only [linearValue,z11_eq,Pi.add_apply,add_mul,sum_add_distrib]
lemma lv_sub (a b : L) : linearValue u (a-b)=linearValue u a-linearValue u b := by
  simp only [linearValue,z11_eq,Pi.sub_apply,sub_mul,sum_sub_distrib]
lemma lv_times (n : ℤ) (a : L) : linearValue u (times n a) = n*linearValue u a := by
  simp only [linearValue,z11_eq,times,mul_assoc,mul_sum]
lemma lv_row (n : ℤ) : linearValue u (krow n)=n*fund u := by
  simp only [linearValue,z11_eq,fund,krow,mul_sum]
lemma lv_on (a : Bits) : linearValue u (onSet a)=purse u a := by
  simp [linearValue,onSet,purse,ite_mul]
  rfl
lemma lv_diff (a : Bits) : linearValue u (diff a)=2*purse u a-fund u := by
  have h : diff a = times 2 (onSet a)-krow 1 := by
    funext i
    cases h : a i <;> simp [diff,times,onSet,krow,h]
  rw [h,lv_sub,lv_times,lv_on,lv_row,one_mul]
lemma lv_cut (a : Bits) :
    (fun i => linearValue u (cut a i))=coin u a := by
  funext i
  by_cases h : a i
  · simp [cut,coin,h,linearValue,site,ite_mul,z11_eq]
  · simp [cut,coin,h,linearValue,z11_eq]
lemma lv_portion (a : Bits) (j : V) :
    (fun i => linearValue u (portion a j i))=rest u a j := by
  funext i
  have k := congrFun (lv_cut u a) i
  by_cases h : j=i
  · simp only [portion,lv_add,lv_times,k,if_pos h,lv_sub,lv_row,lv_on,one_mul,rest]
  · simp only [portion,if_neg h,add_zero,lv_times,k,rest]

theorem cash_eq (d : Rate) (x : V → L) :
    (price d x).fast u = cash d (fun i => linearValue u (x i)) := by
  simp only [price,plus,mulN,duo,lv_add,cash]
  push_cast
  rfl

def amount (d : Rate) : Pick m → ℤ
  | .norm _ a _ => 4*(purse u a*purse u a)-cash d (coin u a)
  | .pivot _ a j _ _ => 4*(fund u*fund u)-cash d (rest u a j)
  | .trim _ a b t _ => 4*(fund u*fund u)-4*cash d (coin u a)+
      (2*purse u a-fund u)*(4*(t:ℤ)*fund u + (t:ℤ)^2*(2*purse u b-fund u))

lemma amount_eq (d : Rate) (p : Pick m) : (p.gap d).fast u = amount u d p := by
  cases p <;>
    simp only [Pick.gap,normMargin,pivotMargin,trimMargin,less,plus,mulN,duo,
      lv_add,lv_times,lv_diff,lv_row,lv_on,one_mul,cash_eq,lv_cut,lv_portion,amount] <;>
    norm_num

def val (d : Rate) (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 145 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * amount (FastPacked.base c.bits) d p).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)

lemma val_eq (d : Rate) (c : Packet m) (f : Fin m → L) : val d c f = c.masked d f := by
  simp only [val,Packet.masked,amount_eq]

end VPrice.Quick

namespace VPrice.Quick
open SidonPacking

def check (d : Rate) {m : ℕ} (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check (table m 6 t)) &&
    decide (2*cap d c < FastPacked.guard c.bits) &&
    PackedGuardMask.check c.bits 145 (val d c (table m 6 t))

theorem pass (d : Rate) {m : ℕ} (c : Packet m) (t : ℕ) (hc : check d c t=true) :
    c.check d (table m 6 t)=true := by
  simp only [check,Packet.check,val_eq,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨hc.1.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cap_ge d t c)
    (by norm_num)) hc.1.2⟩,hc.2⟩

def fast (d : Rate) (n t : ℕ) : Tree → Bool
  | .win ps pt st => check d (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 6 p
    decide (∀ j, unpackL 6 q j = -unpackL 6 p j) &&
      fast d (n+1) (insert 6 p t) l && fast d (n+1) (insert 6 q t) r

theorem fast_ok (d : Rate) (t : Tree) (n q : ℕ) (h : fast d n q t=true) :
    Tree.check d 6 n q t=true := by
  induction t generalizing n q with
  | win ps pt st => exact pass _ _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩

theorem close (d : Rate) (s : State) (t : Tree)
    (h : fast d s.1 s.2 t=true) : Covers d s := ⟨t,fast_ok d t s.1 s.2 h⟩

end VPrice.Quick

/-! Sidon evaluation of packed rows by shifts. This specializes our
sixteen-slot digit proof (#420594) to eleven entries of seven bits. -/
namespace VPrice.Digits
open QuadraticCertificate AffineCoeffBound SidonPacking AffinePackedValue Finset
variable {m : ℕ}

def nz (f : V → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10

lemma nz_eq (f : V → ℕ) : nz f = ∑ i,f i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,nz,← add_assoc]
  rfl

def bit (r j : ℕ) : ℕ := (r / 2^(j*7))%128
def take (t : ℕ) (i : Fin m) := t / 2^(77*i.val)
def asc (b r : ℕ) : ℕ := nz fun j => (bit r j.val) <<< ((b+1)*mark j)
def basis (b : ℕ) : ℕ := nz fun j => 64 <<< ((b+1)*mark j)
def lv (b t : ℕ) (i : Fin m) : ℤ := (asc b (take t i) : ℤ) - (basis b : ℤ)

lemma td (t : ℕ) (i : Fin m) (j : V) :
    table m 6 t i j = (bit (take t i) j.val : ℤ) - 64 := by
  unfold table signed bit take
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [show (11*i.val+j.val)*(6+1)=77*i.val+j.val*7 by omega]
  rfl

lemma bit_ev (b t : ℕ) (i : Fin m) :
    linearValue (FastPacked.base b) (table m 6 t i) = lv b t i := by
  unfold lv linearValue
  rw [z11_eq,asc,nz_eq,basis,nz_eq,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [td,sub_mul,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,FastPacked.base]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def generator (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 11)) : ℤ :=
  (pt.map (fun u => (u.1 : ℤ) * (lv b t u.2.1 * lv b t u.2.2))).sum +
  (st.map (fun u => (u.1 : ℤ) * (linearValue (FastPacked.base b) u.2 *
    linearValue (FastPacked.base b) u.2))).sum

lemma gen_eq (b t : ℕ) (pt : List (ProductTerm m)) (st : List (SquareTerm 11)) :
    genVal (FastPacked.base b) (table m 6 t) pt st 0 0 = generator b t pt st := by
  simp only [genVal,generator,bit_ev,Nat.cast_zero,zero_mul,add_zero]

def val (d : Rate) (c : Packet m) (t : ℕ) : ℤ :=
  (PackedGuardMask.mask c.bits 145 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * Quick.amount (FastPacked.base c.bits) d p).sum -
      generator c.bits t c.pt c.st)

lemma val_ok (d : Rate) (c : Packet m) (t : ℕ) :
    Quick.val d c (table m 6 t) = val d c t := by
  simp only [Quick.val,val,gen_eq]
end VPrice.Digits

namespace VPrice.Rapid
variable {m : ℕ}
def check (d : Rate) (c : Packet m) (t : ℕ) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check (table m 6 t)) &&
    decide (2*Quick.cap d c < FastPacked.guard c.bits) &&
    PackedGuardMask.check c.bits 145 (Digits.val d c t)

theorem pass (d : Rate) (c : Packet m) (t : ℕ) (hc : check d c t=true) :
    c.check d (table m 6 t)=true := by
  apply Quick.pass
  simpa only [Quick.check,check,Digits.val_ok] using hc

def fast (d : Rate) (n t : ℕ) : Tree → Bool
  | .win ps pt st => check d (decode n ps pt st) t
  | .cut p l r =>
    let q := negative 6 p
    decide (∀ j, unpackL 6 q j = -unpackL 6 p j) &&
      fast d (n+1) (insert 6 p t) l && fast d (n+1) (insert 6 q t) r

theorem fast_ok (d : Rate) (t : Tree) (n q : ℕ) (h : fast d n q t=true) :
    Tree.check d 6 n q t=true := by
  induction t generalizing n q with
  | win ps pt st => exact pass _ _ _ h
  | cut p l r hl hr =>
    simp only [fast,Tree.check,Bool.and_eq_true] at *
    exact ⟨⟨h.1.1,hl _ _ h.1.2⟩,hr _ _ h.2⟩

theorem close (d : Rate) (s : State) (t : Tree)
    (h : fast d s.1 s.2 t=true) : Covers d s := ⟨t,fast_ok d t s.1 s.2 h⟩
end VPrice.Rapid

namespace VPrice.Cert0
def base : State := (36,0x1264c081264c0805e4c983060c183060c16f060c9812604981260492f260c183060c183060b783260409326040932649783060c183060c18305bbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def verified : Covers upper base := Rapid.close upper base (.cut 0xfdfc17efe0c17f05fc1
(.cut 0xfe0bf83060bf82fe0bf
(.win [0x3194da568c70fd4b5f0228792,0x283c29989280fd503f02287a1,0x1c4b605cf313bd4b73022f812,0x188119be8693bd5053022f821,0xba396b34914dd551f02287c8,0xfb715c69868bd551f02287c9,0x4b51e48daba2db0bc2203fc856f63dbd85497beec9dbcac0baaf09c9e2a61b8fd38f71c,0xba1b7f096d5bd5533022f841,0xb10f76f25a7bd5533022f842,47336563806550,0xc0f0b8fc4acfd551f02287c2,0x96de389d062eac] 0x164f022d1ab32e8cfecd140943c794869db5c524d9e2c055d4aadcd51ed4282ca9b7161e80d2eab3c81766fcbd0e46ca8e050df64286d533abd1149edbfc5f25a3222f2bcba712b2756acb56711b7d1fc1a8419cb78f825c858aa035a8eef4c656455be4717c4a6dd0b2760906e28375d942aa34f6e75eea36423b84216b9fa7f4d42437da3068900d3dd9b3cba0200e20f3ee7ab676d0a12be32793ba7df7c362c9bf80c32d69afbe8d97ad4f49f2af41face83a3f69ae23c8dd1b9a1ea8a58ec82ced35aab22989959050f67e70db12091686f168b540e060cc 0x1610f22d6e8db702c101)
(.win [0xedcd7c8e0fd4b5f0228792,0x247b095a0fd503f02287a1,0x1bb97713bbd4b73022f812,0xdefab39bbbd5053022f821,0x2c7a57514dd551f02287c8,0xc95470a7dbd5533022f841,0x23ec938a50229156,0x96b91d98cfd551f02287c2,20629828358492,32525176820060] 0x27276c4b6d649ce2dc3d7f4b0625dddd1e5e1b39f0cdf1764f56c028f05f984c4e241ff2c23affd3525dc18e0080d334ecec0ce0f49be2e1a1c39bbaaef36884d9aa3f7f81ce875825ab41552eb70913dfebf43100c3828c10161118dc8b6de09859b6fb84f31a0950faae97f98802d0a0f1b03d079aa90f94be2a10f5b0c16c343f04e49108add1c8d0e0383a5e0097b7a123de221d832309838c8 0))
(.win [0xb477abd2682e66b0228792,0x66a7d20c5bb44dbbd503387a1,0x5a4cb089982e67f022f812,0x6709e571982eb3f022f821,0xaaf597b4202efeb02287c8,0xa20647c6eac,0xc068f247ed022f71c,0x4032fbd3982efff022f842] 0x46e5748a1d568fb46cdad00d688d910728742ffe7d071fc0dde47e82edae98031fdf6de86439d0ad5a909c6faad26af5347666c5f010fc1f32e0fcea9b84eb8e3e73fea8c7d46c0d3869f1b2ad55b7b5bd0db96118b24e9c24cf2120ddac8f05d043bc9a1134a4c0fade352adcbbd7363ab5a7d7c0066ec520819c1d41f4d4b083f66831a68295c40104a20e9d20f11807b94003360168d0105bac509838d4 0)) (by decide +kernel)
end VPrice.Cert0

namespace VPrice.Cert1
def base : State := (32,0xfdfc17f02040810204082f60c18305ec18305fbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
def s2 := lsplit base 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c2 : Covers upper s2 := Rapid.close upper s2 (.cut 0xfdfbf7f060c182fe0c1
(.cut 0xfdfbf7f060c183060bf
(.cut 0xfdfbf7f060bf82fe0c1
(.win [9242164923628,8457450293180,193950189500,0x60fa68caac0c3f307318,5914829719532,437231591323969] 0x473e8af9b2e7016e54a2169bee77f4995fb876b3d1cf8b0aaa00644dce451a1413a70b79b54d98a2923b9a700812ffa61d00758c7e9eddeee2df705f0b062f6c21671c8d86dc5156b8c8c9a1d1b8a821209fe7957e7594e7c54f960e13293c90cbacb7f98faa4c71ae60350cef2cebc4c95e306eb33fac1bffb5206ef257d8078faa3ba86bda86506828e0 0xeba58ab92c82b4b6bf644c14102)
(.win [5428233964780,9490467720428,0xc9b275407bc,352864110524,0x14ea36fa22c0c3f307318,3610545817580,3307616405484,39835301957] 0x3ce017e8a66defbaf7391700d49d1fb47b5f4e41140b5e639b09c40de9266ea4d2e054f69734baa43fc511e1eb22697145000d128cf0ba467a94b83427737ab8a83c5dbfaa4e84c7cc5a0ab50b63accf3468e8d9eedc38737bec72576eddf3aa46f753d725593324b116dc42c04415ee2acaa020d93efc5455f8b9c0896fba91001a32d0efa82507830cc 0x276cb157259276c72b9649016102))
(.win [83914859875564,26319353154796,60412739782588,0xb274fe507bc,20044739352,405147748328,103280638017] 0x99894a08863288784521f3efb0532317426033235924294ece4f828eb206cd4324e7ebbf6f72c417a40e05ae251b6d054922760e9474499f30e82e675c59b0bca8e3c31d7875c013e96e7bc9ca598a77d2e28b4eb7e73021e928ec8eff6a9894b66ba79d5a837fd7dda27888a73a3ea2194613b1960e9377672295a1681cd653c939580a8436e30e9274c5ad3face97409ac72c595b21408c540a093bc4e2dd64042391e50903cdc 0x5dcb6bf644e827472c79e501e102))
(.win [5886292856044,3180605672684,0x3a251e92907ba,0xac4b5021d84a] 0x2ddb11d2ee2bf7540471ea931f3e42938070b84d99007f319375e673219ac0ea7a61805c91df432b2c7f53e2772a1036f04223287999373cc4945b77e4177aa01f7e8bc12167b2a889f2c37a866c441021aebaf53a8830cbd4d21f86435747d799d39f1914036a15720facee0fc821f432af16aff7a44c6041323e2d14915c2eb9e2306828dc 0)) (by decide +kernel)
def s9 := rsplit base 0xfdfbf8305fbf83060bf
def s10 := lsplit s9 0xfdfbf83060bf83060bf
def s11 := lsplit s10 0xfdfc182fdfc18305fbf
def s12 := lsplit s11 0xfe0bf7f060bf82fe0c1
def s13 := lsplit s12 0xfe0bf7f060bf82fe0bf
def s14 := lsplit s13 0xfe0c18305fc17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c14 : Covers upper s14 := Rapid.close upper s14 (.win [12979211494,357678608662,201768245572,5934049930926426,0xcbb7064c18577ec8870d458a603cf83587a3,0x409384dc32f107cf09d1865a744889c9,0x8b48e06f5c602610258dc9,0xaf8835f72da1da5c4549543291d33025f813,578948245044,0x1cfcb9d20d7472014fdd6ef8f6e1a6639] 0x2c6fea4560df5a3bf40e941ddda4aafe0400c74f97ed39c34b443451391c1951ccd539303fd606a7d7838ea5d9950aef58360b8730cca21a640c15993e33d577650b4d131668de8414db65ab5f690ac95a0652a11d4ab5f0b3182f73ff64303a019eeea17b77c4c29423be7bf53d726585d5ac67894b45a8d995bd3e2f8c4513448f03c2dda35dac1aa130994184948cc30dc730d39104618193744644e20abf3387532d42f304640983cd8 0) (by decide +kernel)
def s15 := rsplit s13 0xfe0c18305fc17efdfc1
def s16 := lsplit s15 0xfe0bf7f060bf7f05fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c16 : Covers upper s16 := Rapid.close upper s16 (.cut 0xfdfbf82fdfc18305fbf
(.win [0xb1ed87355b44f39a8d11f2008588000] 0 0)
(.cut 0xfdfbf83060c182fe0c1
(.cut 0xfe0c183060c17efdfbf
(.win [0x1250dfce3ad8b0ce6,0x7bb5dd3ce2936e7116,0x7a7315c2409ef95944,0x15b8d54912752302186aa,0x16525a3926a6b42012c857bd51b9a9d5db37cb50354f83587a3,0x3e12dfa1a3bfed6377e90354f83587aa,0x64916497c969e216c32de8801b1e04acbdf04b0598dc9,0x1bfff6d64299c9f3c4d2d111c159207ceb933e186239,0xec9610c56e6c4e889b7218696b749e1f927d15fa23837f813,0x19474796930712634] 0x85dbcb0172a1f62e75c92e97a4f82cbf46c8dd64675eb28b0c27d7b9fd670050ba55f20a92e84c012b010fed7d19f26d5b77f1db0fb96af10e33bb41e3366f2fad0c317c46671c6752447e9363efafe5c721f912bc617420bc60da87aade58945683e9fd2239a8e45d018575b9631760dd731c056c2e3d3e73d24fc403b169e1dc8b83ac53ccda45d1b9e14948af48576367fc568ae3873a7ac5b0d0438e1afee25efcbeed4f2a302885d074bfe7c91024de84d04f73b02e3fd07f833cb056e445367dfdae8b9a054d97626c7d388efb415f0a77db558e18ac2c4e0cbe5b9a4372bcf23deb18b8f57c9a03aa02217e940c9eed8090214982ad173c42c5060cc8c28a6704103cfcf98ab9df2f04af83a7191925e7df014ac28975848271b8e97c199a4e371d2f6fbcd2c8751fc583937904427964f702201b93b250e2093c44bedd05faed9415d200ce9cafaa05041a0b0c5 0x91916060c4c67a496486833596447720db96cb2b0013266cc65c4ae537c5400da12573e511db1ccdba57c1c8ec4dc38ec9259062105)
(.win [262270684390,0xd613e6a7116,0xd242fe75944,0x7a1d5e302186aa,0x6f5e52d32e954dac6f618a7a608dc5d0354f83587a3,0x68c9fb32435010354f83587aa,0x2891fd57f093ade3cb6c8cc2b627aab8d14698dc9,0x3689695c60f08ae5860a224bdfc61747ebcc46f813] 0x135b2e29099428ea1417f546798d7e5c293b1e5a871e2972082d0cc9825db24f8100e48e8c0f98f9ccd0718603c297bcdf40ea5c79694332c2ae48c43c0648f57ab51d01b0556366350bdcae51dcb20e1cbdbab8b503d2952b10140c04c60 0x34d519e92592187e9c1b72d96572154c38ec925902c103))
(.win [586858066198,586846853444,0x3e8d87b4bf09bfb3e18e07a3,362098460586] 0x1c7f98b884a19427e564be6833e7a9b66af253103b286a9aa69c1e03366c843d2e19befbb39bcbb72c8023e7eb945da2fa08e41f5350bf74420a3640a04048 0xb8922b7ddb936b67aae822082))) (by decide +kernel)
def s23 := rsplit s15 0xfe0bf7f060bf7f05fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c23 : Covers upper s23 := Rapid.close upper s23 (.win [70496121110,51191634244,0x12e22b4654b42257d21f42f42fd7c66af83587a3,0xaf06c5a2fd7c66af83587aa,0xd82953e5d7622e97ec7b13c54c4889c9,0x52382887e2df09c24ec7ca41574498dc9,0xf81d8a4f6e5b30cb89e6f346b456fc6239,0x1408dd52f431baedcf0223db11889bcee436f813] 0x3de910cfdff28c64ebae0730c7750a0e7919812fa39a10e54b09238b15c427052f3926644dcee385a2c356f290c24db6d98892424e0c6a07d41afd7215a511213a915ed917ebf56e3f41b7b8099cb16983e9e96c1c43ee556158969081e93cdc1a64121d875bcad53c718d89c1c5cc5cd58a8dcc15678c837de6ba5bd53327f0116ca7312f84a5295543d1451b461df50bacc4408030d8 0x22d667aae81c081) (by decide +kernel)
theorem c15 : Covers upper s15 := join upper s15 0xfe0bf7f060bf7f05fc1 (by decide +kernel) c16 c23
theorem c13 : Covers upper s13 := join upper s13 0xfe0c18305fc17efdfc1 (by decide +kernel) c14 c15
def s24 := rsplit s12 0xfe0bf7f060bf82fe0bf
def s25 := lsplit s24 0xfdfbf8305fc183060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c25 : Covers upper s25 := Rapid.close upper s25 (.cut 0xfdfbf7f060bf83060bf
(.win [0xaaac909327bc,3209303191830,73567788341708,1570578323780,1143598160196,448177252001,771762641217,234676948197,98134875246060,22240327955,345884731639788] 0x8760f14ffdac551475451128525f7fd7ce3ee6a34e9345b5734705c8e6a6ae92ed20e715bd78dcfa57a409e5827b8194c644cf6e9f1b643fb3fabbab555e7f7a1673a5eafd254df7ac90962e2cd41b98f2a7501cb29986d201b079b3b5deaadeb1c4d7bd42b754963c51ed0daf85ee6c7ff9a40661fb34fee1a54cc34fcbebc283082b02fd26219dc50815e802a6ff0a7b2e62c88e8c024e04a3d106e7e01065fc640a844c8 0xa3fd3a7aaa88cf267aae828082)
(.cut 0xfdfbf7f060c183060bf
(.win [0xbe27e0fe27bc,269939444966,2996113010966,1210531338564,1561740581188,313994847905,816787249473,153802968293,421060309272,0x8e4108fa07ec,0x83b2e0fa07ec] 0x4aae0ad1bfd66df8ba256e0699abd916bd01847af538959386a75a7e00729c3e591ed3771af11f1c967ec4abc18869148e3143ba369246864b3e1699f562d0f2b10d45d4114ed27b9dc06f4f15442658d291f373b46435451984f02e78ada7137e3e479230b90a32f82c113feccab717c832ee7bf4b5049fe8b7bbe396bcc06db043a0b3c51538c10636d02f77c62ecc4e0234c1047f40313d5b05163ea4247313a60a840c4 0x1a5b5b6949462b86e984c3b4cc43c500e34957a98a8769091916f2f0f132efba5f1e1e6222262026185)
(.win [28230299822012,12150967526,408092963094,401912781124,46952572468,40552303845,2845384117740,5288158799005665,263968524264,71388000536] 0x362a6e9446f27741f310376477b48472933b54fa4830791b7a2aac0e43109178ffa6d6c69c35b5428c5e916d49b2ec9055c60bfb305166b17caa6bcd68bdef936ea257b744f15d9d07c924196e9ed6e30ee7a9e408fd96a657e3c29051660c2e765195e2385d3aa1f055ccb2309e8e4578fc55ca62e43eb5b10404e0180af4212dd088d4167c0aa7e058d742bf5106397a44fe9ca40983cc4 0))) (by decide +kernel)
def s30 := rsplit s24 0xfdfbf8305fc183060bf
def s31 := lsplit s30 0xfe0bf83060bf7f05fc1
def s32 := lsplit s31 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c32 : Covers upper s32 := Rapid.close upper s32 (.win [0x1106e103302187fc,25588895059948,1111876052924,391030253500,34381601995100,570230468886,148530944324,325237217604,309142247745,46931076661,0xbeee7a19273c] 0x138e57ec373da493abc28fbaa00c1163f0d27d53b5b021220cb5a383979b5c67c28125e423f75de54dd17aff644eec673233dce7010b4e06110e354897fffa8f8d9ec79e18f29499ddbb24029c83eb74014973a393deb62779850cac2727840cea316443d63dc620172806e9e10d04882bde218018013866183a888c2a2401a388786f00882ac3bf2d244b98dd6230c0868216082780b79c245f106d0f8250983cd0 0x3d4838ec925909c3472c79e501e102) (by decide +kernel)
def s33 := rsplit s31 0xfe0bf7f060c17efe0c1
def s34 := lsplit s33 0xfdfbf7f060c182fe0c1
def s35 := lsplit s34 0xfdfbf7efe0bf83060bf
def s36 := lsplit s35 0xfdfbf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c36 : Covers upper s36 := Rapid.close upper s36 (.win [0x2475dcd4c7d2380fec,0x6410faa5568987116,0x54fba7f6c74ef5944,0x1da725f76764e26a1,0x2d457842e6a50de6,0x18df6ff505c509c9,0x35885a6a80b2b358cc,0x1ac107e7caaaa21be428a96e20df44687a1,0x1d3b9860854b56e2a428a96e20df44687a3,0x8016b52b10a606a8,0x161aecf732a626a8] 0x162b465324a44f4ddff8e0ab932e8fb0d27ad3ee956750f49c1f01145eb7f4110686616bf353e7b985c52af10936552e1dabcefdd9ccf59f359b705821c3ce9873cd839bd61bfdeec28ebe36385e5481cb05ce7c18bb56468248f8967d4889398a265da0f1776d1b499f3d302222a9e27f9382061d40d64ca881aa669e226de3274f9daa468bcfff6421e4200d2172b911323ee54b0a1ab2360b0e0396bff48a1107e0673eeee92305ab959eb395d0e74182fc1b68cd79b459d75236a0eae6679e00919bd9a7655bde9fc846878d3ce8653599cf133bf19714839d555c990e1cd89667e1eaab5232c5416639c2ee5cab92c65f74a95d00d7f63d915945d4dbebdd57635e1cbcc7f534c90eec156d5bb38c504f51d1d4e0da5e04178a0b1 0x1245a3d1602524c3c54b557ab45f82b21e1e622226205a182) (by decide +kernel)
def s37 := rsplit s35 0xfdfbf83060bf82fe0bf
def s38 := lsplit s37 0xfdfbf82fe0c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c38 : Covers upper s38 := Rapid.close upper s38 (.win [0x218f2928f007116,0x1e145f5f94a5944,0xb3425c54ab26a1,7275979859955174,0x9476f715c09c9,0x4a3b7ba460dc9,0x6f54e6fd6181aaa62abb7a3ff44687a1,0xd2ea035db649fb02eabb7a3ff44687a3,0x2738db791f0ea3] 0xc54f8758a51a0d173f7d7adaf91a8de8606967c8d41141d2ae2f7c5f653f3aba54b1662fe459430ea99f4644eb8d891a5c9f01970412568f12008371b72c1d63f434638ed2e9c597b96dfb0038c81a4dcafa018a5bf0c5e48459c4d105aa38860d515fbdc9a7c9ed4b0cd8e245636c922fdcd48be1f4c1b3ffc0e396064b6ff5561ab5de7a1d8e5bd0e63b8704ae56f755438cfacbc69ae2ec607403bc0745c5026803e7bc86447654c0c485e75ff0ef7765a2be00d9fd19b143253128808d 0x271a109094930f152d59d65a1349e1e6222262046182) (by decide +kernel)
def s39 := rsplit s37 0xfdfbf82fe0c182fe0bf
def s40 := lsplit s39 0xfe0bf7efe0bf82fe0c1
def s41 := lsplit s40 0xfdfbf83060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c41 : Covers upper s41 := Rapid.close upper s41 (.win [0x31b0462bdb7f97907116,0x31a3a0c550212c6b5944,0x72cba0e6f11786326a1,0x3e67b271e388d009c9,0x2f4bc9fe027cc02734,0x17ef82b367575d7844,0xde7cbc5d07bccdba9c6eb3c31af573d2a8cd36fae1b7807987a1,0x27146426aa90cb2d540bfb6d27af573d2a8cd36fae1b7807987a3,0x215352456bac26f0ea3,0x30bbde8400f0487913,0xd7453b84add45e080fac] 0x1d9a430a1687b5db10cd496845c906c530db952825cff1a94c08b2231da48ee41baf5321db03fe743aec584bedf3f481c15c3a1568337c785e0533ab09d81300c2ad6c6d05738e09b09b98feef5f6da147232fed10c0348d43191490ebd2b4786bddf1021d67e6481eb98aa45cef612274d249298db377c1bbfbd51d7095a5d76198c1d9dab0e71c13613734bf351d1b464dcf646f38ea23c68d308cd147f2dd025dbef19e28a45216fc01628fcc0ed05fc676dc7ac9e804162ba4ccb30d3096683ae035084d6ad453ccedcfb094721e6461e65ec48d3191c6c2d9820290d43eb3cb0cf5101135a281d6775eda0e0948220c41e4fcc7e210897fc1d8101d730b5da4f7120598a68911af6100157e2a65465c7c0c0bd66cdc8577e599893c88b5b51bf6e0b209d189c5c624db5fd4cb9d8fc882d27994d11eecc0566f8c9923c712021e023dc79822471d0c8a9 0x30ed55f5f8eb393cbc44444448012b6f8b404588a8b657b7c70150dd7ca84e311514f0ef171d3524ae950b031e1e622226206e184) (by decide +kernel)
def s42 := rsplit s40 0xfdfbf83060c182fe0bf
def s43 := lsplit s42 0xfdfc182fdfbf8305fbf
def s44 := lsplit s43 0xfe0c18305fc17f05fc1
def s45 := lsplit s44 0xfdfbf7efe0c182fe0c1
def s46 := lsplit s45 0xfdfbf7f060bf82fe0c1
def s47 := lsplit s46 0xfdfbf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c47 : Covers upper s47 := Rapid.close upper s47 (.cut 0xfdfbf7f060c18305fbf
(.win [241993019670,241929902404] 0x11cc67e77129c9e4ccd26a08d51fdd9ab1e16b2a50065e8b0c3e5ec4a0346699352090342c 0x1c842aac965941c101)
(.win [0x7f416e249a59ddb07116,0x7d90bfd5fa2e79ed5944,0xf2c72f23aeac9d526a1,0x12e43b8f3c21d0809c9,0x5d44fb9114920f2734,0x90f16c4b085c96207a3,0x1ab45d1c2231b567913,0x5f5ee68199945720fa3,0xe6fec544fdfea40de9,0xb988e8d806d2a5f306bc] 0x51f916f7bc18993a93faf2d3fed6b6d9ebf5e2458b21aff0187ff2bab8fca548c8f0115b467eb566d57bffc111e4c389967ed48f20df64af89d7ca4763ef33c398511ef2b80100edd1e3fe801d23f92ca1852e23c1df02ebf3f384adbf199261fdcf11a48cbd030a913279a3ca7b2a8dfefe112975cee2f00f941e3b51020e073e84b55127ed19a72254474fef73bcce21271aa031f2a51ca3ee04a66bee4742f977295ca5e3cf51897dc95d5090076acb10c071d80a45f43c8105a17d05c0901238ee571e0ddfd6eec86dca9dceee9f46fd94096ee505abe8e83322a7c510e0003d2ed4c3315685388e06e32a47d7866e636eb1ad15c81d2eb66a320e0954c578da913af991d2240bbdb91bf77be52d237981b726d0073058eaea687fedfe02b98c8a8a565cc14f59e8e9357fb81cf6c6156b2e3203495c877501172046bc7e8d0027c041d8d4a5 0x7009f01c757c127ca1283df083c007fbb8893c241f979616a2cefd000c75a3b11a783aceb95ed8bfcfbc198dafcf63287c5f0842108423c04db275c06db8f83e308421184070205)) (by decide +kernel)
def s50 := rsplit s46 0xfdfbf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c50 : Covers upper s50 := Rapid.close upper s50 (.cut 0xfe0c17efe0bf7efe0c1
(.cut 0xfe0bf83060bf82fe0bf
(.win [0x1c6030e9f04706577116,0x1b20420934128b235944,0x8e312d260a4c33426a1,0x1be0c767e5219430de6,0x12b8bc2293a41990dc9,0x339a338cc5b493b07a3,0x19d40da3648ea9f7913,0x5d51f97a14769f7916] 0x27f56c65176cad389a02df7514355ecd228a1faa0916d4036c5a3e6b4a5ca00b68b75c927ed2281ef6a00af95a84a46a026072f707a38d8bc2e61b51adf27ed24ad4679283a3dd941aa16ba934d412af7c7a5bc36660408d1f23578000491e28f7c3b6cc30d5ab2d0f9226d74b700a4827e6942fe5076d45000eac9d7c2218cee53780f248b878ad8896c08b0bb215d58542ece697ca9d782dcd34c20062979a0d9d7b11cff390243574b7baa6482f069022619e142dad01b6ccdaa8236d2201a3a0476945024004339cf1ee39317852537ae1c2b5fcc0a56d050f5f4f7c3c680fdc71709ba7bd19020c06ec2d9e4cfee3ff30845b06bc55825096fdebf11edfdee6ca2f19c324bddc63fd56f30d9f2cecb165fb21f6189c6faeb52bbb47559cf09032439d30f2f848dbb4f70aa9a0129fe4f98be41c078a971e31727973b6da3f8051c0cca9 0xf11281acc820e0fda171bc12027a31d7928b8b77957598070f18fad24141a5996265a36080b93920148879788888889c6883d24a17881e1e622226206c185)
(.cut 0xfe0bf7f060c182fe0bf
(.win [0x155fb6695f9c7edfb08967116,0x15eaeeb5a41029b4604b85944,0x43af1a9f5ce26528748126a1,0x295d2203fe0dc6912f40dc9,0x3a66b2a40201e780383007a3,0x20a50f0586c2b130b8447916,0xc135025a4c6a9d461a00faa] 0x144b4cd883363fd6890a570abbfa67e82449d0abec7997851ef3ac3ad5ef7e7e2f57958b738f03a56b3bad2d1534b05046891ac4882cd6f663fc9a8acb95a181992a6be00ee5321dfd8e11fce80076f97690c7b661a447a580c1de09854403548d9ffdfb372f21c28b463e67c2a6693ee450c845f61ac270dd4414efc7b24aae12f04d32715c638423baf32e605ca2781e77061afb51cddab6f1c92961a065444caf4034dc869e991f85f568e74c966e4d77cecfabfab020cf66cf504506c852d0e8fcca84235fabe21158fbc179085ffa26b96aa2f7d5f90872aec346e9236fc37e9545f209ce6e1c85cdbe2092e02afb7640d6d278c17f512bab9e351ef31bb8e7803317969ef418361bf7074f1537727ba46a4c02a45eec5ba686ff52566e1fb4d61ddf4b291c5fd3c35629702e8d9209d2e82f2898eb33468eb8f5a6ffffdf654fcd5424ab413aadc39fdbdf52a2e54ef32fedc22e2704103717fad9b5a06d74d6ca4ae951b750d3c2a469a86f92bd734d0b5777717f4f0d58a5c0b9c101b6773fad6bc0179e139ad25e54725c1999f0452cde744129945f2bcb01d7eca93f5f4b64a91ca80213e086aed3f438f1c4da0ec95ba148b1abce0e092071eccdfa172f60626118b6 0x2e1cf2ff743d1f10b5fb6fc9e69c9de148412e4f4382532a5787e17e082086082084378b0ef27107193d408608608207e07e0818f4ece37bb9face2307e17e0820820820865b7d5de9e3a3f1c3287e07e18208208608094285)
(.win [260611928342,260546517316] 0x1bc2a38793e8b22b3d7f74e96634619bd4f6f429015e04e8bd1c2b3784f71970052090342c 0x1c842aac965941c101)))
(.win [4152099035484,47565770214,28364244897] 0x16f5313414b4203fb8a2acf70485246f7a8e9d222274467aa858cba9697f1f6fc3c41bf9421795d55a3b5b9e79f18120bc356e0a12e2bbb0758f5b83330b7fc79a7820a87e4ed7ed1561f804566b87975cbe2727ce948889d021720e5d849f9141a10fdb26e2814ce0108769b920714002504a2c911facc099e5969103f0a88c41512c49a81184c6a4b144ac93e7e15af801704494ee5c52906606828f4 0x5177d6cf611b3e340c201)) (by decide +kernel)
theorem c46 : Covers upper s46 := join upper s46 0xfdfbf7efe0bf82fe0c1 (by decide +kernel) c47 c50
def s57 := rsplit s45 0xfdfbf7f060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c57 : Covers upper s57 := Rapid.close upper s57 (.win [0x6b2eaa93967116,0x6b2eaa8ffd5944,0xf9dd73b4d26a1,0xda07e690807a3,560032976605091] 0x7e83aef835e38b52e62a572729d7d789eb0e3ac7214864d372718f7e7003c022ab886026b8db15f55404bfccb74832f1b75a4557fcc07fd4077c974130373b024b3578991be8ea8e2f09be2fbd440eecce43d78b265a1d810f1e882b5e50665f5f55fa1f1df27bb7c9880fc478cc650bfaef5d2dab9604b8ebc6939d8f89d49d911db209370850971a2f00c6dd0d325f484e3463190440ba40e760a6c1516cf4900c0d08af00c07af9026901beb04d2037dca5cf4a24168fc028051106c99 0x2d6cb1b41daaabcc631bd267aae840082) (by decide +kernel)
theorem c45 : Covers upper s45 := join upper s45 0xfdfbf7f060bf82fe0c1 (by decide +kernel) c46 c57
def s58 := rsplit s44 0xfdfbf7efe0c182fe0c1
def s59 := lsplit s58 0xfe0bf83060bf82fe0bf
def s60 := lsplit s59 0xfdfbf83060bf8305fbf
def s61 := lsplit s60 0xfdfbf7f060bf82fe0c1
def s62 := lsplit s61 0xfe0bf7f060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c62 : Covers upper s62 := Rapid.close upper s62 (.win [0xc75aaae7116,0xc82a4f15944,1395059861153,1506734180259,55908989206,111626430120] 0x544475d0160d944c53bfd5729fa461aa206cbb3562df78643a0b2ae0f2df1ea9d22dbec29969b46556190557b06c725e0655c85cdea830623832e7bd2aa1efd6ff1d03d6ac7f9a501a4f562feb1c83f1051fb70803906a81b9fdc456471a502d9f3a0720e0870b84870 0xe423faa999dba23b555737e3c67aae82a083) (by decide +kernel)
def s63 := rsplit s61 0xfe0bf7f060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c63 : Covers upper s63 := Rapid.close upper s63 (.cut 0xfdfc182fdfc17f05fc1
(.cut 0xfe0c183060c17efdfbf
(.win [0x1ff4532fa9f9b12fc83789973327bc,0x3c718e7f276daa039049f749773c,0x176a534954009bcf241bcd82747116,0x17728b424555116d2cf20a78835944,0xf50847acf629e313f6549910dc9,0xdd855f730ab4485b06081b3207a3,0x1fa6d473ed9d159ba15851fd7916,0x1d5d0054dd73ae44c1429973d07ec,0x14ef87d7dbe689f5dfd1aff37941,0xb4ef9e40719f4204e103fcd227a1,0x1924a5ee391d0ada165f223227a8] 0x1528ad2809477af0abbcb6431f383f5f83fed99136a50f4fa38a83432d2e6fb7c9d32112d8da7f95209752504baad5e74d4932b4dfd82d145d094022e9909186bbe02349ff281b688ea3912f03f393b06069f1435ed8851cb55a3da9356a9bbe3124f46bda24455e633c94f9809c0052450100dcd03fc1669384ff1f00c37f2498312889aaa7a9cb75ca6ae9a6241d3e920566fce33bf999e75f82977a0fe4ef9c6b0a61990c4640eb96ee42faee8b7c54a8988075f8227a5d2cf58ee6eac6dee4ac053bf724d550f1e55373593cc6cba7f4468d413bf9649bb25be7c58f79605f3a50814c3d3e49a6e795773139685cb7ef1b9eec843a276b387202836140e67c69d48ec05a8259d8ed879d30ee5609a0b8c8a7bacd6c2ddd6b56fc78ed370ae2ce8dcd389a63778c4e054fbe15c1cfb0968f83a29df300137fd91ddea1c3a85c9ca96f15917c3bac017eaa0f5fb920efeaac2b46258ca8adf25c503eebe87fbfabc21471d7455ead5a3e5fe260af881e3f531c7993eddae05f85d94721926730dbb7be382033f43de90d2597544b1139971af16f035ada152ed8feb196f817b5f0bbf8224ab37bdef67b81b5ab5ddcc91090cf0d343f5f1980d547c75caad3546a9facdb10838f27c246272d27f01c411534690058274d6fad811aed352699ae923d619600b6d3e7822f903486823c1b8630bfff9e2ff155f3cb72340685b4847154823d40111001c7b935d36afea9e004e4f52121f1cf22444ac8700e9c5db76084b573732e7260c712036417b22e2f9f534245d9e7b4235688a2f2ee06ce6bd4034d528002425b58b58038bac84dde76294d26e3052d65bc5be77f380b72afcba9ea9b8ed643f28630150cb 0x3a230c8639ab0f33a482982c01bb7d59c3e7ddc01781d8b19c2c49ae729fa084fe1408101fc07d02080a99565829e27cf06ddb36101f408101fc08105fc25d383e6c621e245370efc6a1fc17f020408102040834e56d7d492ee56366a44ff03f80fe0c081020418100bc305)
(.win [0x21a3b58b9448747116,0x2176650b632a035944,0x4a073af78d10de6,0x21d40bdbd6110dc9,0x129544e2b9f3207a3,0x79a877aaf390eaa,0xff45f7030f37941,0x11239b962895227a1,0x3a950089273227a8] 0xa7a27be31698b5960f9ca056577a606ee19cd613373d3164b63b84bd51eee6d63a29136c645bcd7486de9ad25f67e2261fed5925fb2779ab212b50c9a349385f54d173e150a6d10b30f344251078f7691e32243846fdbaafd84293d8fe177fc0b394d52b20cbc3b9b5f7ad75d0f2935f90d29b14c45f003a7e488d9f941f76c9de1fc21f43a70063f63752cdea928ce354541fc04238aac3bf2c8aafacba55ae41e2d328a361ca40b8c583f33ac8a4a6ff979635efe4e8e366c9fa4a09606aece7d26e03056fceff72d637ca8fba74b79e994b8207bcf5a5a54285e4955672b83ae6a9729301e91e9c59099e5204fa0416963af5e1e2a632b60419b017431f7a46519bc06ab4a8c31c082a052f005542eae5d842400e3f6ac27014e9e9e9451809cb1 0x77b1a4cda67a48e29406147ced8288a48e4af00596f394ea11c95cb1d836879dfcea1d724924be356f0b81a138ec925905c105))
(.cut 0xfe0c183060c17efdfbf
(.win [0x66c059e5b9268bf47116,0x680a4ff4077064035944,0x34e04913fc67910dc9,0x14f331fc75a582734,0x5254e667fea25b207a3,0x2376bcc51d30ed7913,0x16bd8eeadd7897d7916,0xef2baa863de1973d07ec,0xbdb09678e3747136,0x5f288c229585a5227a1,0x109a3ce37eb623227a8] 0x17fb65511d5518b82000fb1419c6813dffd976383a9ae1319bf7f261ca1513e8e3a9a3745728d16df813f0addc36cfe04652192f552f64b9e46aaacd5c34356087118a1e29671ce05c8a52c3eb9b0938283117a64d2fcd8550ed4aa652ca4ad573523ac076d96960b05c84fabbf85da1d95a8f890acfaa07471e29b5063f9c7c2bedf8d94fa2e017374cf621ecc84f0a5b25861d287d22b055263b1213caf44b6a947d98a24a8fdb6f13760a049869c5886c0f673a786003ef272b0100c7bd25f7bdaa79e4001d7a79ad2120ec4404dc8c1f9286d18491894ac617f240000800c4d7627e0e0052c11c622cc7c0c0018c9021c86878980047e21e580de70d01ccbcb38d5493e36000feb53f3b0c0c253ea1971427a4034dfeb9e8e7d27b50011b5b63c407de2ae41de801a9c48280052b84002e3a4a26c5a7260716425ed7564ee6c5a148fcbadc30c01274313ba41b73c0faa23081a6db3b568e3471d0a8b5 0x5df635403ba408d01fbf8305fbd83000163abc6489e622c08b020417f01ec17400006019b27450e64b9ef161be96e21b902764b95bad3187d09f408102140830200090830896f584407d020407f020417f080000d667f2d1c1ec578fde4380f9fc486e1dc76aa909ba8fe0bf81020408102041000017d2a933c07f0a0427f020407f0a051fdec9590514c3f80fe0c08102041810070309)
(.win [0xe0b9604c63f47116,0xe4137b57e8035944,0x731da45b910dc9,0xa3d9a4235b207a3,0x4cbe6d90ed7913,0x3a6d9791f7d7916,0x2b2af3b71973d07ec,0xd277539e15227a1,0x241f554923227a8] 0xa2b096b21c0a7aa247adfd9a1d4a5de27dbf4c5004fa21ba8d1b7db49ce3f602af65c9130d95f7c85c4062ecd4eba84da2c6f79db12b420a8a0fbe68fa19c011a84911b001055bf6f26b886eba65d9e70f7443fb0f6a57753ec066d4c040336bc2af705b9621057b0b0f34e6bf2fe4c85883baccc1acfdfbe9ab0c21abe0ebd6618295cc2c172af8b0d14403d8a0685994f939383e2596715365fb303b829859ef286445856d6a7e184c69567bca191b550e5789edc948b80eaee205e147158987d 0x25814cd04743bccbacc0041f57b983636225e16480cd53e0580d4d111513100134e363388688878897a78ac0cd1c03cbc4444444d8841be55e1e1e6222262052186))) (by decide +kernel)
theorem c61 : Covers upper s61 := join upper s61 0xfe0bf7f060c182fe0bf (by decide +kernel) c62 c63
def s70 := rsplit s60 0xfdfbf7f060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c70 : Covers upper s70 := Rapid.close upper s70 (.win [0xa1cc45f2b7116,0xa2d31a0b75944,403158516180641,0xe1486a00dc9,415737080580003,18061541668883,30640058345128] 0x4aea0356458045cbdbd615333ee886c709c03483e273ec2d6a2cd1760093ebc7a5523f3be1ea90f5ca0d5772026a4e6c4deea4d0bc831acbe481405c8f5075d8e4c9cea820a41586d1af1139443d3f2a9129635ed927067e3606cb8b5bab3577ed601e69a31a9747d1804f7bc5e5e8600aadefc3a817c409e0b7e8ec4e334b2a19a3a7f38188001042c419c074bf29562ffea0100a3f9004028ff181ebe4f8900bc33e346aeeff8a01d681e2870f86498 0xc07b026b6e7779bc42bb5557234b7a767aae83a083) (by decide +kernel)
theorem c60 : Covers upper s60 := join upper s60 0xfdfbf7f060bf82fe0c1 (by decide +kernel) c61 c70
def s71 := rsplit s59 0xfdfbf83060bf8305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c71 : Covers upper s71 := Rapid.close upper s71 (.win [365140472086,340978456900,83344895138140,147111872969,29799288265,71740811249596,241427613601,727656266003,282178949027] 0x14acf21e52c42d587f2b4453831d38e62b16dbf006cb40fce04e378d5fc9c3714b316d07775445b886ecb195e6abfe1df26ca61537f5ca3c8b8a4b45530380c27f7907f25b7ff9a610e145662b96c0a95461a356fa3a3b7331f627b8b848a82ee3e58b4d4762a6f5aa5e03928e5c40b18995002510032631434ca190d8417ed0c5472082737c068db8916050041d20054b4701d28019093c43f6084ce44052e485200d1060983cd4 0x4a1491865e8656e592984a6e475e7608e375d8c35a631ed607689b28caa9e82086281e7608617c18284) (by decide +kernel)
theorem c59 : Covers upper s59 := join upper s59 0xfdfbf83060bf8305fbf (by decide +kernel) c60 c71
def s72 := rsplit s58 0xfe0bf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c72 : Covers upper s72 := Rapid.close upper s72 (.cut 0xfe0bf83060c17efe0c1
(.win [90506977702684,462251192598,2482730588484,739406276153,165200275252,97424715679676,1214661330849,400534300468,356279674681] 0x12748d9c151e0c6aadbdba4ca4218048d16037daf15884d8ef04fd40a28cb9a4000baeceba5feac9830cf0694b60ba5fac3d242a5ce45d259822b36bab46665ca496a0cb1590067f455065d73b3c950cab6dd8b5bf150a2f443c670199e4c2b9901a1be852f7297e12a0b012c17499139e55254a3391ae474a707da45f9ff2ba7742444c47ebd3008dc40381f2449e04d30f146f65093bb446a1f51c7348236ce1479c80615f46409840d8 0x5cd262cb7f01dab74ee5c200326fc1a9789127c42edf5ecc33e85020c07efe040810020303)
(.cut 0xfe0bf7f060c182fe0bf
(.win [0x27b613f8dcc7116,0x27de67736ab5944,9347753754240673,7767681858668451,0x748e56e860ea3,341745848973587,0x3bc089b2a7916,0x66a99585df227ac] 0x3b9bcda61a28b4593a6194a1e8081ccf3ea1a2ad0c976e5b48cedfb4e6ed110aea6fdf66a3c707dab2be5f45e6a569896f0137561a9bad401d7037d1c112601562de99f6e193fdd43325b8d51c3e4dde2ec8f9f6c417749d799efee7be10b700ecacac1ff63b779bfdb923d8b58ef923a11bb5295bf4f54852ccac670520c968548a426602c8adcca3d304ce298920bbdbf99a8787c77ad8cfd326e56546a8b38cf33ac3f9b7276922d41287c81 0x164df6d1645f18420f8420f00e18a4822f8b5d18ba31780886cce08aa2527d6537cc0192d17c8c62a842307422cbd51b4846117c20f83e105209d0d81f17c210842108d88a95370f83e308421184044207)
(.win [3411570966,3321059652] 0x487d9c616c363e3f26335b6a684c25d377058181c 0x64679c8e38c10101))) (by decide +kernel)
theorem c58 : Covers upper s58 := join upper s58 0xfe0bf83060bf82fe0bf (by decide +kernel) c59 c72
theorem c44 : Covers upper s44 := join upper s44 0xfdfbf7efe0c182fe0c1 (by decide +kernel) c45 c58
def s77 := rsplit s43 0xfe0c18305fc17f05fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c77 : Covers upper s77 := Rapid.close upper s77 (.win [0xbe9c64f595c,0xbea0f33715c] 0x1489f5a7bf6e52d35fec8dd5c69d698cf4a34678e41a9f09bade69788b477641fa6c20e0c9fca288d2e7ac772e0a0496a2bc9d884001e4be53c735f582cbfeb72d570fff35c971e2929aedb4f619db13a115c7489b8d00635d2be02ab010e41efad04482011c488395dc69704c68141fa0133ad714b004a734e1e15d37ccf83e27015104169010b48188e60e44d4c250080c2ce062f90120982847b80487a81c3ac38707830ec 0) (by decide +kernel)
theorem c43 : Covers upper s43 := join upper s43 0xfe0c18305fc17f05fc1 (by decide +kernel) c44 c77
def s78 := rsplit s42 0xfdfc182fdfbf8305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c78 : Covers upper s78 := Rapid.close upper s78 (.win [119040995606,26317314372,13954603329,1869375033,1221011252,0xd5a93e607bc,0xfa953607bc,126873569185,2478988609,4234508563,3541743724348] 0x5925277d04b101c585e5f414cd251d8bd3ec8eda62192c9ab271b67d5633ac2981f5ae41e15d59b3d6b8a0254d7c3ed29826701e3d07412143e8fcd31d20874a3bc0becb7fd7d883b612b98ac2f7b2180f6e746ca52912b20c912a44c7f98e8524e6349c69468a975649e18840c4206bb61a059020b283176c6881760eccf04648803eb428266a06708030c8 0x12ceb2f371ef4bebbc046208208227df7e186183f8fc0fc30410410c10056481f82181f89f89e801e284) (by decide +kernel)
theorem c42 : Covers upper s42 := join upper s42 0xfdfc182fdfbf8305fbf (by decide +kernel) c43 c78
theorem c40 : Covers upper s40 := join upper s40 0xfdfbf83060c182fe0bf (by decide +kernel) c41 c42
def s79 := rsplit s39 0xfe0bf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c79 : Covers upper s79 := Rapid.close upper s79 (.win [1529239066972,1710522107836,4278954756028,1615674760524] 0x7b296c9c798e313fe8c0e9a3712f0cd89421ebdac6e7175f2ed988ffd52977034e134afc895355afa9f8a6973719086cd9477573ffde03a926788b39a0d07c7d1336b55c32daa33a211aae957df982391dbf6fabaf5eb708b1a77b85394a172de7ff825b7312ce63793c716450b775b52b44455d92bd0a803e02a9e2f84886331269c6ca55f90406024ec 0xdac72c79e5012101) (by decide +kernel)
theorem c39 : Covers upper s39 := join upper s39 0xfe0bf7efe0bf82fe0c1 (by decide +kernel) c40 c79
theorem c37 : Covers upper s37 := join upper s37 0xfdfbf82fe0c182fe0bf (by decide +kernel) c38 c39
theorem c35 : Covers upper s35 := join upper s35 0xfdfbf83060bf82fe0bf (by decide +kernel) c36 c37
def s80 := rsplit s34 0xfdfbf7efe0bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c80 : Covers upper s80 := Rapid.close upper s80 (.win [0x18ce1fdd0481d60fec,0xa3a9bb03c8a0ce6,0xb2d04628693e7116,0x895904dd90505944,0xb060a63a46526a1,0x22aa1a547fe5941,0x13dda619f001cf07bc,0x3b5114cb2314c7fb9e182b529bf44687a1,0x377a2d2b5bbad51d01e8dc0640fb07841] 0xdf952c6dd07475cca1891e6c6a0a44be71bd62c9f086199d92aa013676f1a80ce77ea77afb3c60b4109a3f1a4ef7f6cf570601983068ddc4d3e94dfb3616a8c149e58133312fb8764283b5628091d9d06d5764e7580cf65599efd2f2da3021df54e74561eee10d9147c93bd880f4256b1cde6331473b0fb1aa668813c3fee60420bce35c9a18bb4862d7fb6dde3d8858f9f19465529d8fceb7a275e5eabca87f42ef6dc1e962a40f68ace67d9ca89480d67242798d432c94f24da1af681b1204a079ce841393408cdb0f663df1d6c234fc91964a7925d8839f2f8bc2eca4336fc34150d26193ebcc06930c9f5e11ae4acdca320af515099fcc516098a9 0x25cbf174b5267aae854081) (by decide +kernel)
theorem c34 : Covers upper s34 := join upper s34 0xfdfbf7efe0bf83060bf (by decide +kernel) c35 c80
def s81 := rsplit s33 0xfdfbf7f060c182fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c81 : Covers upper s81 := Rapid.close upper s81 (.win [8065322279727382,8633610024868164,0x5da5f10f026a1,0x3fd3dbb5d4c595c,282863585922534,0x2f4589107a958cc,0x5da5f0f4d584a] 0x32d126fbd8d40bacf075d9fb3ff26323a62611f05808caf1761c18674d328dd70f473ab26ddca8a23b69cd9f5c24aafcde87713a96ff53007460385fc1bca27fe23e6265fc90dde2e389cc4cc147eba888b93c0be7636f46bc56eba68f998a59c56697cf0aee4acbf056f4f50fe4a1fc0ed6823b8028a79a38271fa9438443f40e98a0c70d2f0e79bbe881e00b41512e7056be8ad2020f7f0d5181419fc11e9ff7dc23f1e556c80709c80160c12064a3302357bbf71cdc8830520610870a1 0x6b9af5ae67aae83e081) (by decide +kernel)
theorem c33 : Covers upper s33 := join upper s33 0xfdfbf7f060c182fe0c1 (by decide +kernel) c34 c81
theorem c31 : Covers upper s31 := join upper s31 0xfe0bf7f060c17efe0c1 (by decide +kernel) c32 c33
def s82 := rsplit s30 0xfe0bf83060bf7f05fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c82 : Covers upper s82 := Rapid.close upper s82 (.win [0xfd490950fec,6754114152380,432438341910,6066919509740,14491539780,159189706401,391968414017,19949227494,53917845961] 0x8d18026582d66fb2e731a64ac3fd74541b6d694b4bd07952e356da60326e55aab8674610660d0fe3c2abcc80a2b65a3791e384b9dcd74e9f9b72340be991ef4065ce1b48806a3890a7bb4f0931c159b6a2fe5731c0966d530b426b029510908aa030230a61e06fd541bf977081756844fae56330372ec055559835968c13fe46409834b0 0xd3f067aae820081) (by decide +kernel)
theorem c30 : Covers upper s30 := join upper s30 0xfe0bf83060bf7f05fc1 (by decide +kernel) c31 c82
theorem c24 : Covers upper s24 := join upper s24 0xfdfbf8305fc183060bf (by decide +kernel) c25 c30
theorem c12 : Covers upper s12 := join upper s12 0xfe0bf7f060bf82fe0bf (by decide +kernel) c13 c24
def s83 := rsplit s11 0xfe0bf7f060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c83 : Covers upper s83 := Rapid.close upper s83 (.win [0x64a759d021a7bc,0x20e295fd021a7bc,2672400103772,3239775462,8268837142,0xa5c1414594c] 0x6fcb205575a924e69cd2c948d9df57851c910745edf8dea8827be16fbe7b7d239db5df0280ab2c1fa2f31451dab6361a6a943a9844a9ae68374f74b38736d6e3a367c488f4c1e0c94f6896fe9409d6b53d499f7909059f1ca26a56565a0ab063e046db7c9094ce95e21cfe8443322c5ec7e91d2b020c998720fa2129b7f2a6408e2611c66307828d8 0x3fa38ec925928ac72c79e5016102) (by decide +kernel)
theorem c11 : Covers upper s11 := join upper s11 0xfe0bf7f060bf82fe0c1 (by decide +kernel) c12 c83
def s84 := rsplit s10 0xfdfc182fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c84 : Covers upper s84 := Rapid.close upper s84 (.cut 0xfdfbf7f060c182fe0c1
(.win [1450209558,342895584828,8616364083132,4643536308156] 0x121d94cce8cd90aab19f16e3e7506d6581dcaaf5991b9f86ae62fc6e1340f7dcb10fdb7376f33db7ee6d40944de67e8ed3a7f7c79dfa12ed7365abc0ce4baed4954a6d628483a5069af48d12de502eb3a0f3a5a57a948e675d07f2dcad04a02d020681c0d0b1d5030ad02041104b81010402bc8c6560865dc0d0209057a370b140660782ccc 0)
(.win [0xa749325795c,43437473166108,26722584716860,0x8e8eaa29af07ba,0x312c69d021d84a] 0x1d74f9a7ebc040e5077420dbc00192f64e1a66033349ff6bb54baae4df28268ec6ac3f6bb225e0ba57d107bf4d402039c087a4a890b8a6994f710bcea68f227e113f1cdaa67158cb7990b51c766304a3dccb8ed758876f7a5db75db156f5b1a7d9a3851c5c5139d92ba3b08bbc09b9726f1f834ff9cf51753ef46bce81d883d61b51a420155668e983eb0aad8080862313da441a6500eec02536e09393bba50983cd0 0)) (by decide +kernel)
theorem c10 : Covers upper s10 := join upper s10 0xfdfc182fdfc18305fbf (by decide +kernel) c11 c84
def s87 := rsplit s9 0xfdfbf83060bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c87 : Covers upper s87 := Rapid.close upper s87 (.win [0x74006f5021a7bc,4031191480668,2203810230556,23027150713116] 0x2e1d38bc95a4a556a60913849e15a839aec80543e9bcf87ac2455d6a61fe1d1ee94be685e854ec1b1f18818cb2eeb805e1e5490df666596eedd8cb1bf4e3571538fd5d7ca0575d435ffa85cf700981248fdc53d646aedf5dba0c6f9bfbf53c636b0695a02d477602c0b1895350073773e3bf87c3f0c76a591575d0ba47944cb0a209d00278808ec69765118b0178c7036a02507828ec 0x1e3c72c79e5014101) (by decide +kernel)
theorem c9 : Covers upper s9 := join upper s9 0xfdfbf83060bf83060bf (by decide +kernel) c10 c87
theorem verified : Covers upper base := join upper base 0xfdfbf8305fbf83060bf (by decide +kernel) c2 c9
end VPrice.Cert1

namespace VPrice.Cert2
def base : State := (32,0x1060bf8302040810204082f60c18305ec18305fbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
def s2 := lsplit base 0xfe0c17efe0c17efdfc1
def s3 := lsplit s2 0xfdfbf7f060c182fe0c1
def s4 := lsplit s3 0xfdfbf7f060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c4 : Covers upper s4 := Rapid.close upper s4 (.win [3348579627804,6828031619868,3658987483932,2739935381436,0x6c366702186a5] 0x5a0d96b83203fa50a422e68c9bbf8e87439bcf2bcc6f917f674a7560114e53ab5d55795be58326f57a736efce7ef5bc16e42c9d28f8b8156da7148862bcbd77f023a9bb3bc171e3bec50ef64c89aaa74f4e9285fb40af2bd4b318edcac9e8c25808b7ad29faeb5fdb28ba9e75fc37ecb08aac026d74e3dc9a8f2d2015bc69a3485e4adc4d7f846082c54c9c3e6854830782ce8 0x3bb23b2c72c40cadbce59012102) (by decide +kernel)
def s5 := rsplit s3 0xfdfbf7f060c182fe0bf
def s6 := lsplit s5 0xfe0bf7efe0c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c6 : Covers upper s6 := Rapid.close upper s6 (.win [342915024828,978587158460,364580717044245] 0x17819ee072239d00588d3a0b7880a3e00098e07f8abb69e8282ec1ceb7cca7ed907746d310b17ec4f878f35aa5420d36d9b05ebb90ca355403e324cd70aca3c9d1309fdc1f5aada56ab1be684aa5240581890 0) (by decide +kernel)
def s7 := rsplit s5 0xfe0bf7efe0c17efdfc1
def s8 := lsplit s7 0xfdfbf7f060c183060bf
def s9 := lsplit s8 0xfe0c17efdfc17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c9 : Covers upper s9 := Rapid.close upper s9 (.win [0x3da4dd021911a] 0x7d8b9b0de321ea7ad5bf5e758a96f423d70fd2100b1d4998fc4d6b130895ed0fd5c2c6c0b5645a588cb7d01f53c948661a768b86e674125ee7a87c1af05030f2a285f6aec30799abd8cbd114a90faf92fbcfa4a113cd2010815b81004310a10e290269e877cfc2ac0614ae312606824b4 0) (by decide +kernel)
def s10 := rsplit s8 0xfe0c17efdfc17efdfc1
def s11 := lsplit s10 0xfdfc17f05fbf7f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c11 : Covers upper s11 := Rapid.close upper s11 (.win [2260523091900] 0x8bda9fd89f1047a86a0f17a9ee8086959fa567e2c8e6789b1211dc68ea1a4c45d4a473d4c7fde6a1281a839619457fe3aa42803c53e9008074d38da268e9ca01687a8dbc9c5cf8d3b7596622649ddd12f5e5e043b143a1437083d84350880181820e59b0a06b8179522b94310011344ac4016050c0649a0e2d602e60c606020e8 0x3e4adbce5900e101) (by decide +kernel)
def s12 := rsplit s10 0xfdfc17f05fbf7f05fbf
def s13 := lsplit s12 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c13 : Covers upper s13 := Rapid.close upper s13 (.cut 0xfdfc182fdfc18305fbf
(.win [72183771706140,49285866522556,2198624405409,1238872957721,93211359251,1428465856790,60582815285,78136538044876,34313376111052,0x9b8ea6f819cc] 0x5396b83cb4b48799f3e1d2eb65b0290b467783ce012b5f84cbe4ec061f5b78e14aa40d2766dd028faaeea8ba65d9afcc1cb0f30bcf5ee276371ee96f023df8782423e3166419d7881ed620796cdd038f5d6e8fd9b3dffaf65c546c0066313e1f971860896200101f0bdd466215b2bd8e44e9230d3fd945ce95915cbc4e46ff1db64700e45a16b12b2a0f0bf409840ac 0x60084d16f83ed0a3a528507ca0f845d17454924f946107bdd08c4cad517c5f17c60f8407f74f8be1083e4f8c0979d1a362e939b08c40e1107b9ee9463084042cd07c230845f17c0b605183e0f8c210840a7ad17420f7c63084068a90845f17c2108c01b7cf846107c22f8c0070908bdef93e118402220d)
(.win [0x94bbcd2331c,0xc7ee972331c,6253710553884,129946552252,0xa74429107bc,99922085793,36564662291,1392685819708,0x975a014663c,8330293175868] 0x108f464b715f82fbf2ce44757f2d9cace96a24b33ee1e4ccf40bb7014b6491d2f65a41c47eb6d68cfa782bcbaa4bc1fe7cad9cd42a13173036e4e91ce49ff7e200eba83b228d52bcb0a49ffe5971dce0263ff0192d7f5e8dbbadcedf2a9363241ac338dc7e243a822bcfc79e23db82ce4a5fee349bc4a6a7a0a0d622243149440eee04ebde407830cc 0xb727165a9962645db0eced5331116be878988979781c64b443bccc442bb2225e5e222601a185)) (by decide +kernel)
def s16 := rsplit s12 0xfe0bf7f060c17efe0c1
def s17 := lsplit s16 0xfdfbf7f060c18305fbf
def s18 := lsplit s17 0xfdfbf8305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c18 : Covers upper s18 := Rapid.close upper s18 (.win [583246284732,1014957985,9078747584716,3357140736204,0x3c834102185c6,17697802115,583166856652,3353556028876] 0x95a1e15ade351f588b91507aa1271e2213778f080cabb614edfd525c1e89cbd4f29a0d972d6b81f860cd84ae4e3a461ed66fc8a598a3f1455d8fb273b9d3681a34186eb957ad427dd1b5f7e4ca862096020e460648352951e80f1a8ab1db3d6118766ad540ac8a844cbd07ed0f9f8c99d38fc692114a406828cc 0x10978688a6a6989bbcd16e23761a99e6269de240e183) (by decide +kernel)
def s19 := rsplit s17 0xfdfbf8305fc18305fbf
def s20 := lsplit s19 0xfe0bf7f060bf82fe0c1
def s21 := lsplit s20 0xfdfc18305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c21 : Covers upper s21 := Rapid.close upper s21 (.cut 0xfdfbf8305fc183060bf
(.win [37766815221692,44442716065,13060147107,26698131257,21657486790,90717685635,18046023734,161977667017,6101863874,2809593073132] 0x3158fe5de2385eb3c1a3f6a22e249575e2e921069d039d5bb90c151773c2bc2669026b38c8334c0c029e84f928ff454952b7f123962662e105103cc82164ec2c8ccf06a0d212042f7ab95fc67ebd2625badff6220cb7dbf2d6f45f99fbb34e214ba65b9b2d0619e76a9a14c50d7c61ead222af76ae7c17f1795b48257f39493f67b2b291134a408030c4 0x9b2e21e1a6622039510f6f2f8ce80eca9968887789b2a44bc453c3cb8c0261e1e6222201a185)
(.cut 0xfdfc18305fbf82fdfc1
(.win [0x30f627bc29a858b07a1,0xf37504afd9e51707a3,0xb50b03dacb99977813,0x7dcdae40091e422734,0xe8a85d868299522739,0x1b2ec96a51334b5844,0x32c285cd7add407844,0x255c8254f3035d75944,0x162e7a49f8baa197036,0x5229f7529e65250dc9,0xac55b8bc3732d26239,0x1887bbebb512ae70de6] 0xe15533bc3ad06c441072e00afa9d4a37d177b8ee57156c78b22604a456c69f43a2bfdd7d1f4df5f08e1a2d04d6484ed5862fdeadd60bd27fc466f6b087a883ef38b8683cd1f0c15dded7c0871df84b74400a56ff2a5e7b22eea51650b28f4e01fa94e36d52b310d97b8119f97ec4b47dd2bf31adba89c0d052cea4cb5f91aac6112e80c6cffb49578addebaab86a756665d5eec5216f3f4a307db9cdca1c6433868539cb2ff6c83319db1b02328b217f81abecc49f436ac0bd734c060973ac4e9eff3ae06ef9f41dba806134b375908cb829d1c445d854a99a71cdbcba4687c2b1a0bf5623d25f842d1d044c63ab53a039f9391c5d13934795a68203cfe143ab5753080f79c5fc9dfddb17ffcd00e2eed960bf281631b7df40017120b4b18b47b8359717825b67e27a4e69631a0c9a34ac204b2a5fb8b74be15d2c28e177c0e086060e87bb3adf4a61a8c0b5 0x1853ca96346589a96cd2b70e3268c28d09235ac71e127b02745c8659c76bac60103)
(.cut 0xfdfc18305fbf8305fbf
(.win [0x61b4109bf402ec07a1,0x8a916355a8964c07a3,0x2a432b3a4330867813,0x31fe0280228d472739,0x19a1a1561dc0c67836,0x6bd46a94549ea45944,0x165805066c20c67036,0x4e338062cfb6020dc9,0x615294ccddc4c06239,0x72ba417bd30c06339,0x7f373e0c62f1a4759cc] 0x1d18590046723acf3ebdbd4e8a3749251ce9912d1963f9776f8fa5dd964a461504008549d5fdffdd33f741ee7588c937be5361dfde152dd7a5510c0ea928d7a3931e0aef94e7a257ce2ca46e84eff8e062f463759e94a724d743762bc399c57f8404cb2cf0e9c872fbb9ac7eea0b44b78248c66d274a09ca6251706b6a070365023461dd2a865ec728cb9c1b280602492cfcd33fb860caeb9c8e9154f9be3daa7f8bb5b974700c0eea60d2ebe22c12102db3e96d3f83efbd63b60328bc739aa3fb468efd2761ea69811525c94b0fc4a8bad137a58b8a2b5f69d7d9b62d872bd5bf65b03ef7687d269e50bea23d2d6d35b0aff81e4bc92917c4e22f4275dddaede95338b2817505120c15fc799b91bd0b1c9b723b324651d74c120b7f2d801372482dfcb6004dee3cba073df5871028e5ef8e0185c293c6650142f9f4e6190b8b5 0x2930bcbb9d90e3aeaae418dbe71fcff8575c924ad96a0c61b77512c95c91df74033e5b9a4492476c7062104)
(.win [0xf1dc01480173eec07a1,0x96effebc2ea8a4c07a3,0x868086ca0658e867813,0x2aa3b8e1f8bbf472739,0x1685510784b48a45844,0xfa84e5ea88b4c67836,0x32496ba147fc1872734,0x6f0535dd6a14ea45944,0x10155132e9fec9220dc9,0x7e26696d99960c36239,0x446539a0a7279a431dcc] 0x31720c518317a23cb71d3be3d1d71e14b081e7389e5b4c08e3fc27ad811b2af1adc9333175d57a1d7b9f249fa766320b55e3d5d20d8d3d2ee3258b80a3dde69c4c90eec4152ee11120a90e07bab3b97f91915a4525956a9432f95551ba2f4797e97f790502d4f20c2c6dc7a5d0c05518472d41b82fadd26cb42dac820eaf8c86c977b3cd037382f5f2e534cfed4cfc7f2a8e51596fd298b436eac42914b83edec183fb454fcb3caa5f2b24140978aef6329e574a40f9aff0e7967351f24e60e3cea2956ea3828f6103be87a0c37e5de9d03adcb7cc9acd28f4b8d6fdecd690d479d381e822f140f1d6b35e3f4f33375452f42819430703a3452823733f65399dd971298483e851a85d0c70459ceb627b498bc661fd33132cbf1e18c6a39a14c8543e2ab0fc122857de0a138c11d4f57ff97d9b881689c6ba0e01b0cac66997635597302c8bda3a813dc402d95b410891b882605486cd0c6f9c0bfc913f3db6e21d143daba610bc50473ec6b2036baa0532150f8aac30461c0ccc5 0x17f13a688a720c898897888799113ffb45d43b222221e661e0066f14c549fa899b9478595900cdbb2d583a2165ea5de29a46c184)))) (by decide +kernel)
def s28 := rsplit s20 0xfdfc18305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c28 : Covers upper s28 := Rapid.close upper s28 (.win [0xcf9b55071ac48a507a1,0x2634a2c5e966f5f07a3,0x40402375abf512a2739,0x9a1248da0180a8a058cc,0x3453f638c5918883858cc,0x30da6f349d8d4d97833,0x22e6fb071eaf620dc6,0x4a54be0acc6ab755944,0x4ece50d6ea5e4177036,0x34bbc4fb102b8481dcb,0x27d8d871e36ff67cd623c,0x13ce2b398f4e2165a623c] 0x2b08bf85dbc6313f6ad309dd6e2cba5bb19e9bb2ff8aebf22bab2f2d703c59425fa9c3c3d1cb4e5d7dd6d347df8285070769464fd11be133f82ab013047466ff2cd93ca6ffe76054bdaf036a020b579a227879364a5b0fca664f55df7767091f2fd7bb42a127074c5eeec2db47cdb23cc59d3710cd1892072735ecc27930ec78df28dc5de449217938378a1e8f5a259b1ac66a5280755f00d64320af51799c439a709f5b8d472fb0ae971b32761a69be8c8af74a5d67dafa73e8dda87a55f6b0e400e0bd8f1c570aad6e341d229809af510669eb272893fc5f5abc88c6f630884e5ffa25587f785e0c171b3faa6341001148f7e51eb23da35297c7b3205c778a8209c0a5f4003128633c80b27808c28ce051fdf9806e1036574359b8ef412798468b148a49845ae19117ef2996ff52d85ac6d1d85e9050be6533b1fb31de96f936c860383c45b5cfd05fbc815811efc58a9f83624c237a0d0773cf001eda349f81349dad672cccc441b0ccc1 0) (by decide +kernel)
theorem c20 : Covers upper s20 := join upper s20 0xfdfc18305fc18305fbf (by decide +kernel) c21 c28
def s29 := rsplit s19 0xfe0bf7f060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c29 : Covers upper s29 := Rapid.close upper s29 (.win [5699026694940,3443299780540,39892027297,10669327814,19551225731,17261295670,5354527152588,3242959329612,1167470909772] 0xe96d753419a0532d0d881b56841d600b6821cfacf3c274eeba79c5db6f626c65946e42cb76577aeb04d768d1f94c32c9a85ff1dd449c8100d73d252157700f3515e0d8278ead5ed47bee474f02b8a8a4ff580196a53a37656860f7bb33c32034bf9936671877337fe5f3f130f45e780ae62306828c0 0x3951591ed131b47647649012102) (by decide +kernel)
theorem c19 : Covers upper s19 := join upper s19 0xfe0bf7f060bf82fe0c1 (by decide +kernel) c20 c29
theorem c17 : Covers upper s17 := join upper s17 0xfdfbf8305fc18305fbf (by decide +kernel) c18 c19
def s30 := rsplit s16 0xfdfbf7f060c18305fbf
def s31 := lsplit s30 0xfe0bf7efe0bf82fe0c1
def s32 := lsplit s31 0xfe0c182fdfc17f060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c32 : Covers upper s32 := Rapid.close upper s32 (.cut 0xfdfbf83060c17efe0c1
(.win [3425845839777,714566563905,952631381222,2758318105369,34823698451,1244092576022,113093539908,1606999365836,746646894610,1355262351684] 0x2401b8a21ea9b141dceaf18b7bba8a0307303dd011207ef641bf5c5094fefde20b845b22a2df63e17e2f0dd28f730f3fc9867ad53d7cf1d7a46cd01ed2d889a148bb657a9627ae40034e49fa888c8e4a1292743a0ed03b7e6ec64c370b8d498225582118c997a99249f2d98e0e300be44aa78661fa228568b47b6da8888a930149dd03346827a9fab26c4c20c3a51976b1b9b948409840b8 0x13ed9625e1ded71899d16d31112d2f2368c7898877b5a70f054bc3c444bcc2767a1a621eaa19d59ad16b314f0f316cfa8798879888823114b443bccc44183d2225e5e2226022189)
(.cut 0xfe0c17f05fc17efdfc1
(.win [5972592046876,13379700641,3111680019,8393273622,12806522818,2798155794,2249152836] 0x922cacba04d5f817f6020d2d22821f210649805abc9a6b930e165fc801b71aa47014a1537dc48f48d8488fa7eb90d834874f84c97eb21c85e63809e78ec763bbfe46e4656db346c122309aaf8201ae4bee6d34bef72f2f2a8f0999f06f52b4fd245c8b1181eb656500942907a402b23ff2156c2482a454f29716714752c0c4f844406828dc 0x16b69c8a7a4c237a229e1de166992989888978789e9e25e265da2414184)
(.win [3007632508833,682892687425,894171892966,1831958553369,181712062371,1225397383446,84085049282,1630000936978,389456128538684,2293978585412] 0x66793419e7a2f84433f74ff6f6fd6223e27cf902d46b9bd74539aa864ef3b503111c11b70659f97be68f4d52f08908e6d3d02022bec4054c1de645a75f4e4910e9f6d5e2d3197fed4cbe78848145cc3085418b225498ef503242f4ce3440dfd2b9d468073d431f0f28315939360e831072bc674a26e20ab06207c2219ba5e517aee28584f47886608d2c4edca609840ac 0xd03897988797a7817141da1a26b195c522888a7877859ac71126262225e1e0208a5897877b5c603771d9a2226a9a0db50968988898a6065d2da62225a5e40416897889777a90236165ea2625e1c177469a986695a838f322d6629e1e602418c))) (by decide +kernel)
def s37 := rsplit s31 0xfe0c182fdfc17f060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c37 : Covers upper s37 := Rapid.close upper s37 (.cut 0xfdfbf7f060bf82fdfc1
(.win [0x5d77a7e2bc74522a90fec,0xbc77ddcebe88b7dd07a1,0x59891224182f27967841,0x95fb40c36791d4e34ce9,0x85ad7fb278191e7b07a3,0xad9f21bff34fd4182734,0xf11e15847654cecb38731c,0x32efc829c6e449c17812,0x4f640d8ffbf37dba5944,0x62f1f3edb79540fb48e9] 0x1de90a01d9e575ea772227a373dc38299f713067f624e6caf42d94cd1cda7cb277360d171a67d16dcb55770d95230c87f004447df1527f42274d00d39c931c8eaa87ff7cadd931dde8bc9ae09287a8d6d885e32d54488d00700f2068628a3dad4194d19deece3994e9597ab2393c48caaf99e0447a16dc2ff8d3b5c67c84d5fe6c6caff2e468c10b009cd530e159d39a41ab55d32474f94805cf51c44638e15b21eacd6dcfb15cd891101a8d6e4acc1e5fe2d21050740a115f6c5aac57f55ba84afb749ccc18b9ab5034542cbbe857ed5057f53fffa12fb7a1a87018fd50ee5643d95ed252d895e5d0231f8783e88efe63fae20fef83ffee642e32bec1b053cdce8ef5c72a03f0f85f83bb19232ea9b5fde783bb1b80f977870235c6132d46abc78783c0f45223c8726d845a31e10f6874d653c0d10d5c1c3084041d510a801b9e88b3af04eff5474404b25afa128b5edcbb5ba0afef4de9dfba79f109a47037153b5a5c569e7aea40af6e298c7ba825a2777db962f2661fea9e7f31d8dcbd 0x118ccb7e01251b446317c2107be1102b953530c6e8c22f8b62eb3ae78988673ab13fc32108c1f083a2f8c074203)
(.win [3218552194977,610521610305,99303509222,612921778969,500077120745,1642996631459,1418993170451,2234112160022,899788580660,804290176825,1248292206610,718252431684,1705352972521] 0x6967a5cdcefdfd274777e256ad20b8395c5f7f3b0917139729c16b24c156148cd2478a087288a2586305bdcee9839d2bef94d49c19ede5602fcadae7a9a03b6378ec4866e6995a2ef4ddb2f314c2828fd12c93cc8d7cfbae1c9381ad901ce7281b2c1c1da8cb439528e1ac8913dd9c1cdaa245727c9988d283448e1661d56f037eec0942308332ec90660983ca4 0x288aa4d231619b4bf7457768aaa78732eea59e221e62628572798888787a810b52e62e15a2d9c2b88645886afa651b439e2621ded69c4b1c897889777a9089e2622621e225c8d78869887aa867303722d6629e1e602418b)) (by decide +kernel)
theorem c31 : Covers upper s31 := join upper s31 0xfe0c182fdfc17f060bf (by decide +kernel) c32 c37
def s40 := rsplit s30 0xfe0bf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c40 : Covers upper s40 := Rapid.close upper s40 (.win [429973032940316,4647483093788,1989514168225,319944816705,449856414489,114644438249,456157704470,290349676612,5787958407964,156830074818,280649758738,82771085909324,0xc8cd6320d807c1,0x46235c2d12e07c9,639375779609,0x197f072f002f821,0x5fc8552e59cc] 0x1007cfa3effd094380b07205333378f563eb928eb8226112d3c5e2d97e3a19c50f4df9bf2fb7d71cfb864477631f68dbce4494fdbd72a261ab4acc9f68402b3e0a0a5943e170341faaaae948c6d1f098c8649f471eea65372ed258582fade40d8cc735e89bac8def61fb04e7d6a960d3170c594477700edf801b87c1df631be6c50f77b13b4a40409840a8 0x2ed48c71e7dd4120adc5ad8daa97376376ab227d22b23da269e9139b338ecacac76b8dd761039552376c9020107) (by decide +kernel)
theorem c30 : Covers upper s30 := join upper s30 0xfe0bf7efe0bf82fe0c1 (by decide +kernel) c31 c40
theorem c16 : Covers upper s16 := join upper s16 0xfdfbf7f060c18305fbf (by decide +kernel) c17 c30
theorem c12 : Covers upper s12 := join upper s12 0xfe0bf7f060c17efe0c1 (by decide +kernel) c13 c16
theorem c10 : Covers upper s10 := join upper s10 0xfdfc17f05fbf7f05fbf (by decide +kernel) c11 c12
theorem c8 : Covers upper s8 := join upper s8 0xfe0c17efdfc17efdfc1 (by decide +kernel) c9 c10
def s41 := rsplit s7 0xfdfbf7f060c183060bf
def s42 := lsplit s41 0xfdfbf8305fc183060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c42 : Covers upper s42 := Rapid.close upper s42 (.cut 0xfdfc18305fbf82fe0bf
(.cut 0xfdfbf83060bf83060bf
(.win [30667943457564,0xf1b393c0331c,58668168000284,4633768429500,1396717193121,194773994726,493801775897,227388509417,295685785576,152926580760,151164319745,0x74271730731c,331610918117,0x185afd1eb086802f864,21714853443356,31985791254] 0xefd99e76c145a8a707820ae1083d40a60c4677235c60ad3072f0991ea16408a3cbd7b786e62cace2e17c3fb0f4277002b54f250e6255ed64b42963adb1a8a539e67747bc08869bb4aa97dd815b83c8399d94923c714afc47f49dc63daf8214b29c6a08c7f1a90c0018a60c6d1d4a0a22f46a4ae5178299fab2637c4459f6e8fd09cba3e03d2d9c543241f0d901aab2d9fa5f450983cbc 0x35e6572392a931c5d2575c92c19fb48ecb1cb022103)
(.win [8480744289052,2670384395036,919311615932,13236203544,1118205953,0x71e378802f821,0x3b33e4802f861,231083749,912800706844] 0x60e756549a405b9663e4fecec658c5d4edeca9b115bcfb185fde9a372791203faf02a5e7a11554b75454bf1c5a3673ae8f7358e622b08d0b3a1415c47027f6a77c31526c675b4ad54f9adc4b13e9848931a3b121c6a7062a6a477697521e1108ae51084e39194048087f0b4b20b8f510bde2ffa46f309596714f4a406828d0 0x6ce67aab12addabb66a7b9b814083))
(.win [386918213628700,46423524313020,957376235425,0x7497036c45cd4697d5be4ce6,933474018073,161496845545,301785548776,305355911192,190007626981,78019693797,5982061722794017,0x7c8ed1345f4802f864,23075008427804] 0x5e68d2fd3c99ec79d416ee9c65a486c9ed649fe20f5657a9c1843957ceb2b778f18e53473c2a4bb5ff600e324a39d29401fffacd82a615bcc01605f3622eef3e449fea9a65489e1d82568ff022af0d7ec60fce37f80546abbd315cb74b1c82abc05714e4a7eb1f4db0b7150ca934ea589198b8f8aeda53adec01e1c7e2e7ba6870de464fde82a7877469ffe4c2024309840b8 0x4b653ae58e59300ad638ec9246224495d724b1a40ce591caec1a4148ecb1cb00f4193b2e6e514b04adbce59022107)) (by decide +kernel)
def s47 := rsplit s41 0xfdfbf8305fc183060bf
def s48 := lsplit s47 0xfe0c17efdfc17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c48 : Covers upper s48 := Rapid.close upper s48 (.win [0xa328d021f018,0xfa081021911a] 0x457bebfeb8d2212f42ee4846e94117f1d8815cba5096b802fc8eaebeac4a8c044a91838e7172b07dc71f36ae2c03038bd8fe8418322e9d970d38319c497cb0969bf01e5cd026002d8335612b9764981b8037b645843b10a351422e1c1651f3488a68910306605820bc 0) (by decide +kernel)
def s49 := rsplit s47 0xfe0c17efdfc17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c49 : Covers upper s49 := Rapid.close upper s49 (.cut 0xfdfc182fdfbf8305fbf
(.cut 0xfdfbf83060bf83060bf
(.win [0xe3b24d71af9807a1,0xc53f75da98d87018,0x69e6f6f798462e781c,0xefdc11148d830de6,0x67e1b6dcefe56739,0xa6597ddf5a137844,0x622b716e14c12719,0x28a7de9fd84448e9,0x758ccdbfe0ed2734,0x13de2485e107a958cc,0xc2f441afa9c07e8,0x87587fda47cc7116] 0x1ee42fa7cbe9e0d9c20bbb13d02d91194e1cb96d606b5c3341526ba39967ee822994f03556b108cddbdc55ed1feea225fa6bfb8c1fc7f87f68d8aa57a5a1568d635a12aa5159799834ce928ec74b6a3aa5f647f671311897d64bc6f93eeb7b24901d16b087b588babaa8c657d146145b15c965b4a7d0c30b682ea43c8d42c798970031478edaa302a1486ebd541015cdc36e565dc46dfbb70e2f3933c1bf53a33a19513d99092c20d3cf1e3e60d973c922b057371ec7db8294074be97fa1f417c7b9c46daead002187233dc6ff1def1804a38e792dcfefe855d6da4f31d4ace09726169308017833a4732fc10503c0d881fd7a28ef6878fef630fd8c1636e060a5727bf8be04258ffe685f764a80722aab6a0202e913b41609cb5 0x5309dbb4e038e48a4f450101)
(.win [77246331219992,1387409691] 0x3c5b1085295172ae5cc30a8b7d72ce97b0ecdb61d0aa27848728308febad67e76c76af938e943a9b8cbabf3145c5b467f0fd44fd3bb260afeb3a107ea0be8114719aa83006078655f7aae3e19992331cb07b6fcc9f7f999f746b645287487d22055cad52ad4a0304818d8 0x112964b5c500c101))
(.cut 0xfdfbf82fe0bf82fe0bf
(.win [0x67893d481832aaa9812331c,0x3ee3c9497774cb2329107bc,0x9f6dfd3005e731c3807a1,0x2f606f53786cf27404ce6,0x30dc9c374beff1d1d2319,0xac6bc57d8bdf01b307018,0x27b510f5c2b10d4a30de6,0x103d36b55887a77d25c9c26802f864,0x68413b53d613d61428b673c,0x7481cf83a81dd294292371c,0x31f87e47f07738f8972371c,0x91412bbc7e1161dc06a8,0x6e9244cf1c912f8407a8] 0x28f12e79b1099bb7a3aad8b5d292aa6b4a6a7384a65995032fe528bd8f87171c17bc0baff717f96747273e2fe32785ddf8481cdd9eda51b119b8aaaccd94cb547ef77f7e3c8970abbd7aa80563b7962b40aad48c310ced21f59f07a5d2eb9683a80761e5f54ff3f0166207ff49dbdb19b7ec0e61e15953f4b4db92dd1a3b3b11c28ef3512c0c25487f4e27a2b6b5386848851ee7a743501ab5b452fed000901acb84f24202a804cb94962843b819b72313e494d0d1e1ae86674aa751bb6881852520b8838d1af7344b41f566e31b7a4d94f417ef55cb9a50edb100165a6d88afc80c4330b8eb7bd5a3c13b4aa8aae49ed332eb7381a9b0249ec00965ba6ebcf58f282459d0b076697318d8d79cfd7a1dadd15cabf966934b2937535330aa3b69380b9a134cb13e1a233451187153717cba54d6d5248cc410d691d0d16699c5a374ef1fae5b8dae347ebc6389905ff2728c2dee69711545efc3c035e27dba1a19913e389e38f96f9f488932829ff6ed4874c51a12fbbf3da5481bd8d83d38be0c8ee6d5e82c61148fe820c53081298b3a987d44641fbc8141a5e06361f96741e0673db8c925e287c3c2ff94200ecca 0xfc0f9cefe97a4e076b6b878081)
(.win [0xaa9d392bfca49eb32c9812331c,0x6d2551334fc60a3132329107bc,0x1197b5e646243639ec7a807a1,0x5793b24de77b75bd0b604ce6,0x5502bc5f4a5e391c8b352319,0x8ab7ae83d716a7131ce4b0207e8,0x1337696cc3926eecd0fc95021f018,0x450e3accab046689adae4b010de6,0x172d774daffd1a26f5c9dc9c26802f864,0xc4dbbe9b78c53d0b87428b673c,0xccfe782b446fcfe93b4292371c,0x54d9c031b48cf1c7578972371c,0x8c8ef17620b6c474b462e783c] 0x103e613ef5c798eb4cac515b90b369a0ea5155fca44d7e157be68832cdeb9315a58e84d21f0527b207666bf3a928f8485d8254fdcc77d34fce87bf4c128de2bb40fa0ee4eb827e12cbdc7ca2aa6b65e0eb5f57f9cdd18d61fa63bca44e620ab822ed5245dd33fe1ba72eae60c7f7cb81cd47384673900d9f0263c1a42e2cd01c317b936a3d140f971e5094bf24f4340dd089305a64f8bbfb7f18bbfb48d1ed3ca7fab35004ca5b929df46c2ece5b28e8def9b24ce223d76f57af7c701d8bd424ee31289fa92a7203debd9609614dd1815f70878ba8e6601ef610cfcdce60052e73714a38a52e630033e05e28fd0b08233ddcc517ea7487d59bbcb5077660f12d49b361e00b9c00fddfd38909a1c54d072195d10f13388648ca6f2902d61313eeb459d7b6d8b6e4b1afe505cf40035e061bc46d0832680c6e3b588409c87899309c596bc1e48b073febb8970a47abcda3a69d49343c70cf31bad1ab9e73692ce102306647da07fd915b5a6679f220c799e3ea5b8ba95b201c197731aabd5db259297be32437da8041e40f0bc2279c730068bd889652eb71e4432e9e57e993db85cd56ae820eaa35fb8a8e732e8541c01916a337e8a2b7befeef7223afb0f535944bf681dc99958ba69a01831957aae92678f22c0b991979215e5d1f5220ab3d3fc497f3677203c56060502389a07c4cd4426120c6 0x47b1a3f7d4718a770399c6f2b015ad251ea3118d8781239653dec330408294610c21303ae4ae4b092103))) (by decide +kernel)
theorem c47 : Covers upper s47 := join upper s47 0xfe0c17efdfc17efdfc1 (by decide +kernel) c48 c49
theorem c41 : Covers upper s41 := join upper s41 0xfdfbf8305fc183060bf (by decide +kernel) c42 c47
theorem c7 : Covers upper s7 := join upper s7 0xfdfbf7f060c183060bf (by decide +kernel) c8 c41
theorem c5 : Covers upper s5 := join upper s5 0xfe0bf7efe0c17efdfc1 (by decide +kernel) c6 c7
theorem c3 : Covers upper s3 := join upper s3 0xfdfbf7f060c182fe0bf (by decide +kernel) c4 c5
def s56 := rsplit s2 0xfdfbf7f060c182fe0c1
def s57 := lsplit s56 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c57 : Covers upper s57 := Rapid.close upper s57 (.cut 0xfe0bf7f060bf7efe0c1
(.win [846094414620,9904202800236467,879423653818,0x258f779b0d01802f836,0x59c87786380287cc,0xadad29595bf416aa2277445ddcc,0x8d10bfb802f813,15441353162,77903841011260] 0x5918a0788c947565b98b736693fb2f335e6d19b30c0d1878f4f2dd096cdf32adb782316c5fcb91f6490004363ecdcafd382a9d4d31641ad124d9558d677ff031400d05b55775c683c93e257eaf19964f3b308010377ab93fd8fc6c89da475a675215e203d5c9b930dc44394875c4bf737740299cfa1b6aff2d85f0858521dc2678fbb7d136d60ef6c6b5b8ec6a7207be20c8a404455c04039f698479a8b11d12d30983cdc 76079464139825281)
(.win [0x3decd1e9b107b3,679176177594,0x282512930d01802f836,76487416634828,0x6b0ec3b802f813,59787671447356,21896242741,7662692227532,0xb012e41459cc] 0x850ebc1abd88b4f72bf5bd7424350d87896be77c929fef96f9a2da6dad48ec59374fe1675441c4805260ff82e1257c0f802edf7266872a252b4dc7b1eafe1eb2da76f4212209c2efd4ea348898eb888e59ef37573029d42cf15e5a54dcab6f91bf62a42934025d2801d4390a760ae036ed4285da8017c7d0217eb2242e94c4abf082088938f5b650c54520c9838d7adb0c60983cbc 0)) (by decide +kernel)
def s60 := rsplit s56 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c60 : Covers upper s60 := Rapid.close upper s60 (.cut 0xfe0c17efe0bf7efe0c1
(.cut 0xfdfc18305fc182fe0c1
(.win [0xe4cea4c9f507ba,0x42b8bc1021d84a,0x43489ec4802f836,0x64d0184ce727eb55684a30dc6,0x4327960c107a3,0x73c55344610b0dc9,127765924297,0x77ef7cdf8803e239,0xefe42a59cc,61094594501068] 0x1ea3c51d53eb9a6d8733a6ce2644e2e98c5c176f7311640400561f4ebf87fb36d9c31577c73521205f3624ff18f944d9ce38c8aa19be28079a2c68981f0a3aa39c4ff2854d71f472831dd418b48f5c40064e78d056e81c8c36673a72a89b2e8a91d4e9e5c0ef36b19e56278543fa326e242138613e8458bb8cbbc0a0aab0c44d61a2427723571dbc67612b310165715edf584ade870913505a22b2cc04436a107573b6ebe03a5310851c0409840dc 0x44f1596d7329020101)
(.cut 0xfdfc17f05fbf8305fbf
(.win [0x766a609f710aa6a3907ba,0x8e57ed91fa805021d84a,0x32f5a0d22e094a1304ed93ea938d5b056f836,0x1ba86fa9d84ac6a382734,0x42137a7cb24fe4dc9,0xeb411cf372d6266027f8c276dba38973d0dc6,0x72a369782a4129723c,0x5dd5641a4af1a5361f37200307a3,0x3c5a420b4c7071f59cc] 0x13a23d7f75930a75635501190d2ff6b0a7db077f12846a2aa2d17d5072b5b84c687706557d2421d7f3086a03e197c32e1815f64bbf211433894707ace84c0df56e7d3154e591c8f6d8b9bff8acc7b75406e89693f96d4b424fa4c4edde3b728fad200f432bbb2c96d3b6d332a14fac7f54ee846820517f0d2b561d3ad121fd8615b2177cb1cbb23e148fa19be1103fe2ed56051223b6cb42a428391b8e67ea3465279e3aa524a4abfb5f632f7a6c50e694211c747cb420d00f8fd2501ad854ea7d943212efe7f07455e9f884896b40f9ccb012a524bd1456db5240a68634a5c613c99345b56503aa9af4829a44730f983fc4c6b547ed22ee5fc9611414803147dfaf58faf609b92869f56ab33570bc3df1a3d5b04344eb51211ce37edfe7c2e57b09f1bb17c69c6ad53d64e68bd9bd5f04170a8bd 0x2e437f03b88596d7329056101)
(.win [0x1992c8b73aea1e6a3907ba,0x32d36dd9bddce5021d84a,0x36288ef7ca90720784c,0x81ec7614d3bcc27802f836,0x873c1c86056346a382734,0x3604a693e1e952739,0x1762930f1af1b2339,0xd931bb3ec77404dc9,0x11a34d65605b1bde9c15ddf496d2f0dc6,0xb4d278a13c5071f59cc] 0x5b05fc509311c180bf0fc33513297b0ebb6a450dcbe145274287fcc0c1726eaf8411bd5feff45ab0b59538f3aa1f56d3525306976aa2ad6b45c4f56114485b545154c8e254d10c50014a38323f5936f8c5f8d518c774751ee0b00b6528d7a5876753af2a89b71cec391134f61cbf531c044c49ad9bb1954c4a01192507b63b34e9cd8525871dc7636c43194ff0cd5cf16b1ed02b4cd23fe14ab95ad34844ba0095fee8dbe0f7f7b68b999e3a9f2fa1244461fb9bd734313d8c150a95dfd95bde055f719c6f315adf2eb7dd0c4596d58fd870525a3d4938c2fb58a5674fe06bb678c1cb0b8f56e77e0dd67567c60211765999f10e616a7fdfef21045cc78eabaaddd244db6c0588f7f616acf589a363b789808c8ab43ed09e621cc72dde057afd5fa6b3f29231d3e967aa0f9ae4e31826a5581329e2e0f6e0e8596b6e1c59f5528ff3ac0098006da2cdccef410736335bff2065ec4dcf71ec4180b0d1 0x97e3311b538596d732905a101)))
(.win [0x299fbdb8718bc629b107ba,0xcd991490bf1dc16784c,0xb079024cc576f770d01802f836,0x237711240e3f5786380287cc,0x898793d6dda1d4c5dcc,0xc6dcf521387dc145dcc,0x36f4b3bb0a42937802f813,0x84b7c375056fa29b02734,0xbf0a7165c6372739,0xabf3d9a239015d021d844,0xa53976d49aa43c4dcc,0x51537aa70a6f144dcc,0x168a1ea5e21b7144dcc] 0x4c0cdd9d906cb33918ea00b9e5b5845568d8b1a9b54e12f14e745f0e6fd96528b6fbaeead6e5ec874165adf94bdbed0d6a0a4182fb10d527e291d2321718913e048f80ee7372727a0cdf119459536fe93e49116a5b17246c3481b9ade685256ea3d744a6b33165260c060ca485a86b6ba8522e15fb56d06daf2bbcfe09acaa0fe59ec247e7e6b544c6966ef50120fdc8f3128009e5d0602171fa44b4feab787c61315a8df8aed8bbc71ad3ee9396caf08ce6a218ff2dcf54492fb623953a001318dde3908dacfc533a6d79f6ff8ea350b347dd1a21f69299455384065be001f1b020b583cd765eeec20b40ca6bbcf93fdcc75d1db3a98db231e157217b6bd114034dbbd76ea5215e00e12c4d1f50207f585b655e4573e131766173ea9725519c2e5cd726c208bf224bc609877e55ba8f8a2bbbab7ae7c5c6803d3f3aa66019fefb5cfa63178acc5 0)) (by decide +kernel)
theorem c56 : Covers upper s56 := join upper s56 0xfe0bf7f060c17efe0c1 (by decide +kernel) c57 c60
theorem c2 : Covers upper s2 := join upper s2 0xfdfbf7f060c182fe0c1 (by decide +kernel) c3 c56
def s67 := rsplit base 0xfe0c17efe0c17efdfc1
def s68 := lsplit s67 0xfdfbf7f060c18305fbf
def s69 := lsplit s68 0xfdfbf7f060c182fe0c1
def s70 := lsplit s69 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c70 : Covers upper s70 := Rapid.close upper s70 (.win [0xc9a72c3f4cec,0x2f6bc8902185c6,79272266950608771,0xc3b2bda9b17836,420034268170172,319610685032380,89970309408572,0xce472855273c] 0x2646a63cfa2e2353feb1cebfa879ba792e43a1e11fa4dd128afbc650fa4a57d9499dd25ad49ee5f88a6dc48c5489914e99c8434995d6d83776ad7d8a48ba28d2f7063ec7a4c91e92fbe571ccdaa84f679f230d45c8d21cea2865185603850a3ce13d3c54379dfb6514df66efb3248fd3b57280f42651b1e163a0b8ab5f5eea8de09bd1afd0fb401ec92b646f5860309d0a7a4eb5e85e79a10ec60486ce0db0246409840d0 0x239356ebb23b10c43cdd8a5901e102) (by decide +kernel)
def s71 := rsplit s69 0xfe0bf7f060c17efe0c1
def s72 := lsplit s71 0xfdfbf7f060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c72 : Covers upper s72 := Rapid.close upper s72 (.win [0xf91ad02185c6,298702898038659,3789802178492] 0x279fcbabd93e4dad56ab4ef7f921e225f793656da0e7a180a244f2e2c98b53ea8baa75982fbe4f02f3dc2c2db4006d0a853e7642d6d28a8188686c780a7cf84bbd4246320270602470 0) (by decide +kernel)
def s73 := rsplit s71 0xfdfbf7f060c182fe0bf
def s74 := lsplit s73 0xfdfc182fdfc18305fbf
def s75 := lsplit s74 0xfdfbf82fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c75 : Covers upper s75 := Rapid.close upper s75 (.win [537761314604486,11770398595,5191856555964,5363707631820,889538697420,2274665650380,989594558499013] 0x685b3b025d23e4764c01e98cc7c3fef49277e6740d8acebe75ac0d27eadfffafda75146dbfbba9c90d12d2a2715bca21daaa95e9574b218dbd864636030f9bb4f664607cb2dcf81c40f1e8c09dfc9c3d5fbf1d4496cc6eef9f9a6165cbc27b988cf2b02aa2d7a34ea976e2306828b4 0) (by decide +kernel)
def s76 := rsplit s74 0xfdfbf82fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c76 : Covers upper s76 := Rapid.close upper s76 (.cut 0xfe0bf7f060bf8305fbf
(.cut 0xfe0c18305fc182fe0bf
(.win [1832281722092,9600443108588,8690022239468,0xd69dbd02185c6,0x27a1904b057836,61992499268,220839806881,119574890403,22218700865,156777712073,111686149689,21165727504844,1640986643] 0x19c1534b9ccf05a9d83762fcf98006c26f66dfc20a95bc8cbd377527d9a6cc29f2e000c8a88878e4303d422219e16c456a37d1d49bb024cd8628ea954a92f8a64b7ad771752d917f9da2c1d8adc045d558a4eef159c7af905caa7976eac087f6d586ca86987031c431fe9a4a8dc96e108cd5553e4e697da06b481dbc86827b4ac6c80d384508034c0 0x2b2a662325926a817a6221a269e1a95221e629de29c969da9e265e1e418184)
(.win [0xcadd1beec6939937004cec,0x28838a8eed0e75b5625844,0x27b264c82f3e654d7c07a1,0x2b161809ea452ba01807a3,0xe2c2a14fba946b0af7833,0xcc8bca8a8c7ee4d767841,0x143e3541197f9cca6609c9,0x22a2b7ba54f4f0a67b6639,0x87db885750c04c1462c763c,0x114f976cb6906ed3f1b1dcc,0x1de1723d98ba6a507ab59cc] 0x180641b9b7085d9af0a4dca98cdfb27fa8dca8b9db536206134d7f8582c50309c801988a9cebdd08d253d6228c5c41628d3343ccb9bbd080e43ea359e6dca6c1ec1157f52050f42d4179a72557a67f78c0b8f752d35d93d69cc17c7fdc13e6a8d0aabc30914ad70d1f7c19d3438a4d4104839fc8da7f9acfd205532c876eeb161d0d7e53023305a631df9a977461c76d1c8d7dd6ab424f84f070f86925fd4596c32893916b8b2c484f60e61eeab10892087becb8d25a56ec7d073a27e6669aa6f24bea156cc2b022beffb404d4e91bfa54f463cd97f6c4b7fff938b6649f806148d453fd046926239c0ec99aea31fbab80a587bdbc2013fd4d731024d682bc1c8d2af8c0671807623be16f606c95e55b67e1c86c16d2fc63e31e3dd1b6831f9a5939af1b6e9b218007ad61c9febcb0e06a0a032d3022379228fa08d345c83d378d2decb8bc10664fbc30aa6df9898a7b9919b41fd47b3a9641ae9c9bd9556cc02b00275b745a2701b151c794345f8cfcc5b13fbc78eb01970c391c0be2253c2c9c5cc6adf64204fdcec4fa0aac2bd7f317175f408bb61588d064a1cce4200f4be 0x3a46aa5ef561ed41bbe66b40eb740266db061556b71598db02c101813077a5ec7e083))
(.cut 0xfe0bf7f060bf82fdfc1
(.win [0x2e3b6fce24877aa9778a7004cec,0xdb2b982e7871974c9c184b057836,0x55508c952537349dd72f1f07cc,0x8bf43093879d419bcb2a7844,0x35ca2b661dd5be35b7fdc07a1,0x1881ebba4cac0390cd4c807a3,0x2141c658713e8a83bea3609c9,0xa95732d33466463f88fb6639,0xd383014d0a6824faee750734,0x9d78148ad147c7caf33f1b1dcc] 0x1a3cd3aa37e41b1a6a596e1eec6ee5f4d53ed6910f14e70f573084463a21f7d51de80668319179e7badcd17901f098e662c3d3f3b47f8e56972c7e7d581fcbe348d222ea8e123bf7b2bc1967f20c19a7ac999b33f0ca75c84e7b7fb54d920257e314146d1b1275ca7f082a5d68657fa09f5a4fc4e6279ad92f4ffc7ed78b926814f0a2195044741b3dd8c93212a9f235e1108f6850ff4b4ca2ae11380886845e04698aa3951d524f62cf57e32094a4eb14077953758c8e82835bdfe1c907fbd21e18c0795e2d23231e4ff1172e350094ffdf9610de0ce4c0596045566a7b37a6b313889bdfec342e83eaf123fc4c74df36d6c0c23142cf3769cf3865b01484def0f8f998079100d8b2e2d0a221fb2814c1b01b04e0032e80e66a7b005dc41f4a6b99ee6857c0d8fe8ec8a26155250420ddc9a79b3efdeaaa41b576aa8e6e72522d4f351021d3124e61510496945ca363457193634be447618b0c59fb23e06e9b6966fd7707ce7a1ec7e75518fa72c9c7224c85257e4bc6adc1d10826dca6a0430b04eb86e9088baeeffd7ac830236a36398ab488bce36adab17f94efa9fc0011c52596136565260544a2ddfdc16fc5be833f00aea2fa093678987b7e9b02edaaca2162eeeb7522b9f5b3ee8228b3074afb8ce97b8f57b14ffb0e1e9d872f9ea25e89557e93f7933cb45d1495931283587e464f40c05ed992281839b15efbddd33d202eb64c426920ca 0x369cb63948af360b3d848e5ae3d0f679f2cd0cfe998d3848e2933ac183f5567d2f26e695868dbb5c904aa35802258ba829f84aec8e4b1107b4734c90b04beec4ae4b1d9096105)
(.win [0xf30a3d02185c6,53448542083,0x85aa84b057836,212516210593,26611710017,0xb5b46fb19cc,102211914185,4910206361036] 0x1601a1e350455cd33cbadafcf10c8b37fe51e4dbc102c7a59bca55f39433873a70a6af409aa38a442472c77eb6603910fbf474853944de35c4dfe0568c11be9a733529076e01bb4be8fc7b221cc8944e64da4db9a058e2bb9a11937d573f800387ff3dedda7a2b960c2dea15db82a47c0176dc788cc9369c143c033bb14437678f57e31a948ab04a494588cb488508034cc 0x6b8e66a19ee2a32ee887899787a86fea21e1a229e5c350699a8a667a816d225e2261e6201c185))) (by decide +kernel)
theorem c74 : Covers upper s74 := join upper s74 0xfdfbf82fdfc18305fbf (by decide +kernel) c75 c76
def s83 := rsplit s73 0xfdfc182fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c83 : Covers upper s83 := Rapid.close upper s83 (.cut 0xfe0bf7f060bf7f05fc1
(.cut 0xfdfbf8305fc18305fbf
(.win [0xacad902185c6,14794688387,236877875,1612661524412,4617332086988,1968339179724,218408442060,7959021473,3901951315404] 0x4a69d7fce17fa89e724d842573f2401d5ccdf1e049df5c33af3b9375c4a94258a8ec8d67c78744fd264247e82fdd6c0367c2279c2c92f48908cb62376e748de195a06c43f2f30d007a53e4b8d680208daaec250a4ff506985d4acbe70c50880a4af4a52c2b128569c7c47be30bb0be6d45dc40581cd8 0x41baedcaab83cdd8a5900c102)
(.win [0x7a3f1ee870783,0x343ef229207833,8334239363848260,0xac31062667058cc,0x296d0a2ab22858cc,0x76fe63cc8507a1,8445872339691323,7876849443808827,7812943921810886,7101012095823926] 0x139a0fbc08808f66f4417cf10738185e088e2f364e683ef0a09b62dbf208158174e2a4f97f7f9873e67c7863a1681bd085e16b1e182f0b58f54056d0363cecdf9e73e044cd93870805066ca9c0de79a4ef504f90bee7c58e8d7d4fe8212eb382d838f9cf10ce2a20c7dd9381863599d6e027eb546f0012a6d56fc04c23b92f0c2c32b72ffa8e811631fa6da66e7679682c1f68c3010c1b71b0b21749a42c0cdc1826bb3909f83ccad0c594ffb9b211d89e9fd61323dfd264a262f69f9819562a23c202b96f65f077568765850fc083a46de710870a9 0))
(.cut 0xfdfbf7efe0bf82fdfc1
(.win [0x145ff76e247df0783,0x1a85d6b7fe7ce7833,0x972b1b6f0dfe2ac17836,0x26097ff0ece7844,0x1f9a8f6ba1bb22858cc,0x305a9e367e76907a1,0x4ae850fd517507a3,0x33a88fd285ea7841,0xe145dd8f90fe273b,0xd2f940e041fa263b,0x9618859174ef2b763c,0x6b31eb239e440734] 0x626040ec607c4508365813dce946807004a8a4a869d7e17adfed2f4dd14224b82cfece91d532143da497fb2dd488df1d401f755b0b8cc2f5fb59648aa1f7a57209b059176c87f9b059b4dcd91afd1c84756410e44f372edd19fa91d3be23c26c8815e65292a58ac3f0d1122fd97653133ccdc8c061b5d9d77e0f1a99a52afd2471817cfcddc33f0ccdb8a30c5a4d7f8d590675ef9c9a7d0d5f1844f1a5862a0030fc89d290d92711a0adc83e1816707deaf0bc93c035da24215f2b9610c3be170a0e0191e7f5515eed857fadcaf1d11e3776e357ff0bf09fbc00c0f69c3d463c6c9a41907a7d769a0ee81cffec72cf1389c0fe8e1317a83d83e42876a669c9ed97b0f3f1e7e44168a4a9 0)
(.win [38370215811,11253479475,0x6fc7c2ac17836,16106084420,81549920161,10388047779,11694078017,33732434379,22264555323,2507961755196] 0x544c1ef5d31b5110d02f76ff114345ddb9fa5efc35ec0fb8881e982a34798277534cb4978600f8eb362f0a5257c4e79b64943daec75a72371875a62cfbcf2a0a51845c37892e3611a2af0e96a9261a659c6e8f418696da926cf4b2ecd390181a3196413e248601aa007aa21e5e4478df3f9a7979136ca30c8df6c1950406828d0 0xd68e591f94d15272bbaaaac034aec8e4b018103))) (by decide +kernel)
theorem c73 : Covers upper s73 := join upper s73 0xfdfc182fdfc18305fbf (by decide +kernel) c74 c83
theorem c71 : Covers upper s71 := join upper s71 0xfdfbf7f060c182fe0bf (by decide +kernel) c72 c73
theorem c69 : Covers upper s69 := join upper s69 0xfe0bf7f060c17efe0c1 (by decide +kernel) c70 c71
def s90 := rsplit s68 0xfdfbf7f060c182fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c90 : Covers upper s90 := Rapid.close upper s90 (.cut 0xfe0bf7f060c17efe0c1
(.win [0xab0c81a9b17836,22933469530060,243685984179,705728022458,73153427896396,0x1f471b8100d7e1ea877eaec55ddcc,2337560778,8949106812732,2593605166908] 0x955b9f79de020536762a32b04d26d4b592fa2a2e99bb1f209969ebed747410990fae5e99dd6933496e6215dd302e3c31bb76135e62d399c12b0b7705e2aa33004699be62a7b5b4681d21c25551af560bff44268004fc2cfc08731b966629feeea2880651606cf61c3c737f8c3a484e34cc34ff84ddf38114429c37d0020a760409edc3833a2928914049560dc8f30609834bc 0)
(.cut 0xfdfbf8305fc18305fbf
(.win [0xd742d02185c6,961415043,285976373090378,1984355195084,1984235572684] 0x50c91b992b123e74b66b49145354e6b1be51a9f3570f472576e2d70e98c51ca5dc3a602a274389d2c2792a954f9ad1f8081d603115da5d2043b1be02352a47dcabce40582080 0)
(.win [0x29f7316cc7b7833,0x219d5e1e85c37836,0x1cb01cde03bcc9f407ba,0xf881a7ce8b19a784c,0x2e647d227eda95dcc,0x51aeb56f0bcc9f32734,0xf009b375c0c1021d844,0xac7065fec3607a3,0x63d3470fbd40dc6] 0x74460384e09c840dd334f749000cbb6eec7c93b421b3a09b308626ed7bd1f3a759442abef88ab3060a8c979875563bb690802280fdeb61205c4781c34ce879d6d71b952d839b99b98b29dad5e7f71e412f58e1e731feffa079b316af3f02a4c50bc4af5db43f0bbebc8627613c666e9e6c8b0a025d313b430e29f31c7390e4f748de61e1b6094f8c0f7e0af018653605b5356ba9d55012d2e7de6bb4c01509f20151f5a3864cb275cc2dddedd6bcaa1a08036eeb5cbbfc49011072b377b20480682b826763c2c0c140038cabe50ac28cc751f9210b7c5b5b8cc40c31cf8cb55c7d435ae505705edd135b3f871999f5fdb016af129be51bc4bf75314894b1 0))) (by decide +kernel)
theorem c68 : Covers upper s68 := join upper s68 0xfdfbf7f060c182fe0c1 (by decide +kernel) c69 c90
def s95 := rsplit s67 0xfdfbf7f060c18305fbf
def s96 := lsplit s95 0xfdfbf7f060c17efe0c1
def s97 := lsplit s96 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c97 : Covers upper s97 := Rapid.close upper s97 (.cut 0xfe0c17f060c17efdfc1
(.win [3956861270076,96886910047291329,0x45302f10218712,0xa40bfb490cec,88974622788844,0xb33217f802f821,0xb7cc60c807bc,64166840551,0x5ca860c6371c,6891149604636] 0xdcab5b3cb7555bbc944a84e88584f1451b243ff29f70a77dac3adbad20a98330af778e82386900ec2d788082fa459eeb3092a0fb7498fa1eee8240a3c4fed76449461aa6232fa3d6f23696bf597d48314a243e85200c5d673ad93073deb32b6ef941c58a092b2e1f5abe4513d145d84fdca904cc5736ae1b248b289a45469ae3a1742d1dbcbfb4b9e82507a6a6e92b4d1fe5ff649566783233f3faf6080d69cd25cdc1c1330983cd4 0xd3a9dbad537567dd7e81e082)
(.win [9179857778748,7507755854268353,6798849150188,0xa9004c90cec,20273869359036,18747504402,23048480377068] 0x160df44fd9e78a01a4e939fb1dcf9dc6450353b93041fc0ddfc3b86fd25949f0b667a37477f707b07669a721c7d707032d43b6bf9497204da93e35ca36f202c2c1aeaf41dfb62df42b5034a97b108df0e626c18c8c8e93b0048e308481284b61c4402c78e19a8049ae384050123b14d66125f943f1800574092810519427180d8428886cf19bd04db10162880507830d4 0x7b9edd6a816081)) (by decide +kernel)
def s100 := rsplit s96 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c100 : Covers upper s100 := Rapid.close upper s100 (.cut 0xfdfbf7f060c182fdfc1
(.cut 0xfdfbf83060bf83060bf
(.win [1712031747308,25500157431020,0x9d41992b783c,0x592bd350218712,471712664811,231667479323,9433251410716,0x210762750218714,718495419622,72901032546028] 0xe3b1d5da93e3ec85216f794a9e1b4e29063bd4f7470dca8dfee3d28ffea92756c9dd55c5c5b46514853ed9897a56ef941b1e90d04160682231a6e0f67502f87d685a3ba5778f5b9b570892e1e1d2a08b51f2dcd7ed4684d27e7eecea6d85fadedf8b0574a9c2bef4860c54e6359b33a108c555c370ee318a7903a620021fc109a20006289746364d07f0a205c0986f71338c8017dd189048277ded0561989f6a46409840d0 0x34fab23ad57659ee495d7259020102)
(.win [2719650893036,26841820395580,21157776619,37878838043,0x2d1e6d50218714,21352118369,4719438548242149,418126074343445,7407503110428] 0x3a9e75f2fe30e03734749473ca4b7f598e498c645e1bb79dfaf11612e86b5dc515186d6423c4e25605488603fd8d11e82e970bc77a62a923fccc3c97d9b3eb18744b01c9ca3ca1b82fcc1934ed5f4206b1a02d93241be3ea669def3f324958b7495fd57dd1425289c45717699d8491ef959307b4ee2c5513ed4e24571e9bc6f53211ecc3adfbb38ccb7110529fe408030d4 0x94d6475aaec9aa495d725901a102))
(.cut 0xfe0c17f060c17efdfc1
(.win [29350146297068,0x5ecb992b783c,165484627730,294879890667,0xb9d9929731c,0xee07fb0792,73315897854560161,0x676f616802f812,63795704599,167089686759,0x7e539937371c,20807801059100] 0x19c7d16b14eee55849988433969b9128dcfaa149e9cd0425fc65e994a4b18faf49123472e3e9de49b4e5f1f85422febd40940a0534fae1809091ba6ebebc3b7788e18bc9f85a649c3871e071d5c3de4f80d3e6115f13a0abf10a2771af00a6d8e958d17396624a41eeb0a0d5f591a47f04aab1a25348a98238755ec4677cc4f59944360a5082f57345899bc6b5a426077c0625d0813f84e4a4840983cc8 0x9e8472ab5d72a5e3b5d6ed90cad4ae4b1d901e103)
(.win [3725981808700,0xb76992b783c,157310846866,0x2e67dc300287a1,7076507973515282,0x6576ea0c67841,47856760603,22639528003820,0xbe8c7ce48ec] 0x4cef1c6cd7cf66deaf356b306aefc3e55a4ac8c6e17f0a1499d7d1398183d433c6284237146c8be9e025490ca5be094d4cfa61110a592078df385b62aebc64eccc0d86485d31fb32b8dcaa05dad21f9ad5616b1bb4c1b49b764aebe4a2476d970d2787c3c7a9587b1e6e50b0a71ecd29f0a470659f97446ffc6408030b0 0))) (by decide +kernel)
theorem c96 : Covers upper s96 := join upper s96 0xfdfbf8305fbf83060bf (by decide +kernel) c97 c100
def s107 := rsplit s95 0xfdfbf7f060c17efe0c1
def s108 := lsplit s107 0xfdfbf7f060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c108 : Covers upper s108 := Rapid.close upper s108 (.cut 0xfdfc17f060c17f05fc1
(.win [28434369629420,2649916198124,30886306215996,0xf2db4af02186a5,0x1f4b788a09002879c,0xcef460c6175c,42960284948316,6727948310364,0x56c00659410d07c9,0x440bad9002f821] 0xa26daba55f0155bb684f9915f61a6e8af044291d6cedb75c5a15ccf798fce1da9c8c44577b9fa30ece0d73602bbeeeff622d4ab0a2633b4fb2c3b95bb281e51099d329e19545744a9e53f8cb9720fe161a8bfd0b0751ee40901aff17ef2edf3d22c8bc489b97f424f8643aed6f256eb193a6b8dbe2a01e8594b38bc0b5cf009434025f8a9236b98d27ae721490088ac42c9c8226a4123e118a2efc409840c8 74599516719915137)
(.win [86373478452460,0xdd6fb504cec,0xafa3474f783c,36598928996412,0x5871caf02186a5,127950325634,149148338114,0x43365649f21754,26802281801900] 0x2797f578ca96244152bdca6c532be3761b219d486c594c363a44fc9d0397c14f603f37dd8a18fab5d68cc1e9ef331504b3d9458c8088fe5c675d65f592e20c2d94207ff5fb46399c2d4827d4e702520e067b74bd36d972e08308ab651669e892a1ffdd6b5996877b32219230ee1fec87d768b4b77ceea23f76ba473b521f023107a786ba3fe569483096b3206ffd186f7fc03021ca1904a9175839878cf844a75c240983cd4 0x23aa7dd7e81c081)) (by decide +kernel)
def s111 := rsplit s107 0xfdfbf7f060c182fe0bf
def s112 := lsplit s111 0xfdfbf7f060c18305fc1
def s113 := lsplit s112 0xfdfbf8305fbf83060bf
def s114 := lsplit s113 0xfe0bf7f060c17efe0c1
def s115 := lsplit s114 0xfdfbf7f060c183060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c115 : Covers upper s115 := Rapid.close upper s115 (.cut 0xfe0c17f060c17efdfc1
(.cut 0xfe0c17f060bf7f05fbf
(.win [0x9c882050dd07a1,0xea3cf880cec,8984397626,18943137994,54541027266,1944728343,36116394775,0x33c8013694d37383484e8,0x629b951d180287bc] 0x3f14a97ef4a4c59adca223a7765c3bc46fae1677782e5dc82049f45cb502c1422a0e53be770686e8de59507739f4b3b2aa2760e20c9e9d13ef37a39a4ad826277e2f2d7f61a5f025d1340660f669ef907e9ada58ac37c59dbbfaf92a74f3ce06ac2888d2dd80643d35bb088f213fedb4fde118492a581612a6f24ef0d8f4dde4f04549bf011d0b1e4d27c85fa0308030d0 0x23aa21e2e19a6843d0d6d6b2d4586be87987898a77f384c43cc3c44c449a61e1dea25e01a185)
(.cut 0xfdfbf82fe0c17f060bf
(.win [4455726122945,0x221c1fe0c0e307a1,549940262945,848921628052716,98757269706,1863608584423,0xfc2a357317,619891345209116,307905457698588,0x13d792c4f28774cb83484e8,0xf56175aed480287bc] 0x4e04fa42733242a859b0c37177469541126b92ce223ec13706b4a904a84999477d3782146697590ea1eff8365af56a5622154679206ec889911c94221defe8f21b388e493e978f448dbfc821cf21cf3d36685975d1b5864b86b2c30d1cfe04ffff30e60744009c071c1e16c10d85930f7f64a19c270cafcfeb2af47f5c873f30239c71890317308f0c68a24802682fdea60f2f21833bb861d379cd8480f041dfacd13d672060a848c0 0x270b9a261a26699c861c77a978996876867a1de99e629a1d11c887988876994ed61e2225e21e6216e2886a966bb94444a2265ade1e5e024187)
(.win [3534594049985,0x186d65a0c0e307a1,1707572361249,0x7a92f7bd0cec,704919964552428,442319243066,826245449666,1687756097767,2520564200215,368378597226268,0x169a1697728774cb83484e8,0x1221b15aed480287bc] 0x751cc709ca5bc39c65106b6e6c8bd1ac91fb5feb9ee6a9c756f2f130923ad5d7a0c1210b325da7623e6d9eef5e64e970e0db2bb3c1acee052d8ed0c93aad41aef677a4301eab5eb5f58d032a6d3c41594ca0c22e692a03d4826f494b13e1221aa77283f01805551ce35b6ad9e847fae2d4c98121317dc93b764991ff14524d9a3e1be60af0600d92150d2df800a731c093212000eff0860a844b0 0x6bce877a6798a682b5d221e6221da65042a7a977898a7700ad21adad65a8b36e4c78889788798649ba21aa59aee50d72a8996b787978f8ad2621e61e226018c4786a69989881fe2225e2261e6202418a)))
(.win [18624424278076,444410038209,0x351dff7a0d707a1,546159228961,46399546395884,0x870ca6fb0cec,0x6d7746fb0cec,0x7d8682c802f844,380121921298,0xa85d46a448ec,764190935276,0x16d691c834f1d1b83484e8,0x180579d69480287bc] 0xd22b483b4015ca38b9abbd882c4e5f3fd04ad615c84a101ca55a232f54d30cd2a8a6f6c712c6aa596279f20fb4afbf37a1a2d8cf967e28d6bb8fb967cdb5737ca40848dc4f9d25ba1ba0c8e683cbdd6c9e656291aac390218059071c13b2a0cbaed530158a20f7085cbe0119dc708339c629930c34fe0d6e1c3024ace01212c1a32284b52e4085c30810c1f70660983cb4 0x2b86c360bc4452c29a768a867aa6851e0d132ef12d31582a5de26221a6526144354b35dca3f7a8996b7879782b75310f30f11303459e1a9a6626201e188)) (by decide +kernel)
def s122 := rsplit s114 0xfdfbf7f060c183060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c122 : Covers upper s122 := Rapid.close upper s122 (.win [70065813537,217247544088,182881290042,43374373119804,439573153768,15433991912,0x1c8aeb070d20734,0x84c61c70cd0781,0x1f285fc59be3e57542744588e7,0xcea642d802f861,0x9f7e46c27802879c,0x8a270c815802879c] 0x490dbe04616a9dcb3f8b6a2cc07308a558851a0b74b9ff0dda461c686cec6f8bcff1d8858c7f5759ce1028da5c325f7e34146d534b8dc5d350183d2bab619559c5aa0e5e38b659f1d68675b17427b9c60e8dd9c4bc50c897ceed89a803939276e73efc9e0fc369a44123cfb877e106c630cb7e86620a0390eac5bf6932f7a8b51e90124907f8a234bf8496ca01d7ec011c023845ac867f29234e7a650983ccc 0xda2ab23b1c9610b238b2b659020102) (by decide +kernel)
theorem c114 : Covers upper s114 := join upper s114 0xfdfbf7f060c183060bf (by decide +kernel) c115 c122
def s123 := rsplit s113 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c123 : Covers upper s123 := Rapid.close upper s123 (.cut 0xfdfbf7f060c183060bf
(.cut 0xfdfbf82fdfbf83060bf
(.win [0x68390702188c2] 0x179d053bf009d76f0359f1f5f39d81d7f0a0d713e77fcdaa51928b4bbea28882eb394f29eeff69c086c0388e02e6080b79a2670681850 0)
(.win [60599764929,5576094314334113,5981390441708,19149765676268,654833447085876,0x4f4911021d844,0x829b1dc802f841,0xa686f30e4f1d1b83484e8,6942296002,7008019230754612,0x81639d69480287bc,154003048679] 0x1586f2605a450f06a3a88f536595aa7fa8c94d271944627acc8a209212cff75a00b7a2cc4812860b4b386aaa5a25a860a8210346a4da4d7e513076b6800dcdd0b9b18e0e450a9307bb91b303b68dcbbdfed5c0e29bf03ebd2b39d55049cff88f4230dc9e0c5361dc91c6eac854870da1fda72707408030a4 0x3a916559b964a353aec95f501a102))
(.cut 0xfe0bf7f060c182fdfc1
(.win [500340762420,0x8c49b930802f844,710990431464,2429813065704,340995810752540,0x9ed5afe0802f861,0xb3713c9598802879c,0xd100156a0d40734,0x11c72ec3ffd7c683955744588e7,212257436184,0x39c64ee8fcd232d00a26d17317,360474543848] 0xc761484a68c921aafea44560d37cd059637ebbf736919517284435813893872053a64a0d213d5b01790d3c5d478f630aff41233716b100dec5581afbaa37e04b7c81cf79699f1e276212bdbaa0c32cd99cc26ae4e51b16b30b40d514da48af1af42c7feeaf104af79d582a0bad708170c5948085095fa418642460414ee04e8e6589500132223f181b18a8f07e6242bb32571ade432c64964c2b2e7029809d260a840c0 0xebe3a7094212845af003492acacdb2b11a8a126846317c611845ef09d451749ef8422f84104593e108be11845f0126b4f83a4e8c61184026206)
(.win [0x22b42931021a7bc,0x6a233663c88d513b07a1,7424323292396,2012840660204,4369167092972,4646307809,8571389928,0x10209ea93c88d513c0734,0x71daf7631de51494471e57317,247793384,0xadb77a8586c] 0x1c9f94697e6ffa47ada18ac645e9557aa18cf5ee1184b97e134a8cb9c1b170a0be5e73e06319f57b41ddbcea76add77a0c91440d0a101b65d07dd735c7ded8b0f8490cfc1d980766f3e85df770205494331351e2ff4db1ce3dda950ee32fc65fec44d99b9bda6fee9ce53737792a73ea4c5a4e4200807d759610ebc8b80641447a30802cc4 0x38e5b5d9656f8e392b965707d671d6e4b016103))) (by decide +kernel)
theorem c113 : Covers upper s113 := join upper s113 0xfe0bf7f060c17efe0c1 (by decide +kernel) c114 c123
def s130 := rsplit s112 0xfdfbf8305fbf83060bf
def s131 := lsplit s130 0xfdfbf7f060c183060bf
def s132 := lsplit s131 0xfdfbf7f060c182fdfc1
def s133 := lsplit s132 0xfe0c17f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c133 : Covers upper s133 := Rapid.close upper s133 (.cut 0xfe0bf7f060c17efe0c1
(.win [9279632537660,112463054753,62572099617,68151938283,17472500507,1166584804124,0xaca952f731c,43398334371,32977323970,5619415058,41453946644,53086848820,58655453975,22756800083740,1720184485660] 0x134fa807369367b936e428cba28c1edf61fff649304fa5031d88a7fa990d2a5d654d6dcc18df4b20ecdfcf990a224a86be04cff5b46cc16af1d71d406368209f17492484e1f8a215d0c64fa486df4122c4de19d38c7ac074100bd4a383a4532f118227238489c309a8c21ee10cab4116118650802ca4 0xf2cde75c9646134d93b5279a1d2b75b96d9b53b23aeab23c5248ed75ca765964913783156b8eb8bb1eb3b6575f6c3bced75bb645574ae4b1d901a10a)
(.cut 0xfdfbf82fe0bf8305fbf
(.win [0x102a074845bc5a7b9d81a4cec,0x1ed3df1fdd5431bc86ba4cec,0x208268cb37fd4e088f435783c,0xabd9dbd1d260b7b8b6f07a1,0x1ab09bc3b7f3cdce0350ceb,0x45e2cdd4d22949448f431731c,0x4d6638478f099faa7c707a3,0x8b90c682a4fe9e802907c2,0x3f9cf0d60a6dde0753c7812,0x18602f92cee0f25bf690734,0x2d4c17fdb017e5ff55a3317,0x3f05c2f7995d9c5ff7248e7,0xcf573e3138281a25d36e371c,0x2b1f85fe4148bede6c92734,0x4f37d1122094628149a48e9] 0x5de0ab1d859e1e844f4543a995a8e75ebc14842eac8907382da765d18d0343ca75437fd86567be476965fd7ce184cc0e5b581f8d2a96f42c539dba1b049c0b5a70e6677ce7ed672415ac04ba16178e26d276aa594133b76d169dd8fcbe1f4e9e6f81a44f266450c859ca9ff7a9af8b768a69e4479730a66a7561ffa898ef62bb799c857398de0bfd431bd248908130399f8b905929651f7fbf08c075c25a6489458d9c6de39a2651b5a03086d49ceafc8528185146aec6628ffacf5ab20d53ec435cd5e4984f8316ea8bc4760ef238a5f6db998b7c205fc17521ce6a50c22c4dec6d4350b9aa7def207254e7eb425f96a39afc292e6f871d7d6d037e1de24b8acf5d3eb6f1197e093cb5dacdb50f63aba6d7b4502a43bfebe25edd54cade7143820ad2cc03c0de7ddaf52c71ac0ce9ab6049058a66bc57dc84c547e6a990ae4797c0f1b1f3520bccff69b519d1fa4e8ee30c8964c7cf680bffcb0172854d7c3ffee56066ef9806e4bcf3419274f3af24797bd284570bf8e580d990a9d8b8fc897a571f25221b7dc1f4224c43d614db16411fb4a9d5796392708c62402cbad35f3ea366d2cb1e71040c67053bd8475bc217a9968a576d2268b2fc7a0396a102d611af6bb8f10c8a4a6e6423108c2 0x12f4098c0a5769b3868a5956568589ec548723d85c4ae4b1d9086102)
(.win [211649759137,72378289387,50019316507,0x956f431731c,90867959715,20577847234,76686325778,26431223827,4100683873,76900086551,45226281191,27254577837852,5853751092] 0xaca1641b77cdec05daac306fb7db1229a12238868e0bd6c205b3082e56016efc9285654049c416eb9e5726cef67928a45bece73a2c08422fa8404ba8f2e007d8610964a22dd184c9a78c31554e1f824a5704c0288b55e314b8850f491221046a550aebe257598cf723614218cc86508030a4 0x6ece8422e8be8c9383791861d0745ce5c522908c22d8c6107bc3a5283a11845d27444bcf7c9f17c2118422150949cf8c5ce7c815108bdf17be118c4500e84610746507c19c908420f8c5f17c2a8d184610841cf7c8b68f8c6117c5f37bff4d08be108c1f18401a20c))) (by decide +kernel)
def s138 := rsplit s132 0xfe0c17f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c138 : Covers upper s138 := Rapid.close upper s138 (.cut 0xfdfbf8305fc183060bf
(.cut 0xfdfbf83060bf83060bf
(.win [561690793310268,7701493909409,6525879547937,3041016483051,3606902671267,3692925880258,190328305764,511813325096860,1938962396948,2706837747483,7664185968875,213673789540,1147747395684,1935686727745,2291947565334] 0x14b7ea6ec1cf333dd64c5d55598ba5a2c74e3929cf841cba247be894259ce5becb61d520b1664de73841ce76675e3a8448be05c742f47b4635100332296698b8223c50e07e9a8349391c784c75dfe602095d5c2065e1b61635f7ee06f9be3db8b0ba9d39f97025bdba52d92d5cf5979099364beaf8602b8a98c410a0a03f282926525a372830a8489c 0x2188cb310cf552d10b7c226622619a28384654bb5dc2dc4038787798778a97737df8d2ecf550917bbc3221e621a9adc29c753bcc5c2c4bf9cfa9898888677a4a19132f0f2f0d6e1727225e2261e6202618a)
(.win [53149485594684,112685287361,41379891105,78970058785,18028170475,24360661787,116751009699,9913894676,51270350948,68531402516,1742544193772,128158009579,33761224804,3339417665,65468985365,0xcec142c711c,0xbe6d42c711c] 0x232c83c075676adc3f40fdceb8ea238fc8d7e08c16bbca3b1f429cb73b20ad7a5c03ea14dd96f6588680b4333899784becd8cca6e20b5f687b973a8838b7d264d9335ac720f6012e0012b0472486756c00ccdc189584ca6cb5ea5ae9137fac539862ee09f5c2c20a9a09387e3d23b045cf51a2b3b02608034a4 0x3572cc433d54b41f268998898668a05854ef14ed2d501221de61de2a5dc7d634bb3d54245c3669a988777889169510f310d4d6e996a65e1e5e1adc1e188))
(.cut 0xfdfbf83060bf8305fbf
(.win [0x4166558db6e50a6d435783c,0xd0d3d8752283ec8af07a1,0xf37d701443c5e44b10ceb,0x58aa85dc465ff5de707a3,0x8afef0e985096cab00734,0x78e9480420267f37864,0x5fb0166d81a2fce410de6,0x7a5ad5ebc90b2cf187036,0xd94317a6a129f39187038,0xdf55ac4ee21b138a2714,0x48c6b43ee67cae6037844] 0x248a08e14ac9ea7e4c7ed7a463175e34411b11b52643d2d0132b5a46d36753dd1da5f68332a3b2296c9e13ff25c6d434f743e0a418a8f5029fe511eefb7b539e6c456b5fad0236ac4e3d198b47fb5daa44fe7884c4e45ac024126a528a624ac7cbd8ed3c810c3f7e9e1b839c039691ebb7115996ec72ee8dbaed9882065b88213ecfcb5c606ad7b0ec57515ee0f791d3895c60d082bef6716852f66cee0600e2909820f4daafcbfa32b59ed5070bdd6739ca003f52e4e0f6a35f086e7b6475b7bd04cfbb4083362bca3b34675473a96c0a5a186b68d84eabfd11db20a827c7ad89fa08f2c3ab058710165b2c7c834f8ca914fe7e38445dae4d3dbc2e1e2096bd9dbbd4c43fd8c40a320f10825cfe041db2814cbe543bc94f8e5cc66ad335f3d60ae2996738620fdf1c3555a466079ee1c4083698d1e18a74578e8bd96fbd759507ed06e62f2b07b25b32655f8bf97b82bd4871968925aac5107dfca599c8b4fd0b205f714891ba1f1a98f9480ac81b579a4e86d1925200ecae 0x8737b224767a1045244f2d79d7081f3e7f7a859566e49476102)
(.win [24424744319036,205305874337,58923382817,27411493659,52550895523,71328925634,26950268946,17803540499,19303237428,77401306907,6278035425516,129934362859,24372267108,7116908644,65255733313] 0xd0197d1eadf4dcfee706684df8bf4243503c1f556b7e0966f3f0327bb5abd9833e232acbe4c9592968e705cf5c0d8d3987aebf050a611fa5e81438302fe3d483738b54e33bf0c377ef3e8b6241cd520df5b7bad4038a350ce1213363c71a042be23037436d8844de10cb60834a061de344e44408034a8 0x40498898895a692894443c44234ea001de1a1a2de64d00d2ecf550917fca8879886a6b70094c4c44433bd2e7a65e1e5e1adc1a187))) (by decide +kernel)
theorem c132 : Covers upper s132 := join upper s132 0xfe0c17f060c17efdfc1 (by decide +kernel) c133 c138
def s145 := rsplit s131 0xfdfbf7f060c182fdfc1
def s146 := lsplit s145 0xfdfbf83060bf83060bf
def s147 := lsplit s146 0xfe0c17f060c17efdfc1
def s148 := lsplit s147 0xfdfbf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c148 : Covers upper s148 := Rapid.close upper s148 (.win [0xf41330c0e307a1,40145680417,115009195243,5715866514204,13980075939,0x5298db4802f844,26390891750,15254188310,47256258791,1382231652124,0x664d5aed480287bc,23345956776] 0x54d043fa49dee9839d28ce4da013c4d400f0c9420e9b2ac2201cc469ef545f7ab3963259930569f6049e74d3a53ce0a63b6daeb8545a6d33bf5ab821581d52eaa557064af7d3ea2901c97aa145adde3cae5ab7d6b92b6cbbb800c003ba51885b3c85cb4b90a615caf69102710fa28119c0a2f8053370861c29c3f48d4f06dfc0408034b8 0xd629acadb920138ec993b6b1072d72571f609139b351b5bd5c9249637288c12c993aec1602cab3724a4013b5d6ed901c108) (by decide +kernel)
def s149 := rsplit s147 0xfdfbf83060bf82fe0bf
def s150 := lsplit s149 0xfdfc17efe0bf82fdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c150 : Covers upper s150 := Rapid.close upper s150 (.cut 0xfdfbf83060c18305fbf
(.win [6356547685612,0xed15301e0ef07a1,500680652833,326789172459,313446642459,263795050403,122070173634,623823190034,0x22dc8f04802f844,1188202836246,1299172247783,0x83ee2451371c,0x13949d0e2c80287bc,0x2241f734802f841,441550926099,0x3fcad85b4003a719,343080634312,619385221176] 0x1fdcc85d8bead098c51f214d5df7779e7cbe3763d03e23c1f19478ba8113d545b8439d63dc01555bfb4ed4ae43c83f79656cf140969c7ce9d0bb858de636d9aca3d693e702892d47fcc4213d1837337b20ce780102afc0902821be28608cdce14ef352277227ca66449a33ec024eb430a29f91081c8e505c1160ab71c5557c46098409c 0x1456969e625e5e5c04037e568ac13db807849ca8e64587b06a712f2f0d330f225c31e65e1de5aa30d403bc4444c4bc01f4c997889787b70638ceef2d114f2e22d9225e2261e62026189)
(.win [0xc15522e783c,0x6108c26e9c77b6078390307a1,10612051179,79599400978,63277920534,8331065374492,37466279587,99857756435,3012150980956] 0x53808499c50dac6237e05fe9bb4bfbf380f95012d248f746b7b3334371207769473fc7cd12e6c822e13f9936c71028f8fa3ee30d48c959c1386886184a1e1b696f0ab8a86223b693314f0e64ad19df78166c16e7eb965bd4fbb30b67ab07554c30ed08a9681ad285167c137e004bd82fab5834660c04c4dca0a3f821d20102d8c0af505a667d058adb91f3b22213c63eb1688ac42408034d8 0x3984aebae49378d2b92c7641fa4adbce5901a103)) (by decide +kernel)
def s153 := rsplit s149 0xfdfc17efe0bf82fdfc1
def s154 := lsplit s153 0xfdfbf83060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c154 : Covers upper s154 := Rapid.close upper s154 (.cut 0xfdfc182fdfc18305fbf
(.cut 0xfe0bf83060bf82fe0bf
(.cut 0xfe0bf83060c17efe0bf
(.win [45255117768641,0x107b36e739310107a1,826300109256737,0x4053b64f80ceb,478387111032850,0xace6e2437116,797538012443415,0xc13c09a848e7,0x1cdc0ae1a0b0fd0792,84284724593170892,74502430566783436,0xfa12cf3f515a] 0x22daa2fa125e09f472f38db24c287502b6d807ee8e82580a5ed39bd9f7150acd63bf961a0dcf67dd8f306109d07e0876b37b8fcab84f3d3397a4ee9b4cdb697b57b9dda536699a99f36316fcf86d56983b82b934f60fd75bb7a307cde0eeffc9a81eea5a03cce1c4b2e0fef86464f88381609ee8c402dc62a39bb8dc1486f671c12a60e06474 0x18ede40ad21e3b99158268d190d0c768301f418105fc08109f8446689021c17cfa1c0830df3d03a8c7a2437efdf4176f2143873e714b417f05f3e8109fc17d081fbf6880fdfc17b0613f790e083732e90e03e7f020bf7d021c10834c51fc07f0a13f7d05fc18021611c407d060c07f09fbd8300a4d4e48305fc08305fc07d0a00029f81aebddbe7d69d3b01ec61db4319fc184fa0bf84fa03e84043d963e8705fc37ef9fba8b080482f6b72e85a60bd2308f01d83200bd05f427f01fc17f01f422c805a9fbf8105f4083060bf7e009e462562b56549d56bbc94e41499dc7b0e2be7cfe13d78fe2001325cf623f830a03e80fe1be0049fd213e7f060bf7f05dc38438c190427cfa1bf83020bd83004ede1e7eede3e8d020c58305f84a66d8fe1bf81020be82fe1be14e12a204283020bf7efe040800d02cb3f810a13f7d01fbf7d0834319)
(.win [0x78710f3f783c,0x1273a39bb10107a1,0xfbb67d7821,1589351550187,872449669138,1175168971030,330163893015,975364049127,0x7e8fcda7371c,54476370195,0x2db27ebb0fd0792,344755638507980,25498194155980,75165632698828,823612232026] 0x4aaee0cdb39e9e63701c3ccb7a83f2737571e61b80aa5f2d10f8c2725fe5d27bd34fc9688a303f5bc277eee31a2855d0d9c2cfa7ab09b7bdb0b0d3f81be5e6f8e343c0c6eb60c11a934238e1790dece7090f7b48826495924eb8a8562410bce228c703301add8720704085fc7c0ce6760870984088 0x31ae4187021c082f5f4086f425d8e213f82fe0c284f61bf12fa3f7f020c37afe14180fee32cfe04083020417f09fbf05ac3f76f62c0830a4c07ee00441aebddbe7d69d3b01ec604013e8705fc37ef9fba8b08d2c8fdfc082fa0418305fbf08fb407f020bf80fe0bd850400193a4b96f3a33f670ddc9013f3d8715f3e7f09ebc7f10181cf623f830a03e80fe1be0aeb4180ee1bd86fa1bc8af81720fddbc7d1a0418b060bf06d43f8109fc27efa0bf830056f50603f81020418109f400eec4082fe0408301fc1810022311))
(.win [0xb42bbab00fb07a1,2252323059745,582023187691,196646471587,919912384450,575373080594,250708652310,1336941622039,985179441383,0xe3da9535371c,0x5fdf7f49c80287bc,0x37e78e9c802f841,0x56e23ab00f70792,71569628010956,0xc457c8c119cc,388023236710748,0xcbdab330515c] 0x8b431349d28217e4fb4aa649718710d2af0115712bdf4a601ceed78bcd27f68afb56b99380224cc6042cb92949475f02633a84cb56ec65fbdf5b6e5476a61e1fb4ddceebfc9e9706481a21c256dda8143865817d8296bf240577f043fdcf20f108a176189011c09786fb5252320913ca14636fc08a66681257970260983c98 0x2551927c21083e0e8c4e2b0f7ca107461174018c90845f17c20f84400cdeca4feb3c735e46f80d9d5ce7c9ac7d022c9273e317be2b9c820f11d49afa392d9c815bd273a6f8c22d8c0610908c23083df283c2cb1796346521727b858890842108c1ef8442220b))
(.win [35375787243580,0x838b4e10f507a1,48716937249,28165803243,18863884226,8486805850748994,36820971798,35693545703,0xf55cc3371c,0x1214e6108180287bc,80276058168,23246138205756,0xf2bc0f663c,3669817779772] 0x4359169846632dc2635ddf8119bf7c80220aa32eb0750573afd7a9fe066d94d85ba55a7c52d1cb09293baecd0c6561bb20bad24068d92929edc84653790aa5e584090ae87c51f311a4e8a0665815b33c67917364f0172ab3a79f6ba6d667e09154b1a235a72d844a39f624c3182d842352c0ff438dc9387e51ddedc2e4040802cb8 0xfe7346e89d997fa1ede225a5ed90c7999798a58755a25e621de2a3489896a7788898c29a219e621e414186)) (by decide +kernel)
def s161 := rsplit s153 0xfdfbf83060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c161 : Covers upper s161 := Rapid.close upper s161 (.win [29486329264188,0x6ce416487477b6078390307a1,26348648481,18377805035,97072347154,44695580950,36127852775,9329278269212,0x89bf23bd5c3441574f384587bc,35524841123,98471014675] 0x61a9b11f41eb18a0b135fb3319a061e495d9005220085357ec8d494503339f1715a8fe19bc70cc2bd21e70ae5b3773123a32ce64a53ae43143fd782db61e06df88943b0e4c5b6bda8285b34066792446dd586a4981ebc834f84c02ea7014d3c9c3f8e7e0803d3e60922700ff0081d50ab2f8416d4222f2095cf300468a3cf78770fc22b2a0805904608034c0 0xc3cb75aa466b9384c444c43c440b1adeed999a65866512f2f2f1110512888889877890cb3ccc4bcbdbb9ef225e2261e6201a187) (by decide +kernel)
theorem c153 : Covers upper s153 := join upper s153 0xfdfbf83060c18305fbf (by decide +kernel) c154 c161
theorem c149 : Covers upper s149 := join upper s149 0xfdfc17efe0bf82fdfc1 (by decide +kernel) c150 c153
theorem c147 : Covers upper s147 := join upper s147 0xfdfbf83060bf82fe0bf (by decide +kernel) c148 c149
def s162 := rsplit s146 0xfe0c17f060c17efdfc1
def s163 := lsplit s162 0xfdfbf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c163 : Covers upper s163 := Rapid.close upper s163 (.win [89372225351911329,98509420577,60907392235,4856154003,0x3fb6874802f842,7516928415561796,27913424102,21598073110,7789858081004,0xefaf81148ec,27632612755692,0xd17a6b148ec,0x9d2f7b80eac] 0x33d6492bb857f21790b2b0855db03ed7f9fbe7a2030c7cc766f80bb209aa7e4e95ba67cf7042800b8b3357bbe57736cdb4318fd88355326689c8f5e15311f78aed4fbcf691cb7daf0c5709c3fae305f06240572607ff2200f060251814f1067271432633694118005002051450b002107067dd2c23714241706b650435111a20b706608030b8 0x11b4f83dd18c62e8486743a1084210945ef1a2917c5f08c5d27400515e58d19485c9ee2138f7be2e8424f8be2854210842307be110e3d0845f17c2317c01e207) (by decide +kernel)
def s164 := rsplit s162 0xfdfbf83060bf82fe0bf
def s165 := lsplit s164 0xfdfbf83060c18305fbf
def s166 := lsplit s165 0xfe0bf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c166 : Covers upper s166 := Rapid.close upper s166 (.cut 0xfdfc18305fc17f060bf
(.win [0x59a7581190f507a1,8698955659297,2878033366251,0xee2ece331b,4414661031954,1240141099286,3138352461595,80171767449836,84625380100332,0x696e42c4048ec,0x4c77690d0f10792,2728619673544,7550598383851,0x2b7091626da81a85158] 0x5136eaf2f0e968d0b63068e040da7b46c6138f0de360543c8ff2d4a88782bacbb8adecdd66be258e8ef3ecf34e867dbd7d2cb60dd310256de09cb8ee8cfa751b7361204f2a392e7eef21740270c563ebc016206be4b120fed27d14812743090d1e24900784118b14d9aefd0050fa470a1196141b5e84279b21953271064588c301f275ccf50423b4e92060a8489c 0x194828a182275f7e0860784fb84504304303ef3f0c245a41e82185f7df85e8a000111a279c2a291acea580f91e81f7df8e086089f801a4140e4504cfbd13724460daa28a086185e7a0820470e4fc30410c303f13d0045e47df82185f7e27e18225413efbf0c0f411c303c37b01f7a08207e08e17df13300ec2ebcf450c8d4710178a9e2a2a59a61b89f782628d)
(.win [0x88a0a13b783c,0x9205f7a50f507a1,34529572897,497451535595,186512061211,474307102627,0xb17ba77802f842,246736056598,132657985307,0x5fae71b848ec,0x74ce61b848ec,60606757488876,79508478472943681,65159169992,1375090274360,350076668139,116123324762] 0x1620d0ef710c593fb08dbeae7a360eb02fdc6c99a42cce335979179f69a85daa41e25340d5a8482b1062ec838472a413935660dae43282d9b964f0c758e73fbc0fd05a795109ccec03f2ce3d8e91a261b5c0d244b52e52909fdea71d0020fe958ddc48a18769951c6bd29854224090078208b1336b68a186474e117e8a186c53260983ca0 0x9c0ec96c7945759352496e30e540dcb5bcec37f236ec53d8ab88ce356daa6003957652bab048195d72d5940382476595d7022108)) (by decide +kernel)
def s169 := rsplit s165 0xfe0bf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c169 : Covers upper s169 := Rapid.close upper s169 (.cut 0xfdfc182fe0bf7efe0c1
(.cut 0xfe0c17efe0bf82fdfc1
(.win [6647808096316,0x3166aa772312d4dc569eb9a7b07a1,237446527009,291150302443,41429578523,88836081571,199697659922,0x18fb47b3db2dce24b91a7446f842,808181905179,0xc9079a4548ec,0xa17858c548ec,0x1341cacb3db2dce24b91a7446f841,252483274696,1425474285624,617601370347,0xf9f7b332515c,0x967b3c2515c,0x6c387032515c] 0xfda8f950b0c8801c9badb579d195980d315fb1118d4b9959edfe7d8c0e6376e5e8baa43ecbe398c19cc6677ddcee6f538bd67112560049b30456500c0c1f8269a76cfa00d4af51eb51015506c8f30c73ad788e4b00a0b504a43708aadf2032f5047ed710166f4424ed1c828f08316d006d6b0460984090 0x2cc4e579a5af55190142f23183e11839d1963279083e3183e308bc91ca73def83e3384202666462f8be0e8b67017382318c1cf7bdb290a228f742107c2717bc1660939d18c1d28cd867783e0f746318ba1202612f2c68ca42e4f71214108be108c1f18402420b)
(.win [71170196327660,387628587120700,0xa29caff72312d4dc569eb9a7b07a1,1604252760097,1888978799851,26959443986,0x29dd79bb3db2dce24b91a7446f842,1816224151323,550904053188844,507610789136620,0x6e13eb372312d4dc569eb9a770792,0x4166950b3db2dce24b91a7446f841,1597244245960,6520647675960,5727572265195,620376672588124,0xeab7032515c,3614831956243,498537040336220] 0x2a4f8f5aefc926139a26c57c9a7c62420291174cd8c06951929acaa0bdd6365a6506716240bbd4b1539fc6c835bf66b25da21c2550ee39d2f88dfe78a495b520fdca4536ff351561240cc7dc832569f0a047f6445dedc102df7830fcfd00522ce04d437c187e61880475930158e63070a8487c 0x3ea83dd074613839b41808a5294212731d098293109360f9ba2ab43f84083df2841d2945a3ffa45f2841d07b9f30e26a72bcd2d7aa8c824a1cf745ef84a0f749154a8c60f8460e74640f1c21f14d29a760b3024b1f07c2117ca31764e8ce7bdf07c67084261c28c5f17c1d16ce089ae35ed6c67393a1110939ee8420f84e2f78209d796346521727b82420f))
(.win [273090611137,0x25462abdd0f507a1,6690430220321,2254947486955,471411853250,0x17807f3db802f842,606052774166,3932265789211,0xee2671b848ec,470780697659628,554970378160364,0x6ec649e50f10792,0x9aa3adab802f841,5104279357384,5789966430264,1113588500715,628635205652828,414672551432540,0x7c853330515c,0xfccd2f5113] 0x88e52bfa0f9089e63e60287e8df24fa601f6eaec94a4a071c6d162b842c6fe497fc1ecd6d431f43c36032be06054f2e7fb622cdfe97ee94d5c079553051f4d683797b00cd80591d895d0c509502e5c2c97c045ff1eab4ba91c598ac105b4d3028870831b8c54ca9fc900d9de40338ed1460a84880 0x127b03df074212841d20b9dcf7ba107baae8440b2a5294a908d7e20c0c258d73e518c2728b03d383e3283e337c1ce23b9ce8422f7c2507c09a534210845ef8be117c0e918be2f83a2d9c0958b35ed6c67393a11247b4f7be3074271838ad043e0f746318ba129a5d107c5f07c61174433415e58d19485c9ee01af4f7be2e8424f8bc2620e)) (by decide +kernel)
theorem c165 : Covers upper s165 := join upper s165 0xfe0bf83060bf82fe0bf (by decide +kernel) c166 c169
def s174 := rsplit s164 0xfdfbf83060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c174 : Covers upper s174 := Rapid.close upper s174 (.win [0xefc132d783c,0x256fc2b8ce0141d5dc87707a1,21764995105,15141178603,49368627218,2380087496428,4813109019,996973758700,4478893574380,17800957603,79101522195,4492857602396,17517998098] 0x6e320c1ebec77a52d95c52868e67a59c112b3dd7fd776d1063814c28907ae65473590a709f89a39783cf13e6c8b4337dad3accb5dc77bf1e414c7e8a597a775b4425b875ec69d3671ab68c96f0f5fd6b80621470452088f7841b08602acf11ba70641e44bd7aa442b48e1f884e1f91067412b9a1040f61d7dd085bb8a7fe44133e197210c608034bc 0x4549ce8c60e9466c74528c2108bdcf8c0145e58d19485c9ee988f7be2e8424f8bc2e4230849cf8be302ed08bdef93e1184016206) (by decide +kernel)
theorem c164 : Covers upper s164 := join upper s164 0xfdfbf83060c18305fbf (by decide +kernel) c165 c174
theorem c162 : Covers upper s162 := join upper s162 0xfdfbf83060bf82fe0bf (by decide +kernel) c163 c164
theorem c146 : Covers upper s146 := join upper s146 0xfe0c17f060c17efdfc1 (by decide +kernel) c147 c162
def s175 := rsplit s145 0xfdfbf83060bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c175 : Covers upper s175 := Rapid.close upper s175 (.cut 0xfdfbf83060c18305fbf
(.win [63020757634284,413024996588,430930790337,56028788769,145462070507,340753330971,238519810066,77349285670352962,0xbafae52c711c,0x1d67414b802f841,0x81d77e50d90792,120449533896,755699052600] 0x1b8223530f1483c868ab2836083a0cfd269cc356146aa272b4127f2f289a534f5086f3ff6486d9347df0fedce0418a5a2208cbda9e14dcb20fd14576a83e1a8e873fbec401bafe697e10ca4c0e11b0eceb850be61df93d2e0ef6e4e305661bdf60426342183e995685ff7afa2e4d44df0814b7001f2711e2373fca88104c270da9d235050410e2e1dada430983cb0 0xfdbce5aed91bdedc596b6ddac28091c8e58eb1a99455b9a74d73792492c6e505a04b264ebb05c612575cb5c0a103b6575f6c22108)
(.win [1153553889340,35631624213,32717762578] 0x19eb121af52f4b0f2ad6e67a97d995a14cfe72f18a22d3150ab41dd3ae4f0f46ea43f1715be27d4bd9eb258c25820beea756bd1376d1ee253f502f9028168c5b320aeeb25a4b2f0928ad1b54240681080 0)) (by decide +kernel)
theorem c145 : Covers upper s145 := join upper s145 0xfdfbf83060bf83060bf (by decide +kernel) c146 c175
theorem c131 : Covers upper s131 := join upper s131 0xfdfbf7f060c182fdfc1 (by decide +kernel) c132 c145
def s178 := rsplit s130 0xfdfbf7f060c183060bf
def s179 := lsplit s178 0xfe0c17f060c17efdfc1
def s180 := lsplit s179 0xfe0bf7f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c180 : Covers upper s180 := Rapid.close upper s180 (.win [3020807764028,6287321571002273,4989008048924,4903614116636,484575201,0x84d5e4b0007e8,9946685247063828,0xd3ba28a271c] 0xf1ee908594a89f600bf0ebf31d738cc5881318110a34b755a1f39e429718d862b492bfd68ad2d08b672e8d1f5ab4867cf2c1367110f7f875cb37d9f79a66c2315c4327ecc1488baab818a1457862883002ae57c8f7e38747e775bceb714fce99d83aa5f4d95039967bee3a2849fde017f53c32201c1106f641f803f50831e8223571190c4b98002955240782cd8 0xd92ab6ccb292dd9566e49414102) (by decide +kernel)
def s181 := rsplit s179 0xfe0bf7f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c181 : Covers upper s181 := Rapid.close upper s181 (.cut 0xfdfbf83060bf83060bf
(.cut 0xfdfbf8305fc183060bf
(.win [0x93dfcd6c0e007a1,290607926507,85082479096604,25936572543772,1177679038440,135782232088,331154665273372,0x6765836c0e40734,0x2d98b8d8802f861,0x34b43658802f864,434994628839,2328730674969,344357816553,1261170396390,889441579286] 0x23b5eeea0b8a6c8d63218b8dc4b9514c4697a71a6a3eee922ee34ff505993201a6f4bed4a4989e9ee05fe6f2a2276b77846be003352061ee92d7b92917bcf49c99281f71b43ac8fa0eb83f4205c80babfc81dd3fe923904c99a341b3434ad61ceddae8cf75449314451e9545081399d4619f82b44880cd0b8561f885f21772ab230c567310609840a4 0x32eaa6a786aa86703483330ae1dd9a8299e88899898a5706912569d9aa5e20ba828888679a598b86721e1e22621e45f6ea877a9776b905efaa5e66dda21c7fe6969998a6a6806aa2a1e225de2602418a)
(.cut 0xfe0bf7f060c17efe0c1
(.win [2173575526460,0xd3b7290e607a1,2153347105,2926261019,808388584,4807225368,0x85d9910ea0734,789352309520484,1350903577,6110736662,4475823400764,1771270973244] 0x52e9c21082d70906188170d6ee78719cf2ba67a9a1473773537983fcdffc72a8bbaab75092297998d74ad598ec152fdd637ee663ca80c39aa94242a4a2f9faeb92525ed093d555f9dbc9347a1ef40b61ef1313437d13b700270137212a333e2e2af630a002f056fc026a4ea4282c60340406828c0 0xc10b0f6b2f2f964969998a6a68184c4b53bc44485261e1dea25e012184)
(.win [0x2ac235b27ba4b32783c,0x1e56a5e0e3ad1810e607a1,0xd2eddd9032cb2e731c,0xbe478339549787018,0x2c3570e2d170da10e10734,0x98f8b0fed503d2802f844,0x1c180af269eb66802f861,0x60fd1f33040272802f864,0x75b7b36f838d82719,0x6f27a57e255e248e9,0x2a0fbcb02aaad0ce6,0x1eece3768ae9a7116,0x534110d67bf370de6] 0x31a724e2020abc31066b7b3857df6d389a6745fafdc77c49156ed6ffff474615914afe5ea79b45f049f9b42bbc9062812080f48a09ec6a799bdcd937d0f8c485becd81d7e495b9a2253920aab5a1d37bf77c3c90fd201549594b4906283426fe39e7efcdfda574ea38d4b03057abb0d10d1b9fab6eb114009b1b3540bbf4087a3c7b3241a96dfe24f2f53ca4dcd9eda99c12d7071a5d10499dbc8f22dccbeb49cfda3599348187d3d886dc217b52b9f6fae8eb3a7b0507bbcb98e94422bc1ae266f48596a8a4997da99c6dbe3a92155e192f84cdd426a19a84c85ff0fa4fc2f401eccdd6fe667a44cde1992032b17c14b1db09ec2fd14b11341bb9e537e3a10c3046ea5855341b7b2bd7f01b80bb10120812dbf5a3d12c89bb9e2303e24746a31099d1f7496c6ba53025288fb3fc366f4168a8bd 0x81df6514cc8bbf9d458081)))
(.win [6324694710332,0x8cf3370da07a1,30068930593,7513518875,956499606374376,668226314956824,0xf2db730d80714,5636449999452260,17461228311,3353480083228,7243378276124,0xa1be52b711c] 0x2a7811b95fff6821dbbf01f455db1e727622e79e259f1fc29b087e53adf7453c93e748cbd820b4322f53078ebd8e2c9ac39b77c1f0c14e229fd3516165a1fd8158e040dc62a58c22304a520127c107b926d751be7e14a230239280a832271f8336540be7bbd05d0248f8360d143e608d640136255884306e845a10c60682cc0 0x2e9a37ab6bda1476376aacb955b66594a168e4adcb3f96559b9255f3b6575f6c12106)) (by decide +kernel)
theorem c179 : Covers upper s179 := join upper s179 0xfe0bf7f060c17efdfc1 (by decide +kernel) c180 c181
def s188 := rsplit s178 0xfe0c17f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c188 : Covers upper s188 := Rapid.close upper s188 (.cut 0xfdfc182fdfc18305fbf
(.cut 0xfdfbf8305fc183060bf
(.win [0x7fdea9d2e783c,0x53f4ed770da07a1,2216575251227,414862118187804,97696286689,9303898392552,0x730b64570de0734,0xf49703e8802f861,0xe6204680802f864,0x2e1e5c00fa802879c,2871168349979,0xc59e3c608eb,0x4331b67a96e3096b8b054c864,0xc6fb3ee70d91714,2140211907813,446192841237] 0x3086c9b72cde6ccd9c54cb45ed4f895d50ee65c21ef59709580c97edd21cb56e46f38b5d5fcad8ded91d212f1625c38b861182acbb0ce26f4d2e80337ccd399c2a812f5f056c0576fe607ba46211641ad44c0618bb0b7ac7da08c370a8eed2c93612d1530778ac2a945264e6677d968a140a2e4b144836885656194ae73383c695499b6fc082a89a97a6f0f5965ca8940a848a8 0xa1c339f0839ef936310e5251949ae7c12e669a4713e128463383daf5e024e8c20f7425374159c84a0f8465074def826290845d08c9ce74c83e441af849cf7d5f2ac2e4f8c6308461173c26208)
(.win [0x9e0d56f945dc9d2e783c,0x27956bbf1b1b71f30da07a1,0x23fdf0d247729d2b731c,0x59d41c7f61b8326b4407e8,0x7ff0f4567f71f9021f018,0xb3d209a7dbf57d70de0734,0x216d45650bc725d4802f861,0xb2c2d5754dbd99c802f864,0x70f93cf23d2134371b,0x849088bf823c0e08eb,0x792210559f136cc1785023c864,0x1a6614abc7efb11716f12e6ce898bea22a05d1714,0x54a536cdc8e919c0,0x4dd80690d7c3266b410de6,0x22f93d3487a2c96639] 0x13ff29117985d9875f8e9031499b28f6876f4cfa0faa258f6494897e4e49f22dea7c92fce10605f1668bfeadeda7fa6179a35ae1f3559266a9d62044ec390be546da0bf2304971c77577bf2d7ce837b290e6c68bc93d72a629fae518e834972b8aa6a6ff9d07b616fe140bb2966b22931b5d663eb19a30c8bce421672730d635c241d7b4d730560a5e60e36eb7b9ecf5a3846e2e9be004c9808607d41860153a5818224579bada24d7815ef3a35a4301c8a79744e83cf90f5f6cc501dc0cfec30c899db004d3a98252b593856e10f30cde460aaf5ef0b9e9581cb3b0031afcd366b3bae5429446ab13e24d181ae72e0aea9e3f4161950f11290215750118867855d9ad39bdf1b16a010b89e61897b0e9d58d2355d4831f83c9784174067433d8dc916f739a42714e3bd7613e69e2b116b47d0ffae5dce5190b8b1 0x40575e356ce03b6c9654c60101))
(.cut 0xfdfbf8305fc183060bf
(.win [286137653295164,183962531873,68839541995,389944772584,0x3952da5b0de0734,0x4df7da0802f861,0xc830660802f864,0x1dde1c00fa80287bc,111504668443,1377056327915,3734344853052,23868914558524,0xed69d2c763c,368860204261,201659544085] 0x56c930901d66d581ba7cfd35381b6048c764c822cb830275bba0ad9d529937cd7c80bcc9673c28cd979583c5804443f910f8c152aa2290e516ffda57cc3f4fed89af41a698f6272068a52dd934c5a0aeb30c4543410eae52411decd5476da4bd2a06e8c0038a303135fa2e0c813f2e30d3fc62eb4450a2002a269a106c21ace42cc78032784509838b0 0x3b6e42318c2317c9cf0371cd62c3314d15d41b43a0ea35aead20c16f10845d08c9ce74c25e41af849cf7d5f245e118c2318c1d183c1e206)
(.win [0x715a3a84e31d2e783c,0x5a762090df00ceb,0x41734d29dd966b4407e8,0x254514b4c9077f0de0734,0x123a92892c9bc4802f861,0x3aac765d874371b,0x945f7e2df94608eb,0x27ea82a5804c663c,0x939b3dbb19d2b763c,0x49e36360ca7f9021f016,0x75f01e044cda30d92714] 0x5a8d7a7b0966f1ba511b000272eb2558c24dbf72c1ab7b25c534097c081316e2a1c494189abad015330829dcd34e62364d1ebfcaba5cb494ca2891ad4777093b6ef7a331ab767f7109121c4c85fbf15521e602b8b9ab409b3b20b2327073a534c0068f4e65a79c08b53a9077c1ddeff71ba6afc1c1153fd02f58f77f8872e87b850874087b28772702b0645922f5b2a3d62dfe3aa7ef4869dee8ed56504e2507afebae6a237139399b1e763984a3902c2f1aaf2ac31bce552f98608a3369c884b5c47569841cbda32fbfd9e798520992b5bb021e9f93fd3f718e978723c2055ccfe1ac01854f2153d65a1fee6df1f6a5c27f664e4046e2f356770c3395a2f57003395a2f5718181e7dc3f5ce515094b5 0x9c8ef726211313132f2ee0b9a7f4401a1b155b72104e182))) (by decide +kernel)
theorem c178 : Covers upper s178 := join upper s178 0xfe0c17f060c17efdfc1 (by decide +kernel) c179 c188
theorem c130 : Covers upper s130 := join upper s130 0xfdfbf7f060c183060bf (by decide +kernel) c131 c178
theorem c112 : Covers upper s112 := join upper s112 0xfdfbf8305fbf83060bf (by decide +kernel) c113 c130
def s195 := rsplit s111 0xfdfbf7f060c18305fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c195 : Covers upper s195 := Rapid.close upper s195 (.win [8679081998428,0x1f3959abf0c9dcf9707a1,0x94c603021e829] 0xc3272e5a3fa9f6062660bbce5ea5a961349d82255186249b8777bb5256a80c6f956d4c0be18fd045720c6d895e6eb357c194f6ef1d0c85518b5aa72da5faed0bd440832b557102c630484154210bba287042cf08159b2214d4813ff0a60803084 0) (by decide +kernel)
theorem c111 : Covers upper s111 := join upper s111 0xfdfbf7f060c18305fc1 (by decide +kernel) c112 c195
theorem c107 : Covers upper s107 := join upper s107 0xfdfbf7f060c182fe0bf (by decide +kernel) c108 c111
theorem c95 : Covers upper s95 := join upper s95 0xfdfbf7f060c17efe0c1 (by decide +kernel) c96 c107
theorem c67 : Covers upper s67 := join upper s67 0xfdfbf7f060c18305fbf (by decide +kernel) c68 c95
theorem verified : Covers upper base := join upper base 0xfe0c17efe0c17efdfc1 (by decide +kernel) c2 c67
end VPrice.Cert2

namespace VPrice.Cert3
def base : State := (31,0x8305ec182f60c18305fbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
def s2 := lsplit base 0xfdfbf7f060c18305fbf
def s3 := lsplit s2 0xfdfbf7f060c182fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c3 : Covers upper s3 := Rapid.close upper s3 (.cut 0xfdfc18305fc18305fbf
(.cut 0xfdfbf8305fc18305fbf
(.win [0x3f01fe702185c6,0x2463ded0218783,7227019220711478,337093459314620,0xb23efe607bc,21680741287868,42554329406924] 0x19921643e77ef0acad397f5171b73d3434785f766cd7614764664302568b07dc90f24f2723bbdf91a9eae91334ba18d1ce62f6e8f1ad57fc410aa10b16ee232e26a3e5445802d8f5bff255e490a91272d5855e95c2adf292b8a4620a34260604dd8a5350c92a118ec6117b9ac36cd79b362cf3988f98f0e31d16496d88d56eeed374d6a30983cb0 0)
(.win [328201668038,0xa52aded0218783,0x6ef28a896f7833,1224248358966,59243435001788,0xcd57efe607bc,756584005371836,0xe75becf11dcc,288707495140812,85104615993,93888734065212,0x7f28dc24723c] 0xf9cf98598b4333660f0f6765b054d58303bb81afe6c0774a721ccc5b3ceda29fa9cbbf926bd992256f0114b599b3445451acbc163ce08b92dd9370dbca87602dc5d23dfa7371d75ccd0d030d24b00f19ed5a3b8618a1c2ddff5bbd1f55c021911ecbdc03f2a1840c4452ec0774eccfa29d68f9e2734818ca6a5d0fac9f41fdcced69f67bbaed1afa4ab252ce32402b1214c067e8522a36a93b3f588acb44409840c8 0x208d92d71d79c0a9154ecae2d022102))
(.cut 0xfe0bf7f060c17efe0c1
(.win [863569350,803650816407603,16142530614,7301124786124,1570614151100,18424082335676,2222529990,0xa042ca5623c,0xa6dafe4273c] 0xd47fd7e5843f8b94df79d9afbd1d1c5da698baaf585856481300869bc07fe2b5a7f173486ff151bf141dbac28a528c280fac30444d416596fcdb502b392b967000a637c6bad5883de4735ceb3f5bcc4e17082234d5859085a320e7232ed2348888b7b1b045d4f9f8c2492aff42c7d283b02df092ae12d44406824d0 0x10953b2b8b4c757647639012102)
(.win [0x4f9ceaaa32665ed0218783,0xa2a49c49e2632a896f7833,0x9f2bd096ad7dab7836,0x10d8edc2f9beff0e207bc,0x34581e683612991dc6,0x2895a192c0a41825623c,0x3decd7c96c2a411dcb,0x597672e94c2cd02734,0x3f49bcc1bcfa08273b,0xdc5a17629d9c25844,0x344326dc949de27844,0xf1dccf9a1ce069058cc] 0x2b6049431cf80a4496c8e7e6c4c20b169de8b74617b35183023a4686fdf9bf01f20455a68e4f6ed1927b728d36fc40fb8461f80096d6e052585000235ab516cbf6af5fb756d6ecc35f7d223cef143fca61428deb531dca231acc54053e10a961470a5e6369fe1d3166d751c43cc206c4ae2f3035260793d4bbbef28c77fbaf3f37de2123ed72b2706862ae0b8b28d75308bf41657b2874cd815dbd141d10a6a680f700cab07a890cb200bc95cd3f0d14cce3ab83f8b19c852d0d2ac4b1311aa46227bad747683c5a4d918249b6e08e935c0fa18ad7af393c222883d07e16f085a455522e1a9a6d4d6d6cf4a8e1f5e4b653abe3a7c624bd1739fe5861af1f44b6e48fa860f3b546387a71d19c471238398228b5c7ac62ce1271632e069c6a38888ed38eb2194d4b8d9097e3fc8115c4d649225f497eb66bf24a1bb5fcc8234eb7afb25190bcb9 0))) (by decide +kernel)
def s10 := rsplit s2 0xfdfbf7f060c182fe0c1
def s11 := lsplit s10 0xfdfbf8305fc18305fbf
def s12 := lsplit s11 0xfe0bf7f060c17efe0c1
def s13 := lsplit s12 0xfe0c17f060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c13 : Covers upper s13 := Rapid.close upper s13 (.cut 0xfe0bf7f060bf7efe0c1
(.win [0x644da2f02185c6,108475713459,752908240826,0x39c6a2f02185c8,349572924011064,19132483774012,0x67a4a10c263c] 0x1e136b69821ebdc46617cdc655a5af8243f62fb5881be79c2b3abaccb951424b36f16b414af5beaf49029ad15d767c3013f521a0591e509b44bbcf270ccf16bf21f5c1238b3d5085107ee78401cf8e53b8dde062a4b22b5ddfaa8c3941b5d229a0d3c5fcdb409aab7504cbc82077b72a1458207cd14660983498 0)
(.win [0x85f882f02185c6,66642606131,0x1b0ed0f49f77836,0x8e3fedad07cc,2448002123706,0xb5e2b19c784c,0x897e6af02185c8,0x35817f49f57238,62289238218,0x6b83edab1dcc,492295956021,1142043072709] 0xa9a5db2d63e89bbb646a938d8ff1810a4fe7f45680ffc9d4a94e1bc3943bc3149dbaf325e82b41e93bcf825da8ba5e5cff10f34b8a845924912ea5d2d8e8e4d7aeee990e3a640e6e64c14245071933c41c144cca7e1b58da1c82877d5b398fd942c0632c609ce9bed04811b0aad03e580128df9a7aea6645670c295f8e8d255fb362819b0c6f2e4944f649cd4249869fc38aa4e810aef8c6133506081b48b7fb2005770c609840cc 0x2bc16595e8dcad0c49148deb422102)) (by decide +kernel)
def s16 := rsplit s12 0xfe0c17f060bf82fe0c1
def s17 := lsplit s16 0xfe0c183060bf82fe0c1
def s18 := lsplit s17 0xfe0c182fe0bf82fe0c1
def s19 := lsplit s18 0xfdfbf7f05fc18305fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c19 : Covers upper s19 := Rapid.close upper s19 (.win [0x46737702185c6,20783171514,0x5f852ebd431abf962e43695c8] 0x31c5acb06b65b1ac92f00dd9a851ea4873df40eacd976fa401d0a00908a172d8f1f0e25e8a283c192a88f31470a0cac42962aef7586f40baf775fe99d1d94d7fdcbed9d01a3732a73456a60dcf2cbfa680022826bd83154c28a51feb3db20888cb2306828a0 0) (by decide +kernel)
def s20 := rsplit s18 0xfdfbf7f05fc18305fc1
def s21 := lsplit s20 0xfdfc182fdfc18305fbf
def s22 := lsplit s21 0xfe0c17f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c22 : Covers upper s22 := Rapid.close upper s22 (.cut 0xfe0bf7f060c17efdfc1
(.cut 0xfdfc17efdfc18305fbf
(.win [6915098054,3109160835,0x5ac0950219144] 0x14523b98ca9a4052c64e10c8a6767b60af2cafd38d6acbd3c3e9f56354bfb5d0292fd4daa38835167a5d7f3a929b03a11c559c887870a6e5134b3b69c004aed1da5f9539378b85930fe216008c2fd15c0c1c2b9ed03fbbe5cdf731028b3ccde897c0bafbabfc9eeaa92428267a5b5565e81ac33d555f46366cfb3721b3c888a35a45036201f081e967cfc29be68190c606824f4 0)
(.cut 0xfdfc182fdfc182fe0c1
(.win [3459034973638,0x8b908299079a,36506313754515,47143535401157,0x17928dec3422a633f6513e43695c8,55789129070627,0x67e3f34df7a2c,98205991729190,0x27914623df271c] 0x62835e8c2d218f8bc662ce720c0b6c1c85457fa220b50d13d6cf9c6cef15e8e40394d29cf303841c9272aeb300e66ff90cd7c457b6ebb18fa721cfe6e2de01bb7e2de29bbcd9522a85535ccd17e9b4807c067b6737cbc54fe37d9609d2f55efc5b68436837dfcbfd19495ee07af0c7014f6a26ad12cb58e669ac13c2e932921b74c60243c181c65b1a33cb09aaff086d39de348ffbc3c24a0793fc141607621fa88a71a50d87bc952ddc2bcc86c83f182383665470d058b0 0x1dd3f038daca5b7c4c8656ec92c8c2e102)
(.win [0x73402b1fd079a,633229603047315,832624011663557,0x12fb2f7b58688b888c43a2c4b26169e9f9763c45a95c8,621147111585827,0x8a330634df7a2c,0x4a8a2ac4c7826,0x246082723df271c] 0xa7a4fd082611bcc4f526c0b34cb1da519516170ad09c5d35f3372d91278ebd73ac8a22026ef3a2508d4312dc9cbe2a3053654b3055eb2e7a750fa11dea69d1ee3a63d5f10dd7717f45fc79c66b58aedcae750beba14a6853f47dd039badde64f7881e9d8d04911360d5b2ee8bc1a4e6a545c780861a656faf084a8a4f6acbdc60c700bbf57b41501ff2f2921fc018e0243f8031c65fb92d3cb05a336708619e27e200e73f5c20cf76ab3f3904fa8b7e21fc018e126d2b11e0898b4c5f92a04bc46fa91224afe6870f068ac 0x19020d038daca5b7ce90ac56ec92c8c36102)))
(.win [22798694454,6825904058,11926665219,25216374981,0x76c32bde529ec0545e43695c8,226176670156,2614816037100,9451699198188] 0x6f11fb1be872767b22c338dfd6fb1455d7f4f4bd005068a33b3f6cec77e70ecca3150bd12b82680aaeb60bcaf0da761693a99171549e073b37012017e15697626dc52a83ab46f8bbc71759a4a28bd24a7abd391e0a0d799bded41b8f7c8f22941379a97c193e531872518d4225bc4c490e534be7ef39a44cad6d2c0406828cc 0x1cc8bdcba2e129485504ed9195cd145c38f7bdcb9b9f28c648d941ee93a308401917b5aea2db3a505d084e116d5ee7bc12206)) (by decide +kernel)
def s29 := rsplit s21 0xfe0c17f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c29 : Covers upper s29 := Rapid.close upper s29 (.win [2592998854,9722492982,9513207738,1431722058,0x17782034cac0bcceeee56f83895c8,2564977924556,581011315148,0x936a6f848ec] 0x4cac86dba35ed07e1f711f393e902136afcb6a4c8342612cfe550166647dbb32c3fe524a4e3b49708b90d98dd5295ff07d104f033ddbc7aaea4fd358d93d56153d1e451e074c3cb20f9f74e0d3e722eff720b7dd214e480b5ee88f3a3340f7e43a74cdc82b8133e0240faf09ef1a69a10f44a8806ab0945a12044406824d8 0xa66ca0f749d184201c9d3df14cbada2c10202) (by decide +kernel)
theorem c21 : Covers upper s21 := join upper s21 0xfe0c17f060c17efdfc1 (by decide +kernel) c22 c29
def s30 := rsplit s20 0xfdfc182fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c30 : Covers upper s30 := Rapid.close upper s30 (.win [398366242870,520231258042,116781773368,484116371,155372050634,73612744901,0xa75dec21dcc,3746066999] 0xe74ce818cde39ffe213fdb64543bd04309072bd44fde52ce7a344556dc184ccd5130b95c35f02ae5093041ba3d3f972c8f04dcf8f3fc93fc064358b0c3b110124b14f30ee0e1a1a1540c465d6b36cc036ef0287e478c25888c5f4d2bc8285e926bacdc0c372666a2478b78f0bd7e9df71635420231afea38b5cf2a5d37e7e8e6bcf19627a5b71056df4d632b81f46829af4b693b2860efa08b24fc5e90d45ec5f2346f0309838e0 0x2dba5d55b0d6f30822221a21dea6418182) (by decide +kernel)
theorem c20 : Covers upper s20 := join upper s20 0xfdfc182fdfc18305fbf (by decide +kernel) c21 c30
theorem c18 : Covers upper s18 := join upper s18 0xfdfbf7f05fc18305fc1 (by decide +kernel) c19 c20
def s31 := rsplit s17 0xfe0c182fe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c31 : Covers upper s31 := Rapid.close upper s31 (.win [0x432c9eaa3b7836,260789327946] 0x1bf1752598f177ceb4449f53710d9ab8b2e29002bc377177f1f815aa46449b5cd4507870cf2c11288e1b39ef13b2bf440ea33e08798029a5c39a3852ec1eb405ef7d579c4ce7c5661d213c5fd72ecd78836aaacaa88ac44732b591883f0831b94308d0b0a77eb0359641e0eec2192d0250c68a10ca260614102e0108a844825a5d00feea10ac39a00986823e61b524ccb06ac0659262c6321c0bdd90a215e0c60903cd4 0) (by decide +kernel)
theorem c17 : Covers upper s17 := join upper s17 0xfe0c182fe0bf82fe0c1 (by decide +kernel) c18 c31
def s32 := rsplit s16 0xfe0c183060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c32 : Covers upper s32 := Rapid.close upper s32 (.win [0x544342f02185c6,0x5d35e749f77836] 0x22fa713366543ad838626cb4f31a6e16c94c21ed28bbd708d8d120b89569fa54c803b886be2d2c08a6ad3a70dadb9151ed136faa156a3b058d0febfb7fed2f6bac9f93d6ae8a484862591e44d543d6de6aaf622ce6605b372851f3620b06f928f538653c613da6f6878326af2f818cfff9b0e7eff000d64850b47f26fb39a46fc7b84a28450dc71467a71a4c28b906162e1fad9e0a7e7a1c0e7a48c88cd621eef2b01b920ba6ded5d54468c62d53b720602b94617d4e40983cec 0) (by decide +kernel)
theorem c16 : Covers upper s16 := join upper s16 0xfe0c183060bf82fe0c1 (by decide +kernel) c17 c32
theorem c12 : Covers upper s12 := join upper s12 0xfe0c17f060bf82fe0c1 (by decide +kernel) c13 c16
def s33 := rsplit s11 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c33 : Covers upper s33 := Rapid.close upper s33 (.win [34353029678534,184158083,34049160763466,179533827,333727206860,333727160524] 0x52a06f82b629e2fe40d1d4ae22ff0c81defdba9d089702601e0f1bb45994d00fac69933f93a46c558985f1e56e3b9a78084ef0c318031830481878 0) (by decide +kernel)
theorem c11 : Covers upper s11 := join upper s11 0xfe0bf7f060c17efe0c1 (by decide +kernel) c12 c33
def s34 := rsplit s10 0xfdfbf8305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c34 : Covers upper s34 := Rapid.close upper s34 (.cut 0xfdfc18305fc18305fbf
(.win [34663004211,390024886326,0xa85f4cf307cc,0xcce1a9896e07ba,0x855c0692784c,4380976766412,0xa078ca5723c,133347478985,547663405625,30184710348236,3590971203020] 0xfae9b7d11685703623b10783de94eb6d9169fc1e714985c0be48558f651456f981f83793d24d6311448045c046162278009d63fa638fa70e582652f44f0a6c63d40f4f8fb99f3531bc40f86cc271c6387e3b48d8bef1e25c2c53bc82570ded373a86650a91b2666afa55d2f0d437ac21d20157ba64cf7731126cbfb68002470965908a684f9897dcfca4b80cb90230c95be424440983cc4 0x117b4b757728c1c101)
(.win [0x2be2ac609d237836,0x5e8ae46bb4cf307cc,0x39328723b349896e07ba,0x121919436ed37833,0x8ef3c624965f3ed1e06ce76c53ec55ddcc,0x762f1484f8ca4623c] 0x468c356577f0e114175bf864d111bbdb42961bd3369e28ff48ea6283165388a69a02d8974b7a703b70708bfd4e679e470bdb8568dc68787122df6b8c01269492f6a95162141c0ed5bdade5d358a5a0a9ed0f0185beedbbd763173b50c1edf3df5c422b74089fba7cbb15742e3fae18781931300d16a9e9524220b5c50e8a9a0b133be36eee415aedf157e95b8802e1883c02f674797af6eca0f3ec1987f45d3098a1c087c9cf4397e4c9e1112bd98e4f0e16f0626d1c9569a175ed5a6b8e3af6c58569575ed80dcf5cd4b5ed3c40cb78f26eff067a8530a9c4bf7967f0dd7290480f91db0cf1a9060ec2af78d87e1051a7ec642cf6f86352f8091ad6414894b1 0)) (by decide +kernel)
theorem c10 : Covers upper s10 := join upper s10 0xfdfbf8305fc18305fbf (by decide +kernel) c11 c34
theorem c2 : Covers upper s2 := join upper s2 0xfdfbf7f060c182fe0c1 (by decide +kernel) c3 c10
def s37 := rsplit base 0xfdfbf7f060c18305fbf
def s38 := lsplit s37 0xfe0c17efe0c17efdfc1
def s39 := lsplit s38 0xfdfc17efe0c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c39 : Covers upper s39 := Rapid.close upper s39 (.win [0xb5dcf0219116] 0x341ec02cb489365e851a7fc61d487d58024198edad63351176ccd03533fec8523fe4c7728d12b18e965516feb295b4e263573d1b1eeadd4369c5f1e11b592408b11b0325102d1497f46f9f28618e16f18a70240602094 0) (by decide +kernel)
def s40 := rsplit s38 0xfdfc17efe0c17efdfc1
def s41 := lsplit s40 0xfe0c17efe0bf7efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c41 : Covers upper s41 := Rapid.close upper s41 (.win [491946473532,2502290798652,834973588365849] 0x63e34a747ddb203283127cda068825a2c7bb8e4c564959159ec98e7e22510a9c66a86bb488826c1ab984bbcf08a4ffcd429c9ff771d07ceebb528f3daac26ac2505d35c668f58bbf8e3518f8a15da67a841f18af9f8e4739650682494 0) (by decide +kernel)
def s42 := rsplit s40 0xfe0c17efe0bf7efdfc1
def s43 := lsplit s42 0xfdfbf83060c18305fbf
def s44 := lsplit s43 0xfdfc17f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c44 : Covers upper s44 := Rapid.close upper s44 (.win [5262847735868,0xe92188a331c,6392000426780,353834251036,6094500623747009,0x462c6cb100287bc,0x4fd44bba900287bc,0x37db50aa100287bc,0xc96846002f821,14972236309,42964030231] 0x6a5590f0ba592c913d6a40f20a05b82a6722f5b305f4d09d4c0b5eab3a6d8f76a9f94e9d6523e860ed36f894d28ec32b06e5a55277e1db481e0807a02537d5b8d7af0843239a54da909e7d7643b779ce261b55e109d627181e9d526725023e19022c164254502383fcd83885dd4c53b0c5983022dc9028490472304e552430b1c8e10c42c3029330430330a608030d0 0xc0eb9d6ed6da6eb6a8c0de9e6818083) (by decide +kernel)
def s45 := rsplit s43 0xfdfc17f060c17efdfc1
def s46 := lsplit s45 0xfdfbf7f060c182fdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c46 : Covers upper s46 := Rapid.close upper s46 (.cut 0xfdfbf8305fc18305fbf
(.cut 0xfdfc17f060c17f05fc1
(.win [20942817217,16562721562,8829881578,11280087073,23172559381,10361505736,17003386650,21603485460,1553598337,226184421,13483340344,5734468837,11693746339] 0x91329422734ad042643ed137b32b9f4d31773d4916484974e2e4c085ad399516cd3eb0978216df413190743ba68551098546d4f584959fe35b5159185a06590aff80d5e51284ad24497dc2d084769164c068d691b3f2987e1850f9fdc4234b3de31fc42406828a8 0x11e396491b94169238ebb2408a4b5b8ed5246d1d91d9241bd58e3b24906a12c75b965324472c95c904751c8e595c0385764763901a109)
(.win [9926215617,107302178026,947250559009,70071438565,775574652872,41465507896,610357352218,729089443604,472612686058,118576345653,338032423480,310453669093,261351502357,95183595556,0x97fe61a68ac] 0x142ce1cde847ccb0faf450e3616caa5d220579b764f64747a2d8e3d8cb7a081804c6ed60f19a377e0907c0d4ca59ad1eee4d168425e2b4bc61168abfc29c577a63db0a7a8e232ef6cc8f7007cf918529cc2c2414c8ab447e61901f358d91960bd09380ce767c2198ad34598dc829ff52c34fe509e85f828ce886a489b4620a6bf2abf690e4e07a40983cb4 0x12e73d2cd936aead4b5b8ed51dfa4b24b638961a4764764920a2472c95c901e105))
(.win [4509047683132,35657287617,69866754842,33355615466,59595913249,104889332245,8200277221,29795747784,43867402296,31069443866,35237529364,10281748353,6920826934,7086027600444] 0x2740e17ae20ebeb5ad12948da577c199aae0159439fd841cf6aefa08dbdd26b6e7cd4208eb72b6c24497fd8ca4a97f6d2320f08128016916021740442302070f006c480f16825186a0a287204107530191e8851bc70d6e8e48a635d8c2f7b5d9f4006868a0a9b045c6023bf8650802ca4 0x410e58ee75b4311b72c97d48033aebce3adc42b1c92b9603a0f5b6c8da812a3b23b24893758e3b2491194963adcb2a7e91cb2572411ba391cb2b83cf5764763901c10b)) (by decide +kernel)
def s51 := rsplit s45 0xfdfbf7f060c182fdfc1
def s52 := lsplit s51 0xfe0bf7f060bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c52 : Covers upper s52 := Rapid.close upper s52 (.win [4680513452092,5883437217852,1916758012700,2261655630620,0x7302d00cf07c1,0x98c185bd00287bc,0x6dc3100c90792,0x13a6f503ecd80287a1,3291272980028,2947678217788,6213027767868] 0x448183d6ac8ec41a42799f5408b20a6eb17fbabb4980beae284344a8f634bbccf9ee7be93a719c0160462cc10af077ad7188dd27425a176673c8be378b1cace37e4a183b35439b5c2aea2a71da9749dfab02161357e5bc8840e0beb39c120493200670cb61837e2da8466f7b1d1116754922245c224e88ad89340406828d4 0) (by decide +kernel)
def s53 := rsplit s51 0xfe0bf7f060bf7efe0c1
def s54 := lsplit s53 0xfe0bf83060bf7efe0c1
def s55 := lsplit s54 0xfdfbf82fe0c17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c55 : Covers upper s55 := Rapid.close upper s55 (.cut 0xfdfc182fdfc18305fbf
(.win [2776921740058,678614748394,0x24a8060ac802f821,413735144677,2866789615560,5208682993434,0x21c6fb9cc0db0792,3043458175432,0x42fdfa8e002f842,0xae4a189b0db0793,862882543966668,0x7afda92c19cc] 0x111fdf2e18afac7c91c077e70d2fddd8da61dd6438fdf2122103805c14a4d4ad5c460cba2fa383e4cef07942157bf6271940b4853617affc4f961a47b973349e1de12cad281e89d42269c33742a2adec352005badb78fc01c309839b05a9423c24fdfb234f0c15af9373447c95cc70073844628a4750e1fb92fde0ac67125595dd8b2c237382beb9bcd659a7ddb09ecfc79a60feab9edc02c73420d09540a848b4 0x6059272c7639357c548ecae3b3358b4924aed701aef45617ab92b2ae5a6c6acec6a9b19ac4f56d57bb47647649026107)
(.win [7432438839356,0x420ca322800287bc,0x3cf7522800287bc,0x7fa8619fa84f5244f51cbe7198858f821,9987495706,229062433228,2522361521724,5204328801852] 0xda4721e3e991b3185c55a6bb66fbeffe7a5d20f9846a0cb007ccbb780ab41492d773ccbcce2aa93e4c54c4dda514960c071689ade7c7f28b087e9f4681e191afabe4f42bc91e65e27cb28b65d73c218c58c37a16de8d0508256bb13f4a7485557839dd1714e410c79097e214800687367d0435bc19b1ac140240409ce5672e041ad8b0844141c2cec0407828d8 0x20625dd2669e1e6987a78798969201ea22616a61c14183)) (by decide +kernel)
def s58 := rsplit s54 0xfdfbf82fe0c17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c58 : Covers upper s58 := Rapid.close upper s58 (.cut 0xfdfbf8305fc18305fbf
(.cut 0xfdfc17f060c17f060bf
(.win [0x1f920d6f680e707c1,386164759859994,96062945250538,0x9638359e87002f821,0xb2a920913215,31634676141285,0xc8df956307c8,77842062120730,0x5fbbad8f780e10792,0x25a7d1b81459cc,0x56bbb5afd11dcc] 0xf91761a5d61d93614523a091635c22491a35c02728d56965366d0ebca4f2039774b95920e3272b49cec9b6137bece41ba6a944e2f46f68ef8c93e0f156d904ba21c1d8c73e14d3e18d7cd99df3c663b4bad7cad8ab2d9f691cf29c6d6a8f196404b0fb2830699ccaf2e544a5a6dbcd165d5bb27f63b90c12aad1bb345470d069cba76e8cf46583fad89c7d31acd823503f93096aaac64af875ec6535f801b4d9857877f8eef5a131449b157b6005d14298026f27413f71300b33f27df65fbd16072d1820e060b8 0x1740d108420d8c63083c0b69845d64d6660a1cf10e8975420f8c20f8c22f1ebd439ef8c5ef8c1f0804953e8c8ce2e845ee6c514490883e4f83e308ba23ed4dd3e508460d9460f3338db21183e2f7c23088116b7507c20f846117c034209)
(.win [1555385692956,0x72874680e707c1,57406788378,101537434858,0xd733587002f821,63750353429,7365348581,51772590024,83797350170,0x311c9780e10792,51316355637] 0x15afcf0267067c4a0bfd83ec374b7afc7b6b10bcd43e70a269340a2bf3f6367acbbf06c7d529ee227877a7a1d8b0993055894d6995df3257d77bca3b584cc985c286f70d81067d07cc35dabf6c2bd502524841a84d297a896931c44ab0e64f942364222d6708d720451d1060803498 0x40108420d8c63083c1382eb26b33050e78a379083e3083e308bc42e3df18bdf183e100691293dd08ba317c4005679ab8546239b7067518b6307ba309bc2df42307c210845f0134507c9f07c61174406c462f7ce116c2310efcf942118365183c2a9420f8c2117be103f5d183e0f8c2108409f042307c5ef84611085107c20f846117c01e20f))
(.cut 0xfdfc18305fc18305fbf
(.win [0x2f9ef6be63783c,0x16161408680e707c1,688298871100186,41401750015210,0x10a99ed2287002f821,561478777713173,49148913667301,317168651798472,0x6d709836171a,0x6fc5d268780e10792,0x8a8c67b4144ca580287a1,6281122175801804,0x2a02c692b459cc,51064230127160,52205644746182,0x6caed1afd01dcc] 0x3832516f1963d0134024fc88bc44f4bb26a8fdc1deba98b724fd04d818ba877d4091515cc6bd1b1c2127dc892f6e81b03d4f86e05356e94af8e13d2f0e0189e29c5fb2c89531a720d3978bfd104ff047b912936fe86248e7e8cb0686025f5055901339c134d05961ee3a249a86ad52faf07fd6c960a075206e4dac8043111b71a3dc6ab3170e8f6f4815e29e5040884f7c0841914f206b75268982a875ee5870e06490 0x1a57b79f08c60e8bdf0818fd66517422f8c60f8406065967be7083e2f7c200466174a4f7422e8c5f10dc2a01919c5d08bdcd8868862509c24f8ae2e8c05c5d32842318b5f293dc097fd641ef8ba118be2f0cf04c20e8c1af945f0800831859e6ae15188e6dcbd12008460f842108be1473c5741f27c1f1845d105a1dea4f6c1b3745f390c17364f942118365183c3420e)
(.win [3530436081724,329611704380,1824966193948,1448439329564,0x2195af2d00287bc,937988376950817,0x497e780e10792,0xaf73944ca580287a1,3716181418556] 0x196b993872f900a0529ffd7125cb21fa5150800ca5b4bb20749e119effdbc5058479618d432ac7b3e16f25ccc7e488dbb5e23e295faa149dba0d8c3089b6eaaae7e806f8cf3ac2ee23d22dd12d7a3d685747111cb37ea2a77caccce36d0a51d6040d115c4a0820a79a24c2815816158564e4d229cc406020d4 0x3231e71d955193d258758e2923b256e450d7647639012104))) (by decide +kernel)
theorem c54 : Covers upper s54 := join upper s54 0xfdfbf82fe0c17f05fbf (by decide +kernel) c55 c58
def s65 := rsplit s53 0xfe0bf83060bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c65 : Covers upper s65 := Rapid.close upper s65 (.win [1792928282684,0xbe402da783c,54797460928572,23095916114716,83656671583602625,554172879642,36591717610,0x24d80cbd802f821,288011923989,101600414949,332723390408,103373543194,0x57941d00cf0792,26280269732300] 0x14cb029ae932ba0df054b035f6838102e985291e0ef38c3ed12a03d5daea43b5da3b4ea95fe9158c8ff7913815363d82be813f41aab70293a576d86175e865313bf6a62a2c252b764bf096ada8cf9191ecec1d6bf3e462033b7fb6894db358b2545dfd607f666daa1e29f491985b90ee0b224f88f9f511d94be77aa8cece4ba364040e030983cac 0x25f4479c765542e7ad6fca65a17599987aafe29cc7a4b0eb1810d572495c92322a3b23b248ceed638ec9244f98963adcb284bf57647639020109) (by decide +kernel)
theorem c53 : Covers upper s53 := join upper s53 0xfe0bf83060bf7efe0c1 (by decide +kernel) c54 c65
theorem c51 : Covers upper s51 := join upper s51 0xfe0bf7f060bf7efe0c1 (by decide +kernel) c52 c53
theorem c45 : Covers upper s45 := join upper s45 0xfdfbf7f060c182fdfc1 (by decide +kernel) c46 c51
theorem c43 : Covers upper s43 := join upper s43 0xfdfc17f060c17efdfc1 (by decide +kernel) c44 c45
def s66 := rsplit s42 0xfdfbf83060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c66 : Covers upper s66 := Rapid.close upper s66 (.win [0x89321b25783c,53739556188956,0x3f138730b907c1,0x46d69e7b7721db49679b84587bc,450402980634,0x562e0c7802f821,367502766613,41096269029,0x65e5e63021f012] 0x2c99708f1435977012b2df90fb870d93ab61563083942c0a914050e6b2c6fb3107186b3f732f93518dbdfc8326460e2998735f64620781cfe8c1a1ff2d583556d01e18d6202da36b519c23cf03afecd3206e769768be1b81ce296ceebeb029364bbc9ccd38dc515f254c1171b76129ff0adfb0f46d2f06dd45e874e937ba3d2430586cd65689bb249c628613a4ceea46a1e49dd60b1ffc529284033b230983cd0 0xf3a399eaaa2dcb9d6eeb0626eb6a8374de9e6820084) (by decide +kernel)
theorem c42 : Covers upper s42 := join upper s42 0xfdfbf83060c18305fbf (by decide +kernel) c43 c66
theorem c40 : Covers upper s40 := join upper s40 0xfe0c17efe0bf7efdfc1 (by decide +kernel) c41 c42
theorem c38 : Covers upper s38 := join upper s38 0xfdfc17efe0c17efdfc1 (by decide +kernel) c39 c40
def s67 := rsplit s37 0xfe0c17efe0c17efdfc1
def s68 := lsplit s67 0xfe0c17f060c17efdfc1
def s69 := lsplit s68 0xfdfbf83060c18305fbf
def s70 := lsplit s69 0xfdfc17f060c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c70 : Covers upper s70 := Rapid.close upper s70 (.cut 0xfdfbf7f060c183060bf
(.win [0x21ffc6cb100287bc,0x93844bba900287bc,49967662569244,40314406850,0xd185fbc07ec] 0x228a1676b2542e806bd6da0a0aa0091da290fef5ac2e0f9bfc86c6ade8542b3a6a95fe790f8fcd8810f5904fd9919f199541de227c94116cd283bfc6845509b8562e1698ed422239676e0d8f89d70461877a6058f70426db16ec08a760400a904b887218779a2d196e6c7cd4c60803498 0)
(.cut 0xfdfbf7f060c17efe0c1
(.win [5732039002044,0xf2993707bc,0xd0f1939171c,326664208877330] 0x1979537700a7476d743d069f9f2f237d3140c099cc121bf85632ca48102966f964692d2218b5c718e480ab51e43da07779c2348dfc307681964867a5a19e810cf4085500ab35cc2a01584abcdc3c4411e22294660f870434a02740040782890 0)
(.win [0x66e14139371c,217313183513,8383705879,0xf7be9939171c,2123404216296,81337903296481044,79618184432584577,9746726856620129,80572033574041700,0x25850c323b002879c,93356502382364] 0x36477dc059e004f66647b6286f62a67c558ca74dc9e05a9d67c160fb6cfb07b272dfc1cf508a5bd9ecf277f48f9b5c8a9840a777807e8174ecab58f747e55c4a37aaac5bb6e19a4293276beb677326c4ff7f5c6e6442c87ce3477b83b9b9a8ea959b23b45837f3415b67021e5779ac0bc19c3003f0a18c6204189a0b81029d188a820096a420e0f48345f9385682181275c202d4b71ea4d4e60983cc4 0x10894b24926501c101))) (by decide +kernel)
def s75 := rsplit s69 0xfdfc17f060c17efdfc1
def s76 := lsplit s75 0xfe0c18305fc183060bf
def s77 := lsplit s76 0xfe0c17f060c17f060bf
def s78 := lsplit s77 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c78 : Covers upper s78 := Rapid.close upper s78 (.cut 0xfdfc17f060c17f05fc1
(.cut 0xfdfbf7f060c182fdfc1
(.win [222001246999,289202739218364,62093477808060,570893600712,320739635256,194718537498,90662717674,475650619425,191943832343,7796380273900,86941177619,0x279aa8b7944b79f83484e8,785435265255,98007725901724] 0xa05d28ec93c9e44b19b36c35dc31f531d4adea0739ead697b1b33b7ca09376e789e006ea81654d5c52fc722142d90e6ca4ccf3cca6f47771e2db1d5b1e2da9ab0baba8f8b7b05f55debf43272a0ed1bd7321fb09b3a998a8bfe8ee1b7605866611fc89ed7317c5394267c81cae189eb9f81be1a7f199dab82142d653c9ab693b20a79b8a4f64e40983cb0 0x28dcd312b1352ec9d28997987699a600a0731c3d4d624a74e261e26221e62f2190ef2f11311018b89986a778889234c3bc54444bbb80aca5e621e61e2022188)
(.cut 0xfe0c182fe0bf7f05fbf
(.win [0x5d427f874cec,164360041239,83144231143,0x51d4e3522800287bc,558661765064,518921393946,0x4a735cad1cd9997708e0228856f821,0x7ed7c4c70cec,33283660778732,0xea6a77b096823783484e8,367907965159,0x31f864740d80792,0x74acc97e488d80287a1,0xde5277e0e107c2] 0x14f0eddd3d1df92ab32c81600baa06f29b424aab2dd602123bcf441b61a396877e2683ba2cbd7922831390fda58253a3b18127111bfa3ed25e879f48b60b746f5d84eef85eb9647b4199e92da1282174a544ca926cf6323743f5138949c3ac9086fee112c9c717d518141ce5a68e2660c5b260398a8651bb0c369b60d1c54b3c758438b75460983ca4 0x39e2cdb4b5aaaf1a60a1e25e2225e00a8cecb8f4eeb341dc699878988a77049e444bcbc3cbc999a265e61da66981754eb16d2f2f120fea98789888798810943bcbc44c4409eba9e21e2669a02218a)
(.win [69109634975975,0xf94e38fa171a,0x48cf89aeec802f821,97835608797809900,0xe4260da1713,0x11b85e0a8679e823783484e8,0xb87409ae08e7,0x8c19bb90500d80792,0xb15d939926488d80287a1,0x7011809d260e107c2] 0x3df2365979d9c82a8b92293a49748e7c43e6830ce9f514ba1baf303ef304705063a5fc244a651899427425d9e4cf60390e04f3bba8c324e7eb13e078f26d3d3e365c0f46a16cc09560c2dcbf79afe94fc76baa83f00b19649375b9199ae5dd2a108435a44e36c383c484e277acfd37eba46a2a26780441d47c1a28873c8199dd1103410d2010766fcb392d11a20bda120850782ef0c3f7f7e1837fa7aa044a0e0034d01a759f143006d5ebdec906cd3bf33e8a546ba30860e05cac 0x785b2a2a1a9e5a52c46e9d10ed4f3110f22da44c89876899b772eafd84cc3c4c453bd0a7c02225e5e1e5e417a7bd12f0f3114ee98dbec997987699a602fc4f731c3d4d6248a2a569d62da5e5e2745836530f13110f301bf5e8a7887899a6806df094cc353bc4448fe7ffa1e21e2625e03218d)))
(.win [32444572071996,0x849ff430d507c1,518006393063,0x202d2ae18200287bc,0x110afd3d7000287bc,0x244bd995e00287bc,530366597064,104249300762,332701780202,0x500f6b15802f821,221686362903,68352058658028,22402619477228,73646046252268,5010607902418980] 0x1882dbc826ec67b57661cca108fae30ec7823043c87c1d6717e0e4d8de1d90aee3d439c9283b13d75222af9f672d9c1d6ca0d6be646289ba80a5964fec6cf736c86b041681ed5a0795cba0a6e52ec6dddcac1ad4ca4397d8906f723385470c1bf4180109324f4be10952e588e18d8315010077ea18027c524d7820f527021259244b035c2853fb89775d0860983cb0 0x163646eb92c91d4a672396e513c264b591c944985b166e497833373492b6ca3576add14b2644572c9648c1e107)) (by decide +kernel)
def s85 := rsplit s77 0xfdfbf8305fbf83060bf
def s86 := lsplit s85 0xfdfbf7f060c182fdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c86 : Covers upper s86 := Rapid.close upper s86 (.cut 0xfdfbf8305fc18305fbf
(.win [49485252545,79113237271,8518036555708,95953160136,87909756984,59228886810,46963837162,64326301729,79118339307,17352373019,0xc58562c731c,58502219540,23589619585,13900281956,32690131765148,58958941413,37736968760] 0x14d20d2bf463c1452704488655c22be1d6f1663ca9b48892c572da2c8acb208ae747af22ebcc4101c4480f77800544870ee314cd048e60077c88589e041d104ca81ca718a6ba20fa430cf241387e1c8ed14cff8e12f39d1d08912ab7810f4c22bf2104e514b949c5b544148e0108308608034a4 0xe39a4a9a8de5b5589e8add27d52c92bb9bd18472571d971295b9257255484add8ddb7c6522aec8ec06d373492b6c1a108)
(.win [76529173493820,684390680513,0xef07143317,1431783655,0x7e334291371c,84281240389564,0x9a4143b107bc,417369491400,1438182436920,365814683418,362104441066,25251641377,1374824828139,0xf7a462c731c,13184861972,789822900097,8337647929244,260344016950] 0x135692ce3a311fcd68838364b5d03dafc5daba0a1f5337749931ce28a5ad3f2871b65e4509a41b30d1350497488398e35524e5d19355b4fa687269dd77d406e48626e8a97a60188f7461a7f15831ae2aa34a2d88101bc3600a7ed8e5491e389ffcca08a70046fa5b19fc10410f2411efa8650984090 0x4c9771de6115b207d9e5e25da9a6367f9e622262261fddf221e2661dea046525e62225e5a11b4aa2259da1de94942619ea1a66a1533a262225e69de5f121e225e1e626a4125de2225e225ec7a25de61de667b07a21a5e621e602018c)) (by decide +kernel)
def s89 := rsplit s85 0xfdfbf7f060c182fdfc1
def s90 := lsplit s89 0xfdfc17f060c17f05fc1
def s91 := lsplit s90 0xfdfbf83060bf83060bf
def s92 := lsplit s91 0xfdfbf8305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c92 : Covers upper s92 := Rapid.close upper s92 (.cut 0xfdfc17f05fc17f05fc1
(.win [661222929175,420433233864,134097016602,0x47817d27802f821,691486395627,173615428379,0x5d6189e40e50792,0x271fc98dcff880287a1,118124383462,32145568022,0x1cc42a7c0ed07c2,95994527499876418,78113509545308,84104997770588] 0x3f3a00a420ccad260f0a7894a925df97f767b48d28519879f77c1fcdc2ad864e6eda224408ee627cdf360535e90f46e559959e66707920ddc905baa3c40bdc5a7bc82db86cb4e37b1be3a57afed614d6edca7ed6501bb07478fac5cca947a3104930f87325f103eea18c54c128dd9817c27164c8ca2cbfbc3086e5810eae53295c2a09d0f4388cc681581b0060983cb0 0x315c43bd533cccb31b8878877a9a674f5130f0f31312fbe9a6a1a61e2a1c3cf4bbccb4bb45609c7979897979715590f30b53188f30a2dda229e1e641e188)
(.win [1970543735575,1987801925863,29824855258908,2351104133064,2018053855002,0x1b08bf4ef802f821,2751948066027,0x1fa4da73c0e50792,0xa53e33d1cff880287a1,797330769352,0x25325a96002f842,959525777941,828661437782,510941269189] 0x7248350623c16f1163c405d3f791774b268419cba759817989cdc84167b4c71991211b18d238340bdf597ce1c2e5c240f7fb17b4e6c63dec1ecd4468b270dae326d03dab728cc09fed700c77fdb16cb910182fc93d08fe0c4431baa2295fc51085bf68e4e9e048457d02269838531b164105359a4c3ae0074b2d169f66d92f80b3016b74a062030060a8489c 0x1280a5de61de22a0a760f52ef4b752802826a899788698978d43c4b4ccbc380179e222969de61ff19350d30f150e76c08888689879894f14bb443bc5cc56a39e5e625e5e5d8170b34f0f2eef45d9c9689699768946245bb4453c3cca4ffa5de2625de642218d)) (by decide +kernel)
def s95 := rsplit s91 0xfdfbf8305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c95 : Covers upper s95 := Rapid.close upper s95 (.cut 0xfdfc182fdfc18305fbf
(.cut 0xfe0bf82fe0c17efe0bf
(.win [0x797e780f307c1,120713655063,24757094631,0xf7c4ce2002f821,128762383595,0xd7c92bc0eb0792,0x93a3bb953b980287a1,20825839379,4449723961,0xd25350919cc,0xaa1619919cc] 0x909085f5e811a7ff40b042695928e747ab73634fc6ee9e290b3c32b06db09b2cd27905eb20cd8ae5445d901cddd8e0ab810f0f54afc13cff02b17d84e1f83004e70afe18555e044d1b0d817186fd8a010f718f2807dda0568d3c20f506440b43b05035be01ec700c3c9a19dcb0b94c08df6428d3230d3260444d604ea300608034b0 0x1ea1e9dded9e20280977867b78790151626b15a5e201c24ba77969e37031a1e621e61de42588799969877917cadda229e1e641ce89779877999070221a5e621e62cca878878989783b4a5e621e61e201c18b)
(.cut 0xfdfbf82fe0c17efe0c1
(.win [0x19438325630f907c1,0xa37378ad3317,77107247991015,355094458799898,0x513d431832802f821,561535092985067,0xa1a2d005cc0f10792,0x164abf478ecd79080287a1,0xb3ff72f61a002f812,18056203212563,5639357664486,2238751600918,86372563448371660,759039356967372,528129919433] 0x15b04cb5a44c7dc42ca02d065b3337752238f95fd7e3c954f673c79cd4ceaae026fb3a4f90aa63f23b2365aec22245e741d0987c97dacf7fe5e944f22c5c4119d97709d2a1b6c56b58b8003ab034f2ce97386a890116e18ba0e2500c644e580167cae6826df3537161b4c10c12da34ba726c4ed22d829e340453ba3cc63baacc252801fc336eaff60828bc8d0460e06484 0x35369e8256d692d5e06e41c7d868a27a07647a08e07cfce35217a085f7e186081f01ee70a618a95a069a6e9745de91a27a075e92571d7e4a538c87df8217a086085f800de641e7a28217a181e86002f7646512ddc6b8b282c5813ba9a47a06e78636db86600297491b7a26e48df81f8287ffc9f7e08607a181f86023893e7df91c85d99c8989880b611e82185d8218627de031c9e89d8207df8e089c842ea8c208227a282179e8220306b285f7a17a186195f70f634e9d8627e07e17df7e233685281f8207e086085f8030292)
(.win [27503112321084,535430640407,118785185562,0xfce2db0ceb,0x63bc30100f10792,0x51c09eb8d79080287a1,0x93a2e24e002f812,7553092838,282632548630,69877149604300,9318455712204,0x43e01e5c0f907c2,550424349129] 0x15774cb861fd5fcdb3c4d305a847546074e8e68caf03b401fdedcf75a282407217f38d4d298aca0dce1c69d0265e082a083f8502f38c3b120f09c24045782d1c9fc46356221d055415258146566eb0455ac4f485af0e546c02cd72066da1756a2491ec87c746625bb4e24f00753b2b6924ce03864f1a801fad842292ae1631702ec3f00ba6d180db308a28708609840b0 0x263ce8be3083e527bc49f2dd2842138267221d0f7d1916d992459b363a118b6118c9ee457d07422e8462d94062b45ee8ba318d5ec181537b60eac1ecb3dd2b49f07be127c1f1837507c6107c60f7c41e209)))
(.win [64987472689212,0xd0494f0ed07c1,36959045863,0x151636edf800287bc,29521221402,0x92c9a43802f821,29792341227,0x2e74e78bcff880287a1,0x1b7b677f160002f841,25492524262,5828690929212,31538316928572] 0x1e40d6b1377b93025e1b114f832d080600345597ed642ff1757df49100f6976442b65b31da1ce0ebc089614ca192ca9f9bf6eb6465ea9178e90909321956665e2f75dee934a4520b398cfbf3b73cb665f3e5008aaa24f315808199bfdc918e9b37e7f1fd168a4acc1814760e34bee73f6b004b8fc332f1844e4aad5706b442bb9212f466447aa36c4408030c8 0x309626b15a5e20821a5e569adedb409e621e62225dcda5de2225e22418184)) (by decide +kernel)
theorem c91 : Covers upper s91 := join upper s91 0xfdfbf8305fc18305fbf (by decide +kernel) c92 c95
def s102 := rsplit s90 0xfdfbf83060bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c102 : Covers upper s102 := Rapid.close upper s102 (.win [24608370948156,7465337954043841,56998441751,11199465703,59658733512,35186546458,0x593daa4802f821,65001098475,0x52d68f00d90792,13820106515,8898722099484] 0x31ffc0b4da29bb5868b2f5dfacc500fbcc90c184529ada7b61006871c72c028ab8c5d421ae16d88f8750744d9a94c534e9eb3d0f883c6fd30521c5162495f5bcb8db95b6010d9eec3c4e57238fa0680e77ad0fc6c8c8d15dc533c51f2498554abc95b5fde6a54d58036337197e9cd7c0f5203d5814bc03b4e70edb8c3ade50a5308654640802cc8 0x9533b23b24ac29dda9338ed96e4add8ddb418ddab7452cae73b656ed701a105) (by decide +kernel)
theorem c90 : Covers upper s90 := join upper s90 0xfdfbf83060bf83060bf (by decide +kernel) c91 c102
def s103 := rsplit s89 0xfdfc17f060c17f05fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c103 : Covers upper s103 := Rapid.close upper s103 (.win [0xd7e415d783c,5997220558908,65708443879,1122103277340,69628135368,64083990298,14104348906,0x7dd4554002f821,31720082667,2930613449500,2767136256796,5498448284682130,0x1469af39453980287a1,5624818854060] 0x31ecf5295e8b9209b66399a2687573f98e19190cd304d6fca6a378f59c8dcc312f8e76f40b4a739f3385288f950381ddb54b0ab13595bfefbc8c3fff7926f75f781f56288aeb2254b5531a2fb3d8dd5b270fc6bd3a1e5e0e7eced8b205a884344210a049c324018a4083b8518441db5c85fd4226f168cd1c240802cb4 0xa695b925725d3695bb1bb688248abb23b0c71b9a495b69eddab7452c1ecb247acad19d3b656ed7018107) (by decide +kernel)
theorem c89 : Covers upper s89 := join upper s89 0xfdfc17f060c17f05fc1 (by decide +kernel) c90 c103
theorem c85 : Covers upper s85 := join upper s85 0xfdfbf7f060c182fdfc1 (by decide +kernel) c86 c89
theorem c77 : Covers upper s77 := join upper s77 0xfdfbf8305fbf83060bf (by decide +kernel) c78 c85
def s104 := rsplit s76 0xfe0c17f060c17f060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c104 : Covers upper s104 := Rapid.close upper s104 (.cut 0xfdfbf8305fbf83060bf
(.cut 0xfe0bf7f060c17efdfc1
(.win [9036109543228,0x10d5f053f5877600d907c1,0x5ac34b1391c40387bc,0x575ea300b5840387bc,377456166856,710614151224,329176323866,155135265002,0x16721dd8b794623834f821,97171818727,0x213da1f1d7e80783484e8,1434587236583,0x143b8362a49230714,503238625050,26805060314908] 0x944dcd86199d10dc7bd9d0c461cd40fcc269cf5c68d2ccc2bcac4c9a5829565017f3bcef4b8bd3e1adca803e60484bb01e2b1b45a08eaea747620fed5966f6c0f2f5cc52a1e69c5ed90144bdb2d72168f027f5aa2f383dae18a9fb1f0200ba3918b93bdca73f2368822d169ddf547e5d8be71864530401ff4101fc17bea0cd3d0a94906c2c4167865100360d422c4c624440983cbc 0x2a0d239236f52c08cbd5b237ea956e595bb41c103)
(.win [0xa0025ac3492707c1,748720567063,327061258319644,0xb687e27d540440387bc,0x39ec670264040387bc,3835567409096,4229316702264,281837180698,1238287927530,0x11aa3b2e80403f821,2009680802583,0x966b6b308fe80783484e8,9386370664679,0x1e47c9619c91f0714,0x152c9ff6e4052680d27318,0x5031ac89c0403f861,0x2634786b404403879c,0x13cd14c2640403879c,85636832497388,450390927129,2079053465833] 0x10e0319724f23e35e68ad4743819d8a613aadd50e1c7a828ae8a1b8d4850b418d6c071f8262cf37f708ebf4fa9dd9049dde79df408330aae6866b27e8950a6ac97b469b73de30272037efd50aa832a43205187ac292b97a13f72930d172c1851fe6143da99ee2922861926442a703e902a23089d825970fdc4307db761567a76c6965ae75d5d0032320807f70860a844a8 0x24c4848e48dbd46bd9197ab646c552b57647639026103))
(.cut 0xfe0bf82fdfc182fdfbf
(.win [343095003367,0x97e0e21f371c,1742192773064,233154637880,832887592730,1485280135402,0x38bee20788403f821,429464816875,3917398831900,0xc10aef2a731c,0xf3a249c3c9230714,0x6e3e38eb404403879c] 0x6196597f1c5b5b5fc743a94950ba51fdcf73b0211486ebdc07a63c8103daa7fb36506d2013a0cfa5a97f2337e5f5101c909c59a585538878361312be098e29a23a24eafe17c1578423e6cc135e823daa9cef21ce561908a8342f0cbbf255d54e9591acca1b555936bfd65f97d49fb63e3e2fe200314d882bae0ea2443c231a672ca98635ed95368fd239cacca2265d9f627846f9f098ff00330983cc4 0x1ada595c8b55175c692db2b8d84398d69938ee888323b24b2382db156e595bb424105)
(.win [33853321345084,642961584919,131135588583,0xd3480a1f371c,39852500268828,0x1ec7e5aec64040387bc,965963024328,1542587904056,11489777434,1273541052650,0x127f1ff170403f821,0xff61630ceb,0x6a8b172a731c,84936990815004,0xdf005ef949230714,0x8f1506cec9270781] 0x1aadc01fdfa516de0d9aa1faba53e52e2cb2325693f2e9fbca30e644b2c6036ba0e76e1fce30772bc000149a40ea8491a9a4e06ea303cdc10908e3bad6771272031967f2ca86e94d518d8ba25c23f8bfe4007278615cef26128ba0d3d6c0059ff970c350c71ea78b51c707b06a1370010e13232143fa061ac748855e10460983ca0 0xbd7d43cc444c43c09921d9db55afa1cc4c930f32f2b312bed898887998a7796153bccc3cc43c769125e2222225e0676d6ed3350d13029ee977898977990e113ccc4bbccbc2ee0a1e21e2625e02218a))) (by decide +kernel)
theorem c76 : Covers upper s76 := join upper s76 0xfe0c17f060c17f060bf (by decide +kernel) c77 c104
def s111 := rsplit s75 0xfe0c18305fc183060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c111 : Covers upper s111 := Rapid.close upper s111 (.win [3702163994684,1413057427228,353834186524,0x7741087b74227585c7e43687bc] 0x45913546b337a7648d08d844aaaeb1faa7c03f81b6443543140c8ac128af53f525134a124b019be08756698e8a29cafdeb4f00c8d81e6246111fd105ae08fa966138bb4183a9ddfd15f7d08462bb463993040ecb7bd6a9626bef4dd1e4a6a3e6cd99555103bba90201574de06f9820f7c79ff41cb10f721033c24ae64be7c51738e506020e8 0) (by decide +kernel)
theorem c75 : Covers upper s75 := join upper s75 0xfe0c18305fc183060bf (by decide +kernel) c76 c111
theorem c69 : Covers upper s69 := join upper s69 0xfdfc17f060c17efdfc1 (by decide +kernel) c70 c75
def s112 := rsplit s68 0xfdfbf83060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c112 : Covers upper s112 := Rapid.close upper s112 (.cut 0xfdfbf8305fbf83060bf
(.win [0xd551b26783c,0x8f91930ba07c1,208848500508,209236473628,0xbf0a020456e53c9679b84587bc,0xd7d6bff112b83c9679b84587bc,32129053463,4633509629164,0x96ad2fc0cec,0xc4edbf20cec] 0x587ff52396f95c608cc8228e4721cbaade9608a09cad448365f60cdbe9e2b89ccc13280fb6991685db6bfb81df857199a45d29a44d3f594e7de8589d5cc2f5144e4016d6df67be2fbdf5e9756f6af9627f9fe5f7fbe2ff310b7311097cce108085002497066930c3611457d0c8c92025d10e3695022d53021a85069bf1028e9225e50c6f530b51040db0820100608030d4 0xcde9e6808081)
(.cut 0xfdfc182fdfc18305fbf
(.win [554297106921532,0x33eac9080c007c1,54145856279,687630665959,98450864158492,0x2f968b71d1214e6537fb84587bc,218245958891,300752057115,0xc2315a27731c,44448250032924,104864441913] 0x1380d776b75e8f23c4b4d78ab5c4e58bfe3c9bac0feeca09c816adcf88184b29e4efc38ba7e12056a8b320fd4341b5989239fb7fa62faead6c13133fbffd392ffabd525509b4101c90537a2cbf139d4f36b35458bca73c51670c91861caf76654ac3d256ba476bd5448a4e5dc87e9eb1ff19398a76df96220f7c6a0e7f740a8129a88bf34022d48e486d7b285836322317b2b67821eae3f8ad7feb608d467ec4d1510364440409840d0 0x30b03cacce3b6c95cec724b2428963b656ed7022103)
(.win [25337208404028,0x79e75a28783c,0x79b4fe80c007c1,201969060071,0xdea051d7d1214e6537fb84587bc,0x11c9ce1d4c4cb4e6537fb84587bc,0xb730c87021f012,56826614280252,55364150588188,64344417596188,0xe510d44c663c] 0xb3faeb27bd04c494e0329f9dd7c93a707e4143df5328ac9b8eaaba796d4b86e91d5fb3cd5c26e467ca18c8f0bad0bb0c9b983ed23a23dcbef88e9a58bd7e0a63020ec4ba4ecf6bcc1426a748e75634c9176ab4f3ec353e287131cc59225c4797e31b94b2962558c6b93195b70b3a70168cc0461ce552de9870c4fe40e510c9caec0ed6a573db08c7c486d02e10f92c08b2e20823e07c7a261a7f18df740409840d0 0x8593cacce3b63253b1c92c901e102))) (by decide +kernel)
theorem c68 : Covers upper s68 := join upper s68 0xfdfbf83060c18305fbf (by decide +kernel) c69 c112
def s117 := rsplit s67 0xfe0c17f060c17efdfc1
def s118 := lsplit s117 0xfdfbf83060c18305fbf
def s119 := lsplit s118 0xfdfbf82fdfbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c119 : Covers upper s119 := Rapid.close upper s119 (.win [388098347337891,787925979728066] 0xa8b1a0c1e260d38486e3ea781469d8acae231f9f9716b16200b44892a7e9ef68bc3ee164fc08fa2c9be5670582048 0) (by decide +kernel)
def s120 := rsplit s118 0xfdfbf82fdfbf83060bf
def s121 := lsplit s120 0xfe0c17f060c182fdfc1
def s122 := lsplit s121 0xfe0bf7f05fbf7efe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c122 : Covers upper s122 := Rapid.close upper s122 (.win [0xefd15577a0d78a9d4c378000] 0 0) (by decide +kernel)
def s123 := rsplit s121 0xfe0bf7f05fbf7efe0bf
def s124 := lsplit s123 0xfdfbf7efe0bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c124 : Covers upper s124 := Rapid.close upper s124 (.win [0x159b735e0492d09b59b9730d7828688000] 0 0) (by decide +kernel)
def s125 := rsplit s123 0xfdfbf7efe0bf7efe0c1
def s126 := lsplit s125 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c126 : Covers upper s126 := Rapid.close upper s126 (.cut 0xfdfbf7f060c183060bf
(.win [46043146057788,0xde2e5633783c,0x22acaed60db07c1,847427209451,23149098779,0x454b81d6e900287bc,0x2da98a376100287bc,1163030186084,9949769436396,47842655276268,660972498390252,0xb32c8aa9c4b79f83484e8,426584901570] 0x1b8270d10ad6684d98a3f8fd85f199415c0639b8b3ca8472e1956c51948c2e5572b8bf75f1c0e9c65d1d575d044367e73ca140a6518dee62c81ed2ae2ba6ff51d27b0e96cff953cafd6e6fb80096ff2964c9c0b042e0f4a2338abda7adfb6a37abe5d140850251ee61b680fb87767da6e7ab393b472999de171c51ba326c5e46193381f239af637a939ef7f7787b6e4d7d9e35bc2ec4e749e3145495f409840c4 0xc146978879786a81ba2aa21a9dde2646058b77a7567c87c91d26222221de6024184)
(.win [3040425177144,3483926333675,1149609129755,0xa668e1d56f00287bc,72870283364,2804364151015,0x9e536f90cec,89247544088,0x1989ad34afe07e1,88090956429340] 0x23ca3773f7825a3b18d6d134c0c4b44c6675f2775c408e78da46704d8b479316dc35e82ec892a5a1c7844c3ee0a796f38d7f70c84211e5a16b1c70d024062c3d8f5e2c722f0c37c7da34e81522d9e7f501b6d4710cdde14f741574a959a5ff876622269097e727fb03484efc1b845e05ed0cdde7923bc1d9103d5da65516c337a3f43a6988035d7cd09e68c36816a601a2841540a463078849b91b21b6cc01db5acf423fae50a844c8 0x7f3ab91d71681ed8dcadbab4ae7491c8d59a7adc592491bb020104)) (by decide +kernel)
def s129 := rsplit s125 0xfdfbf8305fbf83060bf
def s130 := lsplit s129 0xfdfbf8305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c130 : Covers upper s130 := Rapid.close upper s130 (.cut 0xfdfbf7f060c182fdfc1
(.win [43094044407868,712031209409,1768692123592,762738602040,2524627339499,170870060827,45490215847868,155590604564,106680159467,33698755355,376620977381,28366565941,103298462264,142024117445,847032054293,471431280673,1507915466516,579520329825,74931927140,78363875805084] 0x5d616b469e63b558b8ecdad8839f3e122b2cc4194f6ef2f4352b3594169630fc2c8c77ff450d700a5f634a4144026af93cd1f8096ea723943c8ad585841d81d04125c64c179b19f0827a79b4a00f87a3d4885f87042dfd4fa79b47a2ca704307392720b4f97cddce136d18b01140983c8c 0x3455132f312f2d325548778978789907502bd3c454c9d011391629957a6984cb932f312ced700ec86868a88cb75012b443c43b4c540efda6222221de6022188)
(.win [41414577977404,0xb61cd430e107c1,9635656255724,15759181768,153211767019,84835055387,0x5a7b7b74600287bc,203136518244,17009872107,6555317019,108094819525,0x32b8ef0802f821,8926505236588] 0x4781a0ad27e2e0c0e44f04e7d95bc38e04502e0fe688dfd13da64d95cb2e7eb61da287a9a44c7ded651b420e029fad13df0cce70a71571a8d9a751d704caa6f4fa55d79539dbb8baf5af1f08742ce0166389df64cfffb8745f599851f3c1b8f3b3abc531f6725c3eaed0460c4720299c83cecfc48dc5e0408034ac 0x2511e5e221a62644caa265e625e5a438ea1de25e1e264097221e659e1ee42cb21d9ea262a200a691629957a69832fadde9d59f21c06f9a1a2a232dd6424a6222221de603b821e21e2625e02018a)) (by decide +kernel)
def s133 := rsplit s129 0xfdfbf8305fc18305fbf
def s134 := lsplit s133 0xfdfbf7f060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c134 : Covers upper s134 := Rapid.close upper s134 (.win [0x4a01e0b0e107c1,3907601713388,2248312506604,5371856840,83910684728,38579210475,39515207451,32988608276,29612182763,6791983158,0xf027c502186a5,6544164738] 0x21b98c82945b2b11ad17555ac28d67f39c8f862275e19617b7b46e437199ac21de144c7fd22928d240546126a5903013ad631e0b7ac59eacd59561bafc20aadad1541424dffea9a90806f7176c4869ce9b8c7b655d4a465770749832344d066e326458c57bec30cac95c33601d4448a9d3e994d62ccbe30802cb4 0x14c221e5a5e625cba98d6a11f72594c21d9ea262a2267265e6259dae01f2dde9d59f21dd09a1a2a232dd45b1e221a1e9a6295221e21da62a018188) (by decide +kernel)
def s135 := rsplit s133 0xfdfbf7f060c182fe0bf
def s136 := lsplit s135 0xfdfbf7f060c182fdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c136 : Covers upper s136 := Rapid.close upper s136 (.cut 0xfdfbf7f060c183060bf
(.win [97946961857,24207165384,210019250232,242919278827,144678598427,27875751700,40933869668,31113481451,38510277403,60038385094,34788438070,197213685665,93764417569,36103784212,13808441108,11944069027,21765294018] 0xdb7bba192361b94448ea3351456d1594fcfff2bac20c60af7d466ffee24a428515a3ca8a7138f744691a8f1090a51175e026691dd0765a1a0bd09748384172b3108273b4e14395624595aeda48232f54248e0c217e0c754208fac7a70fc1a208817e9c924f4993e31c97930660802c98 0xa62977797777aa2e5a19265e36ac86c698b85aa683908da21e5a5e625c92e635a847dc960d89e25e6aa2cdd8cc997989676b82531a1a2a232dd64607888687a698298221e21da62a01c18a)
(.win [62957815752,49899728952,250351061227,216607635227,9030874900,30317219051,218990473270,16462645012,57336792961,200127379553,17576851556,6052231317404,41995561060,262819678184] 0x108a6f892d55dd50c55606dbe0156d74236dd1d2b45960f521a99309aad447b2b2b0e2bf3089273d528d51cf8353c149432033f6277d3e743925e5560321840b392f5aba6603e5f4fc25a65778f9023e6eeb1702f4fc401f6bbb32c0c918eb4e6a3b3e5a1201d71814d702375d2e478f3a608030a0 0xd048779a7a7b68027cf332f5112ee1daa25e5a1e9ad84434e4cb431a5e08a8635a847dc960e84af4f115327412e9de25dde5aa05aa3c44343d34c1c6a887887698a809d530f1330d13199b26222221de601e18b)) (by decide +kernel)
def s139 := rsplit s135 0xfdfbf7f060c182fdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c139 : Covers upper s139 := Rapid.close upper s139 (.cut 0xfdfbf83060bf83060bf
(.cut 0xfe0bf83060bf82fe0bf
(.win [9927049050172,0xdddffc348ec,75715437611244,205021579208,774977947883,368349493019,145674750052,297384086763,2834042310,0x3578c65c0e907a1,0x3d162d85002f821,0x1723febc0e80792,0x39ca9117002f812,0xf4550440f307c2,32733465830] 0x4c8a53454f385dd4b2bc9eeb31cc7dbbfbc8c082426a5ac2af3a6526c631ed9be2c199823ca678c5ffb5a55bd1b6c33300d9349c68349aaeb29097f98b1b9e9db8dbeffcad98b647d0d0c205d6339807d75c08af6d12c2f838ac8661a7f76125a65d531f20fcd681143f040b72084cf472f818203a108fa4618111c23eb3980d7cd0a60983ca4 0x29ed55312ece774767225e5a1e9ad84c64e4cb431a5e03e298b85aa683913f0c6b508fb92c61d9e25e6aa2cdd7a043b3d44c54413d6458a655e9a64f6132f312ced710e922221e265e1c1e18a)
(.cut 0xfdfc183060bf82fe0bf
(.win [0x66ac913d783c,582619236296,1155910207723,849542395675,295095514900,464782888171,171474619846,0x6fc3e5f80ef07a1,0xb0a5aca0002f821,0x2e6444fc0ee0792,0x42312902002f842,0xaa0667d002f812,0x23f7b67a0f907c2,0x6637546002f841,0x9b598a20515c,72513981796700,0x72c74330515c,219476152595] 0x5753a8d57fd1f50390766b40e0cef7d527a995fb3e4eee00e40526b91f752a03ed941f85bab6795404f9080becc0779b066948aeea66f1e5a302b4d72fd0c1876d9b9f3ec322c7ccab15dc75aeaf001dc34fe0d9065c80bacbc0c144923bac830feb6821276198e9fa860984480 0x3e997179e96d2d6bd8f984231839f17c5f00f6a9c6519bdcc7c647cc107460f7c22e84739ea10942108ba4e85f2b4650939ee83e4f0126852707c5eb6bac817907ca4e6c21274026b9d29c5ad9ba0e8822e46f594a8a44271018e83e4eb428ccada00697b5647339a96e4c0f2348c5d072d93a575941ee7ca1184a104ed88c5f1845cf74e03490e83a12842937b420210)
(.win [4478061082684,0x3dcd74e154d75caa3b307c1,48711075784,121113899064,71879756011,73290888987,27562358548,5538984731,63476927942,0x20f6bb80708bf9153835f821,0x69045e00ee0792,0x585888e002f842] 0xd918b8bc040aac185f75b2c3e4ba7804d7722e0206a9512522dd21ac7fbd102778348b66ee32e2e148c6dcab0ec574ca8c08c60d8a2bb2f52899a439c796756bc00a410c887d19329ca6679fcfee93c13c68231b2725cd99d9c85d5cc4a595bc90e6e47f040b2b6b70fb807bee1c45b9a5c97ca2016a308030ac 0xc468ca1273dd07c9e2dd0a4e0f8bd6d758a2a0f949cd8424e804341f275a146656dbf2842127bdd2945a0497b5647339a96e46821284a136b997763942318c1ce8c6104f67c22f8ca509ade608d7c9f084a315c81820a)))
(.win [0xac41339783c,0x1d6d36f30ed07c1,270252246984,0xf9ed997038,624594127083,73256810267,379328280340,175502134507,164826985243,25751822170204,0x6262146002f842,0x1dfcced7002f812,33443639317,91272671752476] 0x10c76ce0aaf1402801293cefd4d0f3ed5e76ff5e41b65d985ad6cc2e8f2c5339f0c5cff7a94f0977cb03416ab850ac2b9bf5262c0c24670ec9ae0e7e81d628fa168fe2a6f51c379bbef705a0ce6883e7998ba6570ef83b7594cde4a003ec4e99a035d7a241ca59fad6b18a83559f6df1b8b63f2846b9e34bd3e38a82030983ca4 0x10812946117b9eb9c86e0d08c63073a31840453917ba0f8ba4f8c03e6d08be2e83e4e9b80460893d51ace8d7d407591a462e8396c9d01dcd184e0d949d05c42538e5b65063eb48b8717907b9f284612840048937be4f6b9f483ed85d184210841ef8c02220b)) (by decide +kernel)
theorem c135 : Covers upper s135 := join upper s135 0xfdfbf7f060c182fdfc1 (by decide +kernel) c136 c139
theorem c133 : Covers upper s133 := join upper s133 0xfdfbf7f060c182fe0bf (by decide +kernel) c134 c135
theorem c129 : Covers upper s129 := join upper s129 0xfdfbf8305fc18305fbf (by decide +kernel) c130 c133
theorem c125 : Covers upper s125 := join upper s125 0xfdfbf8305fbf83060bf (by decide +kernel) c126 c129
theorem c123 : Covers upper s123 := join upper s123 0xfdfbf7efe0bf7efe0c1 (by decide +kernel) c124 c125
theorem c121 : Covers upper s121 := join upper s121 0xfe0bf7f05fbf7efe0bf (by decide +kernel) c122 c123
def s146 := rsplit s120 0xfe0c17f060c182fdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c146 : Covers upper s146 := Rapid.close upper s146 (.win [3210946037868] 0x6c9aede76336a8182de8faa3c12eb2241c8f4eed0b76df5fb9fc8901f7687b7c7489a820f4467e590ae6966e0bd90d6ac9d515545cddfb8b59627bdd9d2312761609490561297618fe23e6ca72030602488 0) (by decide +kernel)
theorem c120 : Covers upper s120 := join upper s120 0xfe0c17f060c182fdfc1 (by decide +kernel) c121 c146
theorem c118 : Covers upper s118 := join upper s118 0xfdfbf82fdfbf83060bf (by decide +kernel) c119 c120
def s147 := rsplit s117 0xfdfbf83060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c147 : Covers upper s147 := Rapid.close upper s147 (.cut 0xfe0bf83060bf82fe0bf
(.win [0x39daf9b26783c,99212200266988,96399796599392193,91480056023276,295448369055980,630753919643308,0x70d6a7522eac] 0x18b98254dd9bb6292937de821a3a2cbc4d4ec330b4a81518d7b1afde097075d19830e8d6cc01490d8c330bffdff59487e0137fafdd7916747a9aa5003f9da3da916adec11eac56f23438c03a41fbd84a72a1b42055e229810aefcaee7389ef7108910239bd9560c1e110ec8e548e1418b38fe2d05c561049c4034f832bfee62e55633741ccf423f0a2fc4022c3c3785514124c2700500e4619257199dc942342226a208caa8099104479429b3480e8a1c0846727b78840a040e0 0x91d6655d79b86beb24923763174bb656ed7020103)
(.cut 0xfdfc182fdfc18305fbf
(.win [49818838267964,0xf2c647f4cec,0x25c50880c007c1,374870281293762,4432817770844,689216901468,0xdfaae27515c,4120070023404,33824379990364,25561163321] 0x25f93ed2aa9f4ae7261947fcdc135113857c40a42f52fa527d8e005e8143b116c25cb561c92da065c19c607c9673e92fc7376c67c351d99776a4dbfebe0171cfd72ccd5282f91711cde48d6100df58102d8a74582410270fc66af6297c08a112e2c821bd0ad6c4200328468e6524d68deb527c970bfc8647409af721a130652c26d500556fe4bd7d8c0e46408030d0 0x8a5a36b5927a6599575e6c18102)
(.win [8445418305596,0xfd9b4f48ec,0x876a07021f012,7291481313628,0x6daa335d1214e6537fb84587bc,8608626995548,5170404943420,0xa90d44c663c] 0x95320ef357199e4914bdf9fea9386ff34de05f92a7e2ed0a03a5fdefb574f5203fc3f4859a24fe368bc0553d12e97ebda0b8751394b5c42c112d56ef24d744e4852860df8010904372085ff4baf48c0cb009c3e0c778c7bb58208fe0a1d200244416c9225592e5ba3965802292008b92a16a80c351705670108860a60782cc0 0))) (by decide +kernel)
theorem c117 : Covers upper s117 := join upper s117 0xfdfbf83060c18305fbf (by decide +kernel) c118 c147
theorem c67 : Covers upper s67 := join upper s67 0xfe0c17f060c17efdfc1 (by decide +kernel) c68 c117
theorem c37 : Covers upper s37 := join upper s37 0xfe0c17efe0c17efdfc1 (by decide +kernel) c38 c67
theorem verified : Covers upper base := join upper base 0xfdfbf7f060c18305fbf (by decide +kernel) c2 c37
end VPrice.Cert3

namespace VPrice.Cert4
def base : State := (33,0x20c182f60bd83060bf83260409326040932649783060c183060c18305bbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
def s2 := lsplit base 0xfdfbf7f060c18305fbf
def s3 := lsplit s2 0xfdfbf7f060c182fe0c1
def s4 := lsplit s3 0xfdfc182fdfbf8305fbf
def s5 := lsplit s4 0xfe0bf7f060bf82fe0c1
def s6 := lsplit s5 0xfe0c18305fc17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c6 : Covers upper s6 := Rapid.close upper s6 (.win [0x52a1c432a397836,0xf02485bd6e7efb57813,0x2f4ee3ea376739,0xd6d7b4993e731033f71c,0x7db3a0442272903387a1,0x75a6ffb37a72903387a3,0xd229d5619cc,416969473268172,3851854764356,0xe11a43beea84594a] 0x3f03b52ff170625db9b24de90c8584972d8d9060a2690b6e1e753407114d4aeb4f7036b9d282eedc2f3663820d17870f0cc97bf5f01917c887e927bd5d219997b6befcf018adb4cf5e6a509cf93defe7a30a8e83f52f73125b0fc77a8cb87f50b2f4c6b269ff41b853dbc3ed3fea1e0a16022a14143fb02f7a302b933b138bc652f86ffb5604dafda56e1f97b25ec5def07d4a2949a4be9e214bf8261d192c2d586215ebaca40a848c8 0x27b315799d55da2ed9e7258ac8a98959348ead024103) (by decide +kernel)
def s7 := rsplit s5 0xfe0c18305fc17efe0c1
def s8 := lsplit s7 0xfe0c18305fc182fe0bf
def s9 := lsplit s8 0xfe0c17f060bf7efe0c1
def s10 := lsplit s9 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c10 : Covers upper s10 := Rapid.close upper s10 (.win [930421016508,130040011212,0x1e1d61b99805f00f64368dc9,2553830182124,2283252747500,2193229090028] 0x339960f320232ec515a7db4a6b1e70c5886f2f308164bde317a80f53ea1037173df2c78d8e3c93eda8d44fb4af61b220aa932e8e9afca08cf6ee5ede8f31a7fb07c4a6c7693b795da928c6e539cf5ad07754e766acdae6c0fbd06ac1b8b8fdb917d8e705dcae78e4e894710dac312aeb2b1fc31c581a27580422db3c4645318828a406024e8 0xbaabcceaae863ce4b159010102) (by decide +kernel)
def s11 := rsplit s9 0xfdfbf8305fbf83060bf
def s12 := lsplit s11 0xfdfbf7f060bf83060bf
def s13 := lsplit s12 0xfe0c17efe0bf7efe0c1
def s14 := lsplit s13 0xfdfbf83060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c14 : Covers upper s14 := Rapid.close upper s14 (.win [262560220614,700452075574,0x25fd405535060cf645a1d0cb7813,0xc9c77c6ac2a7845,0x229b7e65eb6567e02bc81cc4687a1,0x25e66fb6ac28594a,1151708106185,87776734744492] 0x2ae59bbaa9a1542e2ce6d628e43f00411c56f08403fdb20bfd6b278efdb00a3d66a98b844076c85326ad7cceadc9c026b9acc1fe2f31fb737a6d57db4fd2f61316c94dc6d9981f972a18209a5d9643bd1760935c2e07fc10de0b899b113ead4b9b7063c3e1364fe120449c2db93bf4673c79f51c6abc63f3931ef4edc0c70408ade010607ddea5eba089edf08cbaa040f05645b5a57ccf13f68a9869fce8424715c1e318d48f9cf7fc840983cdc 0xc8e0b293fd12d7ba1dc89ee8109ec07d09ebe830e08593e8309fc0810e0be76fc18303) (by decide +kernel)
def s15 := rsplit s13 0xfdfbf83060c182fe0bf
def s16 := lsplit s15 0xfdfbf8305fc183060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c16 : Covers upper s16 := Rapid.close upper s16 (.win [5336073670,338425350049,155369888068,39437863369,1690492603849,377761265718,1315463303075,75502312754668] 0x228c9e40bdd60c867e2b1af4a576fd7e9e5480769f7adb5e533610896a8cb17613651aba9bb0ca4a2dccb37d616f5e7312c69a1d23998467f6ef073491a67b5a944c8ba8def7d8a5b1a2505be3a83bc60a7dd621d4c9f998bb5c07d5546c3147ef82958db04b6bf48465c55819e2dbc23539f62e958be17d59592bcad7bf904cc11d11bb02c87931ba3a3b0840202379fa34ea347477adcb402e5b412cc4421abc3ae1404867614cdad08636dc409840dc 0x1954532915e5dca3d326eb208fa0be88ee13c80fe2c00012382ca4ff44b5ee877201a303) (by decide +kernel)
def s17 := rsplit s15 0xfdfbf8305fc183060bf
def s18 := lsplit s17 0xfe0bf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c18 : Covers upper s18 := Rapid.close upper s18 (.cut 0xfe0bf7f060bf82fe0bf
(.cut 0xfdfbf83060bf82fe0c1
(.cut 0xfe0bf82fe0bf82fe0bf
(.win [0x20d6c62e0cd7d07aa,0x53660f30b75b7813,0x16975d0c6f5a107a3,0x19a3e081541a65944,0x359c26cb80d809c9,0x67accd06a7d80dc9,0xee20bbdfdfef7816,0x356cf23e0680de6,0x13a53ad41ea3f7016] 0x83ff3995bf05a789526273b2fe5e738802e2a689c0ce43aa86eeb47a3c277def9aa05aea6cda50f4875cef126e4466b1214a21a32f520d8443aefec7e7e54e2280cd1b3484f735e2620fb03f3188f4d34b2fe95cd2098f43039b8f5db18a63e7d8cf30c28b46bdb3fe53df9817483890733b5b563ff6bb93f02ef4f74ae719176b5be117d9baa0d21d76c9e6d399222fc6750310d04dcb2306276f0d7f766a3fa73a168f3c1ed6233a64f266c541baccd0f04771d37884776c6c55bafbaede3fe2655b95ef487114f1ae1fe0025f3b6b431d93503cdd82ec3a1a7e5125446f9cdc0dcc4d6c4f5a9a4ad003b3d640e1ab9f4bc80efba18236f3073d9e92308de78a26801e86a131f9c131424bf3f71258fcca81e41657ca042540550cd1acf1845168a0b9 0x60f401b6021659248e427ea8ad87b1c7248f4843e8643684595bb5bb054103)
(.win [65549436842,65582204835,84626790724,41314383894,19032142102,24275021846] 0xc618f71b799c92bf48b2026c7afa39418c1f6ff90202c665fa3a654d8b2bece3f87694f2699e51b1f7921139f12854da8c3937e58aeef00798ca3c4079b5e948049529d57655c41b6db6c457137c1edbd250803074 0x4b076aaaf138eeaa681c082))
(.win [0x387c40cb81f2e07aa,0x9c7f4bbd6c647813,0x28a2587cc230807a3,0x31c1941526e0d5944,0xf304cc12eeff0dc9,0x11887ba35e9227816,0xa99b8d915fc0fa3,0x2aa1c00f76a687016] 0x29a75aeb42ed5fff25d3f24f0be529f413864057a20f88f7aec685297fcdd227b9ed489321328e466e9e2a3de39a27ffc40009769767d1e2dee09233db93c140ebe8ec18cb87d6a0f6b7debff2625e0c77cbda44565f0cf6933fa60c1a86d07029e03f99480f177390f1ebd23d762cd6f1f144fa05666e0e94a94aec3d8f8c6eebd0328213f9bcafb93399bf8747df9353b93701145cf7a6ab6e4d2e92c7a2d2d5336d66b301bf6a587e7870ccd5664a6e421b2a25d3d787b2c518fb87c1991c9b4d7d07e02ce64fac0822b206f3c80b534bb8685498064cf0b83e09257aa19c7f1866893aaee9f166c15e91ce050e4938423e938e15e5e312c5c932f150fd8a5df0af6fdceeae39e5e60e5915006160a4a9 0x2d84c33f1d676aaae48c6bbb49c3baa9a1b0f15e26a0ed7d7858083))
(.win [0xd729472dea0cf307aa,97990906050579,40113348478883,92981548439876,7392190401990,0x5d8308220dc9,67104279982358,42922137710614] 0x127358852848a2018fda627bc678409a89e50f4db183fbdb4a2cd156d24c0fa1f32bafc37386ecef7b01cd1f27eaf737f1f7634fb0efb951a3b20a00dabc5015bb77f263eb1688ca8fc775654e6df04b4f7e1bdb6499c67543f39d3434989950fc9ca0fa28c70ef034c43555148a9f5fdb0c58ef44593a7c30068af60bbf27012c989438803d3490bc5d7a351923102477910085b811816a173a022e3e600060c858a0 0xf71521bbdecf589d8ed7d782e082)) (by decide +kernel)
def s25 := rsplit s17 0xfe0bf83060bf82fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c25 : Covers upper s25 := Rapid.close upper s25 (.win [0x2a878319d6f45acad07aa,0x9e6023e8527813,6509167132542883,80331692179806532,82364979780718025,0x36a66f723e7816,0x78990631367116,0x463f5bd7880fa3,0x64f30a7d507016] 0x91c9abf94353c6302f06c8c2be2cbf32561e4af682acb9ae6bf9db677aa46e46b640de2907127a811fd90d08152b888741d30780cf9fcbfb8d336343cf57d7ae4b39049818617bf7de308b02db214be26534c2a75a0650f0938ddfd22d91affd3ebb1c19f6a925afac35e02021438561cc0e264a8726ba95b0d0ada68efd809ce82c55c69d680f4064814a3cc9f30928b2d898d8890e4d752b6a464088add762663f24b7a43734fa9d8b1665c4ebd204c0a0ab798186ece3bf374a9d7a248718639e67ca82ec3d6d1e0a3b98f4eb90720ac115d810af043b5940c3b68d5520c712080a9 0) (by decide +kernel)
theorem c17 : Covers upper s17 := join upper s17 0xfe0bf83060bf82fe0bf (by decide +kernel) c18 c25
theorem c15 : Covers upper s15 := join upper s15 0xfdfbf8305fc183060bf (by decide +kernel) c16 c17
theorem c13 : Covers upper s13 := join upper s13 0xfdfbf83060c182fe0bf (by decide +kernel) c14 c15
def s26 := rsplit s12 0xfe0c17efe0bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c26 : Covers upper s26 := Rapid.close upper s26 (.win [0x38e508b8d7836,76784375397906501,0x3f26cd35b7831f9f0643687a1,0x7b2e6c4237831f9f0643687a3,0xfbfefb8be2594a,548080073,0x418704d0378dbe6d064368dc6,0x74876a2b378dbe6d064368dc9] 0xc5944e390397a49a7f2eada47f069e6b78a5499da7586207f6c4a46c375b7375ed042fc34ab22499bd76ae288a00f0806679d69b18e46a0cb36dfc27cacbfb3d9d1d0d86ad4fcb2f14335766d89657425e7299799b814f72c2a0dbc6837a38bf5ba12472772d7cd19aaad1c4a3b613710972844d4e40581cd8 0x109d2b0c696cf93459093def8ca2f6bfc118425083e2e94012203) (by decide +kernel)
theorem c12 : Covers upper s12 := join upper s12 0xfe0c17efe0bf7efe0c1 (by decide +kernel) c13 c26
def s27 := rsplit s11 0xfdfbf7f060bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c27 : Covers upper s27 := Rapid.close upper s27 (.win [0xdb65f02185c6,670067782158211,320726335322163,0x5d288ab497836,0x15a671ab0487e883f4fb504ba0627841,0x125205977c1726cba17af92cb4c4887a1,1972984132,26935036361,0x6d0ebe7354eda6ae7e4368dc9,4836040931612] 0xdee8e2e103f03cdae3cfaa476bb91585eb80394834357027d0a8aabc7fabad09f7ac3e829a80030a2e140816afd9fa5beab4e667d96a56c953fa49d527aa77b9bae4e028baeb75f5793619c7314f6968cc2d1e931f8786fe793f344b055d15c0725cb8c8195458d4f9f8c4c7093980ea2127852406828c4 0x2d49799858b78877221e65da626596879789969785d1a69e22e58dc14184) (by decide +kernel)
theorem c11 : Covers upper s11 := join upper s11 0xfdfbf7f060bf83060bf (by decide +kernel) c12 c27
theorem c9 : Covers upper s9 := join upper s9 0xfdfbf8305fbf83060bf (by decide +kernel) c10 c11
def s28 := rsplit s8 0xfe0c17f060bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c28 : Covers upper s28 := Rapid.close upper s28 (.win [0xb9cf702185c6,739043256137782,0x77be682b127845,0x1c7615f3bb903387a1,0x30b49f33bb903387a3,0xed87582b10594a,0x48692ced032e5d0c6f83689c9] 0x1a20ed9b0dc260a3d9fdabdc179f234095228daca48fc4c21a16fdc4d2b860506b5881692d69612a2c1e55faf0fb4aa7c6ed1c19a2461ff196ce5148d9718ce376ea1440760bebcf38deba47813ca312d3e486e22252db0a752aff129319549c760089812a18b052ca8151338d33d6622127d18a44405820e0 0x55799d55dc959348ead012102) (by decide +kernel)
theorem c8 : Covers upper s8 := join upper s8 0xfe0c17f060bf7efe0c1 (by decide +kernel) c9 c28
def s29 := rsplit s7 0xfe0c18305fc182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c29 : Covers upper s29 := Rapid.close upper s29 (.win [0x7b1e9295ccb683f0a7d7836,0x46ab4244419d3df90f0c371327a10099fe6d744687aa,0x5cc9bf2095de091ac07bc,0x213e38f126d95c13f46250301f8234560d7813,0x310ae2356c1fa710a7b6739,0xbcd6f52ef8f9a2049a7a10099fe6d744687a3,0x1b29d52e6e803cf25944,0x570bf01b00b05df023fc867e53aee394cc478dc6,0x6e980c077d2d36bcf1fc867e53aee394cc478dc9,0x2f83a3758096ebea9eea077a26a71e7fd65b6239,0xe8718ad3141ff6188da0ca9d680780189825fb47278a3ba8ebc3239d455b9dd313d744d0ffcd15c6051a60e3e095adb418dd7fc85dfb6639,0xf6f0610ad803af6f462502f62978c560d7816,0x19dfc6a8c057232734] 0x1bdfb28200c614c1d3e995d7f7bf08793ae1712ada1f9dd024a6d9f7099cca57a4a581f65951ffb0697962b66a012b059d0b3827a68c6d5890f05a8cec9a78463c4909dcb92122d51599f53ec23ae039260bb52f437cf30d56f9c06a83d00516fd1f311df6306102349d4aa9639d856c51cca852e50cae07f7007f5d9e70d0d50ee19df07758c4e7c80e04e25c582e973abb0aa64f499dc7e30b3889dcbb0d1280ce556b6144fb0cd3ec8f83c3a1225758afd01544360915833aaed9746637bb54abae75433e1b5d201fd5e81e754e1c42ef592f62529b225b5cfc227380da6e9b9e40920b02177c1d94e6a132de5641310846a6d761c8ff71511e44a26124439911079ae1e388199badbf1a13d03b8efef0203470fb098fe662581ec1586f7715b31cb97c24c3b0dfe3d31975ad9aa9b945c909c92fa78576ef8c44a9262901c0f000531b026259ad01bea397afa757ffd3fa890eafdaab72833fa7fa5dd8660b549a1925b34c80d18b8bb99fcb8988d07faad9c2b1022046ce38a0b6e43244d72426765ea41c8d4c9 0xa1d57c76d87103ce4b15906a101) (by decide +kernel)
theorem c7 : Covers upper s7 := join upper s7 0xfe0c18305fc182fe0bf (by decide +kernel) c8 c29
theorem c5 : Covers upper s5 := join upper s5 0xfe0c18305fc17efe0c1 (by decide +kernel) c6 c7
def s30 := rsplit s4 0xfe0bf7f060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c30 : Covers upper s30 := Rapid.close upper s30 (.win [918894028096966,546779672184707,0xbfd4ec7cccf4c7841,0x29bd70ca407842,1504650533324,1994436189644,8026246895948] 0x3f158030374a2f415d7f3a4a4d21cede71cce3ac5ffb97adad93f25ede8f465c70d9f11fc785d2e3cc68c00fabe4aef2122676390708d3a75ec2f9b0ef8b7589077be6086326e1ea3bbc3abf3fe5c7ac117432bf3c56374c292772405084500f970b2232ca84a26189f6221a498c935a1f981e4806b128bb93e7e34cdc6df44406828dc 0x6e3ce4b159010101) (by decide +kernel)
theorem c4 : Covers upper s4 := join upper s4 0xfe0bf7f060bf82fe0c1 (by decide +kernel) c5 c30
def s31 := rsplit s3 0xfdfc182fdfbf8305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c31 : Covers upper s31 := Rapid.close upper s31 (.cut 0xfdfc18305fc18305fbf
(.win [0x367ec9657396feab02185c6,0x17327707bf4a498c9f57833,0x1c9c7c38ef6ca03c49f57836,0x3b7c0ea1bbf32261d207bc,0x35f5b1cf987eede4c7cccf4d7813,0x1ac8f2954b25720ddca407845,0x11f2efc8c23f37eda81dcc,0x739acaa95a5f864c81dcc,0x2f3fdf9394367f4c81dcc,0x19c629e38206a1a03910228792,0x19a6f5aca78e383a13886103387a1] 0x1c3fc49705f2c09113beed30e222334438fa7ca70ea4a130efefe81cadb9f4cc45eb05d6d297f5767b896f64a7d1c39c6ecaca78b4b298fdc59a273a1eecf59ee778d326508c2324bed85204d9087fb781eb7a2542f98e499fe2e7814e969868e1a6e3dc0a514f4b6c1bf5074b6a6883eb18ec4fa3d030d78d135afce3de67af14945b8eebe75bf667d0566b2eace5b212639f6465578360077c44dc44097be3941991685f508de90d9f4c30842a21ed0726327d73e32b253cf55eebef9fea206c66df553cf99affe1461d901ea06349cb46e8063703ed2918ac6bfe25e3da416eb4099c01fb36dbfea85e1a85013c6ba12002503ba7185d3344d2a174e9aab5a161e793cc886f8625b31a1107b7ff2468d7369721633e38b554578e636ff0238ffcfbab23979ac24779123705f302216e91da21b0649d1730486942d8cd0aca4679849510823167cd0c210a8b1460b3fc11116c5f590407f10fce7dfd914263797007913aa08d54e219558f616ebeb294867bec0b29ca8e4d4a25c359878293bc4bf8451c0d0c9 0x59878293bc4c0489c8ded068101)
(.win [98290721406322118,0x14235c40ab8c9f57833,0x475f8b18a437836,0xbb9a41e860c807bc,0x1445495b4061d207bc,0x101293695720c7b9cf4c7844] 0x174068ad9a15e673021d0e413b20c20ff28c6534832f4ae17f4f8e7580bb69158e346d3e993e949906e3be153bca5c591d9dfc3d6c6b69214f23c1f2335b86482b333d8721b60a3eec966c4297c1c4c520df564b05a88d8243438c317e19c869b12648308dc389108535e2f68993d2d1813f23396ee621c9da6382f300021a9c56724f845d34f202f6292f18ad6476e8a6b8309a5213c63c537ba16d4362088d0b514a911ef86ba93ce3ea192b7613dfc33c4abeddda8337117ce367f0c9cdd39db8333aea0b961228acd9a1a76cac3d2809f109f980bcbe8a5130889d 0)) (by decide +kernel)
theorem c3 : Covers upper s3 := join upper s3 0xfdfc182fdfbf8305fbf (by decide +kernel) c4 c31
def s34 := rsplit s2 0xfdfbf7f060c182fe0c1
def s35 := lsplit s34 0xfe0bf7f060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c35 : Covers upper s35 := Rapid.close upper s35 (.cut 0xfe0c182fdfc182fdfc1
(.win [9031022098351558,324983289907,82698754711713846,0x683836de9a5ba49000801ec55ddcc,369655416755,1138830477242,23556580341836,21586737171,32564140234,89475460704060] 0x89d70c334d323a8117e9277ad0a4b2110913cd79661b4d3f7e37e3706693feaf730e0c594a6edd10c5b58817b03e32799575e731d8cd70502100bb7e0fe680893b7f3b83adea57c1a80474b71a2b0754b9ea9bc41dccfa0671a583c4d47743c888b81d76d8656d9b3dfda84c7c807aa350f15ba92dcb69eb5b683aa8d3c0fac01147f169f1a0063bec1a4f68215db282fc7ab43c40c086b1fb72fb30460983ccc 0x2768496396b70512569cadeb01e102)
(.win [11176998963,72750854539933750,0x6461e0109a5ba49000801ec55ddcc,119253895091,1274157074362,41183126124620] 0x1654b92cdb9b53a9a543b93848f988582fd3734edb0f170a8a18e63f6c64c424131cab04f4a1c18e37d9ee4f7b4f0a4a1a0d8349e73c0a35ec123ba596c779b45e37de6b0f8de7d8a3fdd74450798eccd4937e43fe0a5dc66a9977dc6d78a4815e2db5be0c652b5ef85b7258516e260f8b48b8e023e80a14cf071b8802d700acdaa0563ac12678980b5f60238e10305c6073259916c7b1660983cc4 0)) (by decide +kernel)
def s38 := rsplit s34 0xfe0bf7f060c17efe0c1
def s39 := lsplit s38 0xfe0c17efe0bf7efe0c1
def s40 := lsplit s39 0xfdfc17efdfbf8305fbf
def s41 := lsplit s40 0xfe0bf83060bf82fe0c1
def s42 := lsplit s41 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c42 : Covers upper s42 := Rapid.close upper s42 (.win [0x84f6b021d84a,4694200814828] 0xa1bca1166304d6b98d86db047d83869756910ebcaba1eff66dfa75941c02753226ab3bf47c340d2e0c0b86db6817dfe0b7fc85f9bd281f310214242ed3fcfa35145ae85038269f184afed006db4b4bbf2a8e74729405b97c5bccfdb79878ae77c9685be87aff1beebb2e4d4d1ee4345080f489c5e231bb942131e6221704a6ed2eb0446025466406024ec 0) (by decide +kernel)
def s43 := rsplit s41 0xfdfbf8305fbf83060bf
def s44 := lsplit s43 0xfdfbf7f060bf83060bf
def s45 := lsplit s44 0xfdfbf8305fc183060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c45 : Covers upper s45 := Rapid.close upper s45 (.win [2468939206,559291367425978,12382834121,0x3be3b5ec6f890fc8c3b69aaf448d944,3630446153196] 0x67acb3eac3dbe23260779cb047a10aa40cd489440cb1b081433e6a64c22eb94af0995484fe915bcdd59941f9b19d51708428f5e060993a7d70f8da3631eccd0a9e58318b55d7972c449b40644fe0a5d94ae90e718c5cae62ce4dd77c9c32b41cfda9a7c6c44cf9bee3b2600285ab8ae14a35b2da4d5f986119298984b66528e844ae173c4406024e0 0x5b78893b987850e9694eef1512621e1a261a6a40e183) (by decide +kernel)
def s46 := rsplit s44 0xfdfbf8305fc183060bf
def s47 := lsplit s46 0xfdfc182fdfc17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c47 : Covers upper s47 := Rapid.close upper s47 (.win [0x1d9eddbe5076fc6182200478000] 0 0) (by decide +kernel)
def s48 := rsplit s46 0xfdfc182fdfc17f05fbf
def s49 := lsplit s48 0xfdfbf83060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c49 : Covers upper s49 := Rapid.close upper s49 (.win [1652098947,21139490342842,8265963868903498,69841194441,32693779173292,26895626407852] 0x7af20ec3752381a92844ea2b485b91a4f3586b7e8d6dcbc11984817671695803dadbb0b8eada95e9339ab83ae61a9caa9ebc49cb2d16a6c7e4c8b91105de97fbd74845f8ee4e785732e45dd63d918c9d09ce9ff7b39474e47db98d77cfc5a3e60b5b03ad4a775f10573aa90658dca95b714b3a19bbf5ec3b5fcedce69c78917b609ea4a00f805d2ca218108aed01e9b4a70fe680560a12c6408030e0 0x544ae715996d6370fccf68607a389e723821836281f85f82185f81f8014283) (by decide +kernel)
def s50 := rsplit s48 0xfdfbf83060c182fe0bf
def s51 := lsplit s50 0xfe0bf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c51 : Covers upper s51 := Rapid.close upper s51 (.cut 0xfe0bf83060bf82fe0bf
(.cut 0xfe0bf7efe0c182fe0bf
(.win [0xcb8aa0307aa,3775534534089,0xd1ded625944,7662421309462,8555713464227,2194277824787,2746025933078,4320299216918,644418238771740,736591286179] 0xb019d7e0d8e2e0302b7375d9227fde0c85d98027b818ce872b0be4e0661abc009f0797018d7003b78ef434edc200063821ea278633a38780461a02c0233d716111e55c7eabd0b67a19ee478a818d6003b78c0c11043e0561d54fb7bd0b60e055d6fbc83406b97c3928cc5680b84474 0x85d6847249658d06031a6cdb71c38bd03adb91d942a103)
(.cut 0xfe0bf82fe0bf82fe0bf
(.win [0x4d25b334736d3907aa,2435872591305,79439504038212,22759108343830,52959671617443,27326720340246,1623898159379,30977599959062] 0x2cd8637f3a73389b38f04f447cee88ec9c4c37430d21d209e92ff065254659059e6c725ece6747876bd4e9b510b16039e242b502718356ed1b11959dcb82e1055e56af1825d597cebf4abd431818c94f946a5ca3ead540d05054 0x3f3b82b75f20af961df5e7ab6878cd55d04be107569ec2e084)
(.win [0xe92b736d3907aa,3840891204,983136278,2562852771,983134486,1927245846] 0xa7de6e362befd605a895b35a51c0c3c05c5cb67e304765fcd859159d683696032817e3cc5058203c 5284711077322881)))
(.win [9208368065089516,0xfaee8624275acad07aa,0x6874794b47784c,0x40e53b7400dc9,0xa31336b7d5944,0x6da7bec897816,0x66f2d885c07a3,660398647900435,0x533750f8b7016,0x6f3b2d7933721c] 0x2f5ef7185cac558cabdd13607d99981e11c0583d1b2df94326f390363e0721ef2c8824347ebf0a7be52f54c7a18decd2b4953ba04f8d9731ad915ce078b78019fed9157814047658ec906d53f6efceb885bd9994b8819578298bb7f401c52c70b898cda187c38de580093201dcba02bcc05e2dd82a453a497c291b3bc5f0053033ebf30b2376ea8331dbdc185839a98103a18f72a0f00616140b1055ba1a70f86888 0x674d4387569ec36081)) (by decide +kernel)
def s58 := rsplit s50 0xfe0bf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c58 : Covers upper s58 := Rapid.close upper s58 (.win [7619797245495226,33010776339] 0x2fb436853c61b16c6351214c5703e851e8efca285ac5c56de8eb3612bedcf60b987d45f11e069720836ee891e18ddcf80eac6bd92535a23966f2d93adfb6a9e3591f3de9bb59771cbe155ae69977ef2fd5d3fe2327b0f5f60c979b3ae2993aa36dd780f05d548888c770f57d289c48a9a40ad370a942a24336a3dc18202292d12d9e1b8ef95901408f1217e706213a2c594008ca1025a188a782a70f952f902113102607830f0 0x17ec714b15d414101) (by decide +kernel)
theorem c50 : Covers upper s50 := join upper s50 0xfe0bf7efe0bf82fe0c1 (by decide +kernel) c51 c58
theorem c48 : Covers upper s48 := join upper s48 0xfdfbf83060c182fe0bf (by decide +kernel) c49 c50
theorem c46 : Covers upper s46 := join upper s46 0xfdfc182fdfc17f05fbf (by decide +kernel) c47 c48
theorem c44 : Covers upper s44 := join upper s44 0xfdfbf8305fc183060bf (by decide +kernel) c45 c46
def s59 := rsplit s43 0xfdfbf7f060bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c59 : Covers upper s59 := Rapid.close upper s59 (.win [12061771206,4200728451,1189574659,6028266953,0x32725d4078f93c6d038369944,0x52836cc3cf93c6d03836d944,0xbadcb00791c] 0x99f9d76af399bd49ab2ade75a51b6122bf5685f33d3c797dff73cadef91a38cb13b1d230469244e73939328c910b65a2f530c0ea125d89d7f27c972cbebc85fc680edef8b2d4d9fc6f172574239c0726ca5e2147034240a7fc182a26aa8b8e2292ab9092ece2dcf80f36bd0151dcf10025e2be61975853a6f75547cb0306828d8 0x29e59a26132e6ea1e5e265e1e010182) (by decide +kernel)
theorem c43 : Covers upper s43 := join upper s43 0xfdfbf7f060bf83060bf (by decide +kernel) c44 c59
theorem c41 : Covers upper s41 := join upper s41 0xfdfbf8305fbf83060bf (by decide +kernel) c42 c43
def s60 := rsplit s40 0xfe0bf83060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c60 : Covers upper s60 := Rapid.close upper s60 (.win [0x17c083bbd0c164ad7a88964480498000] 0 0) (by decide +kernel)
theorem c40 : Covers upper s40 := join upper s40 0xfe0bf83060bf82fe0c1 (by decide +kernel) c41 c60
def s61 := rsplit s39 0xfdfc17efdfbf8305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c61 : Covers upper s61 := Rapid.close upper s61 (.cut 0xfdfc18305fc182fe0c1
(.win [1489336371,117451356214,8331699859228602,812300456024138,25187153939,635118464739124,77820218825,8803015940556] 0x503222da4bcc3399d215f2091443521aff82f518eec1c4e2c9e35f79bb6a8912e445006595aba89080b5139ed7f5416796e8b99b08da6fbce972c08880a5490db3119dfe91e8cf5e61b729d44a839fb8f43fdd2d43182ae8d48d7c101bf5a9a724bbe710ab0d4bad3e07dccb3720fb50b97823c401bb5281158d9b0345e00194171c018133887962f53206fc0408030d8 0x1a70a46ec75c6668eb96b8e319569cadeb018103)
(.cut 0xfe0c183060c17efdfbf
(.win [3045886556214,0x4194d546ac007ba,449428332861514,1642161928211,0x1f5c6d26abf2734,56937075464396,2293678165449,655960903110,323014594419148] 0x10bf715cf5e3486dd2996bf1a3cf654759e009133c569e1b4595526964f4383c5c9407280bee00579c866d4106add2b127e106af71a30d934264f78e1251b8446de0ff813f44506d99984af1aaa29382cd7bfd3a0d56bb4c835e856bfb06293a0bfc2fcaf7a9b664c0236f1787cf9b704d354467980385b1ba8316e755c6002f78025eb7880c3283e4c442993b1a50d104362e15cbe03195c1a6750046f2a93730c42ccad9ed2d21bb66c3afb5040a844d8 0xdda63443bcc3cbc07239e51e211eedc22182)
(.win [0x6f8d9c1a63a1f6b67836,0x825a4fc26a5026bc6ac007ba,0x32709fe8bc3f60fe7813,0x33fabead98b3ad066abf2734,0x3db252b0076e7ced4dc9,0x9d30130fc6ae72d0dc6,0x28716b0931f1a2322859cc,0x561e23f4cfa4d1b4cc9] 0x3623d7ee768cb72bcfc066b990e9d86382b6b2cc81efa57726f1635303a29bf40d6c3b0afbe9a8500a4a193e34088cb39979f25003dd7fc34aada279bf5578ab70a49634b3f0de63292c7b8f9e740b40dc3da17302ac24f024fff1094611c795884d8fdaaad04e6d1741f56aa1fa144d5ea8863f9578454dba540d9655793c50ebe7749edd4463485082bff79b7aa3561ab0ca1327b7c71144e09f4803653db7795052230695cbf05902c868e87cc814e5581be0b88c4d90310d132f3f2bd86db9ddc8cc3e359f13b92d7cf633688fc4b4b7918b98e8c6507054074cb94be1c5ac4f11220d30837af777122ef448272cf08205dfc404b21036692ece434b88e120ac35a880bf82049770e514a51df5efab0bfa636b62090b662a47a0b3b9329cca6b86f9f80113b650b1dcffce14d7be16283180c1025952b832633e618a4ce04cba05390ac51f26f2a1ff9819ee666761a31c876cfc48bcd202f10c81d439974554eda96ce3ebd6fd6f09090e5d37480d798d8410997de326cc2b3a89d08d1b0f80bbd77caa06cd78114f3fe2a6028db451c8d8cd 0xaea797be4e9741cb6495c9c325dee93426c291bb1d706c102))) (by decide +kernel)
theorem c39 : Covers upper s39 := join upper s39 0xfdfc17efdfbf8305fbf (by decide +kernel) c40 c61
def s66 := rsplit s38 0xfe0c17efe0bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c66 : Covers upper s66 := Rapid.close upper s66 (.cut 0xfdfc182fdfc18305fbf
(.win [0x3b62afff6d12587833,0x1803070991cb95d2a397836,0x7f1d80ab91b4424c07cc,0x358f5f3d0f9b3e045dcc,0x16d585b6122dee6aa3807ba,0x3e17fc754e12071f784c,0x1eed5ce0068f347813,0x1330ba76198a1e83021d844,0x12a4a82f914455658cc,0xa310b6be077071e58cc,0x201033da9b743e054dcc,0xa0bff6532682d554dcc,0x20a3ad195fa2d5419cc] 0x25bf68205c5fd3d54717f70a6da2e5db545515d779bacf9ba63cd49882a0244284a7c490c28077f7c4273599dba5ca62cadfee3e74ada2919f900db0f99112803907d2dea7154d967ac1697068b1a941a8401976aad5173df13ecb1c18b68a3394a0df2b0cc94db0cbf73bb74cda5aff84c68a61685488fd5a56d4d8b12359f263427a1a0d360dd1ac29085b0ac2e0be1fa4ff9f7fc134b038926f9bfb216c8530826d631cfb0d490829c0c6573f8a1f9283c8d07b46aec9eb9460c4cd6adc87c5344cc1fae3fe996141b7a0fb387c6a938456fcf21e7cb2e0b2e91cd7db391b838e6c44333051a6fd290946ad4782fdccb149a1688bd046a815f19b3090032adb178f3c2bd5e42d8ebc8470181a706c2fae6f0b115443486aa591d0bfd62e9523b77adfd6b3fa083560825261c394d1edccbd97a6c54da65dd4d0938ba43f04141a0c0b5 0)
(.win [0x45a0ded3c27833,0x258c117fff12a397836,0x1b10de33be0807cc,0x88d3edecc24c07cc,0x1ef3312f3e055dcc,0x24deece5d76aa3807ba,0x41fe2c40071f784c,0x2f4decbf9e7813,0x20e87ae68743021d844] 0x24a444fa0ffe716a935943d865813d13233b73fd7a4190276844626fadf7bf5f9e2029975ea6010bea05af0b1db72e2a5300c7820a276229000d7febfeb542c4924c32775adf7720be4242d306e58f76cb2528069d1f012b7f5c41014649b088d5b9f3a176eef86651b3767ad4fb3f323ab176cd8224ad3aeee4ef7b1e6a04c17d398f53ac9118a45069834ce43fd8bba59fa0be64cd8745daf95aa8e148d1d1a0b57310d366d8b64ed2b591177feeb0404253fa31208489 0)) (by decide +kernel)
theorem c38 : Covers upper s38 := join upper s38 0xfe0c17efe0bf7efe0c1 (by decide +kernel) c39 c66
theorem c34 : Covers upper s34 := join upper s34 0xfe0bf7f060c17efe0c1 (by decide +kernel) c35 c38
theorem c2 : Covers upper s2 := join upper s2 0xfdfbf7f060c182fe0c1 (by decide +kernel) c3 c34
def s69 := rsplit base 0xfdfbf7f060c18305fbf
def s70 := lsplit s69 0xfe0c17efe0bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c70 : Covers upper s70 := Rapid.close upper s70 (.cut 0xfe0bf8305fc17efe0c1
(.win [0x2e09d9c4ad95238a69903387a1,0x7c3a4c227c7bbaee507c2,0x26eea74e49b2a2ee507c8,0x4c7e30ca4629fb07c9,0x185e46b8abeb2265002f845,0x264ebd6467bdad8d0228792,0x83847d48dfbf66ad033ddcc,0x6e620a06d7566ad033ddcc,0x16436fb8eea166ad033ddcc,0x164d448f301dd59033f812,0x1dd6384c8a42265002f842,0x1af8a985df2e02ee44dc9] 0x368d3f424b08a5a81a7055d5798986def07f6659a2b60fec4dd8c59408fc1771e077ef690c63147b2d86a215508ffd4f5b3339c11a6e6a2794fa31ca6582edaeaeafa0534a14d26de1e7eae02ebc82aa90dc08523053a7abdc881223671ee92b223db0b5ced55a6d4172a509e60aec084ba2a1980899f5331b58c4d834dc0721f328cdb098deeb17eac7a390be8f5b98747444a4ee8492bf579bc6e0a683c215ea7bb019d0f37f51ce8ed945dd50ccc8de8d0cc4011c367ac852e34492a108a286c00099ae88065c94d87068c875c0cefec10660e05cc8 0xb975e47a27a992bf97e495cb54902e102)
(.cut 0xfe0bf7efe0bf7efe0c1
(.win [0x658fb021a212,396957254263329] 0x653843fd9500891ff9351be077cd96a48080581020 0)
(.win [0x9526666c82e0f11886103387a1,0x37c3b9c4fca4107c2,0x70d9263b5c877cf4d07c8,0x486443523cca4107c9,0x48cc92dd8dd80afc002f845,0x62ebf50c3f0e6d910228792,0x6c9325da85dcc,0x6d85a721985dcc,0x360d279622b98869033f71c,0x282de31497a5022f812,0xe4f8474c14877cf4c0dc6,0x5b2b73ba4dc9] 0x47585b372dfc81b9c3dd6c5cccd994c2d388ac4c7748163fb17a3a3437f25154573108971e2f4e449b68367b72b4d4ec196d9e5be8bbbd155d091572211024d3c5cfcadbcb940328a46238abbb4ee1021a1d6af7713be06d9b55e7ab59a8e6da0a6ee6f4818368849fd758ced9c2e7fa7273b57787ce161a386ac1d65a10581f9da02bbc495e8818fd25accc4cd4467f2bfb8ebe3e62c1c98b379b177af336c24cbb92e56ae71d7c20f7574f57d414f22b5d639e14f584d4a9f83394f53cec49b9c470a5fe5bcc9b6543c44c2be132be27f98db0d340e05ccc 0xb516ba6ed8e5721edac4495cb549030102))) (by decide +kernel)
def s75 := rsplit s69 0xfe0c17efe0bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c75 : Covers upper s75 := Rapid.close upper s75 (.cut 0xfdfbf8305fc18305fbf
(.win [9050785937295297,0x121ed9a8a9fb07c2,0x109f7d6629fb07c9,0x2ff68721022f812,0x6f3a55042265002f842,2153383368,2885501586892] 0x19ec400c3e7a660039377ed4e56fe3a00e2ad53f126994acbd5a0d2d78bad9a2f4049b705420955b111c7158cd534e9764c7486522578313857f2c2fe658322392b472f7f1baa57c4c8bb407c43edb60e25bd2507c6773ad5db19859de29265a8cf6d36a44db114c941fdd4c16460ed51387e48498050802cac 0)
(.win [0x1bb8e75058238a69903387a1,0x20654e622fbbaee507c2,0x4f6d9b5cb2a2ee507c8,0x265c99b8629fb07c9,0x84841c680b2265002f845,0x1a26087ddad8d0228792,34363564973516,0x27c84ece35d59033f812,0x777fb3d8802f821,0xb73a62da42265002f842,42710994379] 0xa11baa5c3d062f834b509257c816d514e4941b0af4b8a3778d960a6f9afc06b5b08b8953596e77bf39fd2d6b390b9e0513806222d2f3eb4928af8506c421e62f3a38e037d837fe87b022050fb1afe4c01d550ed1fb7ed5608e876325499b4fefdd3d5bc11777b9805e2a5699f05b8281d9799c745e8c7e2c7e74d737df76521128e28b56bc50e2e5e78e77c8e05d48c1804402246bb0818b668103d4a080df26c212c12238692014dac7b82600dd50060a834d4 0x19b1eac52c9014101)) (by decide +kernel)
theorem c69 : Covers upper s69 := join upper s69 0xfe0c17efe0bf7efe0c1 (by decide +kernel) c70 c75
theorem verified : Covers upper base := join upper base 0xfdfbf7f060c18305fbf (by decide +kernel) c2 c69
end VPrice.Cert4

namespace VPrice.Cert5
def base : State := (33,0x20bd83060c182f60bf83260409326040932649783060c183060c18305bbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
def s2 := lsplit base 0xfdfbf7f060c18305fbf
def s3 := lsplit s2 0xfdfbf7f060c182fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c3 : Covers upper s3 := Rapid.close upper s3 (.win [0x3eb06e302185c6,0x41242e90218783,434039460988860,0xa7c9b0e007bc] 0x1f520e9a20e80f14995eea15e3843a424a081c38dbb73191bd74b80aa47339bce04149432a1029fac41210f0889d442a811780912a8fe084bf552856aa851122956360fe4df754109d78009ed90260983c60 0) (by decide +kernel)
def s4 := rsplit s2 0xfdfbf7f060c182fe0c1
def s5 := lsplit s4 0xfdfbf8305fc18305fbf
def s6 := lsplit s5 0xfe0bf7efe0c17efe0c1
def s7 := lsplit s6 0xfdfbf82fdfc17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c7 : Covers upper s7 := Rapid.close upper s7 (.cut 0xfdfc17f05fc17f05fc1
(.win [12803377082,0x4fe75e2da890dba22783695c8,5181024507228] 0x15d181d8bc145b0b484b16525d26aa41b67f115d7ecf03da571d667bab52db99e81c38c3945f0f5bb74590359b0aabec4c5bb52f2077ea823636477169f10a4c2e76ca26aad68755ab39a8f5bd305f079618d4f650c9377f9ddde25bb5ee0e0a997b319754442e840d98c2a4825105ae0814014102a628787982e506c614212f10070e098712ccc48ea20d503e7c6406028f4 0x5eec4ea9ada0c93576a6c12102)
(.cut 0xfdfbf7f060c17f05fc1
(.cut 0xfdfc17f060c182fdfc1
(.win [963774339,18530195530,2807658499,0x855aec702c7e0c4bb848aa24558a3f4ac887bf3647156437f4edbc6bfc127b276053ea856fda891c8,0x27f315c32ecbc82276848cc4795c8,9496451269,0xf72a3b0179c] 0x7466858d3d149bba67e157b238c3a7b2ea3f6c0a58abf14bab6b9dc91653acf48ef8faa002b3aa80c707d1566fe36ef818215bd7e6a2be931f2431767737f7039a9819dab5e32b93acc4d3a3b1017961cdfee484f41d59f051869963aa6ca9048aa6b9c712a9102ced29087222cc43839cc500ca2f56f4a657ac425185ce715c4406824d8 0xdc493576a6c12101)
(.win [0xbdd73cb5fbe61d4c64cc98c0e079a,0x3d3ec2c9321e8200b9b2b2b1ccc4795c8,0xd6ab304b7dcb537826,5488835888048812,0x6783e4e858c5,681389942950,85458594396323,0x1d1219d8de293b9ed331f63ec55a79c,98863520421779] 0x23e0bdb602627b8cc29867567e843fd6964bddf973888cc53075560eab549f426584db9b38f0e4a4310c65dd439cdb80557c1481a1432686120454b0a530840c08a6a9be81deee436dcf36dc97513459102ff3edf119368b9d8243fab44cbc8ae546227c459d6f63a03256d2ec7d7f8169e0129c30d315ba5cc16d10a8121ccba3b8fdcf091b2ce7c1ccbeae3f225d24b7ffe772747b79ed2cb49de668b9b3eb8a271a91e4b40ebdd1140d860a0 0xf866a67367a26c2a101))
(.win [435335471400390,252905347,1349285891,231300293,2434619589,2669290354860] 0x3390fa7db67359a44606e20267ffae4216243643c08b188398d52142d5aeaec2ff7e05fc9f56f35697f799d11fb11e809db2f069f74d80a3f25a8a06b9993324bc472bbfc6a03e0c46f6c1ccedc0bff9728535810794caab93d62ca7354ef43fe6efe6aa5280264634e50a908eaa54446e6122969b38da9e240581cdc 0))) (by decide +kernel)
def s14 := rsplit s6 0xfdfbf82fdfc17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c14 : Covers upper s14 := Rapid.close upper s14 (.win [46671005587,0xcff3e065dcc,0xd48992a397836,6585225578444,184812505018,0x45f192a377238,47856835781,3603913930,5986087477] 0x25f50ac5956ba6f6b51ca2836b0026b112bb7500fca9765a3110c1d5e0ccd7167881222d95dc33f11c3ea06a7067b29605c5e5e91d68203417e0d5066c0c16c81ac47cc4e67f42e82176f16a7730058d9e41a19a693ce91b49925fd894086e743513aeccdbe7c210b608e101588af408e6e9b48c64c43495ee35579edee18b49369bba479c011f71248ba5ce4440802cd0 0x578a9d9fe6baa6a6e81c082) (by decide +kernel)
theorem c6 : Covers upper s6 := join upper s6 0xfdfbf82fdfc17f05fbf (by decide +kernel) c7 c14
def s15 := rsplit s5 0xfe0bf7efe0c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c15 : Covers upper s15 := Rapid.close upper s15 (.win [72679129024460,0xb0475b49f407ba,7331371469101130,0x481872b02185c8] 0x1811c1ecb0ddc1d39d5475989fdaeaa716a96199aa9a7fde1cb5fc3b9011c5d0bae2178a6f8c941633d4dfa325b471b27329641feedf2d7e93c6daa6b60f4467df5dfd07ad9de22ccc992d7ec0bdbe043f194ca75f5816a4e1aef5c3a20604f8afc61a7f1660983884 0) (by decide +kernel)
theorem c5 : Covers upper s5 := join upper s5 0xfe0bf7efe0c17efe0c1 (by decide +kernel) c6 c15
def s16 := rsplit s4 0xfdfbf8305fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c16 : Covers upper s16 := Rapid.close upper s16 (.cut 0xfdfc18305fc18305fbf
(.cut 0xfdfc182fdfc18305fbf
(.win [455360055187,0xa29a071c5dcc,1894732822582,0x25c747aaa3807ba,0x7f5f623021d84a,0x6f43071f784c,196590046662,582741025337,68590265913,0x80c3b20c19cc,29350784932300] 0x68febafcfe49c70f9f29e8b689fd96c2bcb70e83d8f0a35a1d5979614d632469c94e99c8c0c3eb8aacf04da31c1c1bd534a13213a428c0025ca3de2fc41f89c75b17bf1320646fe436175ac479b065f722607154fcf2799265924ade2177f518062b5bdedc00297180dba35f939330e8cb6080bb9e7e44acb9a61441d88a5593283d8ea8436ac49a47882168051ae2ca09a49c11ba21e52acf249d5fa0c29fe598de718122e730e60983cd4 0x61a80a6a6e826081)
(.win [79787726822860,13970864179,288086456374,90504591574988,0xa82decaa3807ba,70407518386252,420262273593,2990498359] 0x1033815760d5e10e585c896ded477d0c6aa0eddb99d7626b9271d130d662eb5facda457a45bd36a5037fa23400431f323dff5e2d72f75a7eb2c88ba433073ff77fd88e96dd850df48bf4633520e887d573c34f63c0a5d12f3fc3b2bd930a70a64d10df4ec69abc6b6cdcc6862c95d8a005f25425f52c5f518197047e1045f55408beeb40b584e84c43019490204783098943b2931a609830c8 0xbeea6a6e818081))
(.win [54145714067,0x1348e5a86717a49000801ec55ddcc,43541821491,240370546742,3152198436812,0x3f4a3b49f407ba,0x9eae7f021d84a,0xee0a0e6623c,378777526844] 0x3c2fc7383bf2f70faf904ebbd36754343eff700395ffe2a54cd5b153b92650cd0c52bd783cb9d48cc19062f58b08648d79820ec38df83bd4216f6547fc4dcf4983dc9491eadda256cff8c34e12d545a4295ac7cdd0fff6c7387f63080307c 0)) (by decide +kernel)
theorem c4 : Covers upper s4 := join upper s4 0xfdfbf8305fc18305fbf (by decide +kernel) c5 c16
theorem c2 : Covers upper s2 := join upper s2 0xfdfbf7f060c182fe0c1 (by decide +kernel) c3 c4
def s21 := rsplit base 0xfdfbf7f060c18305fbf
def s22 := lsplit s21 0xfe0bf82fe0c17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c22 : Covers upper s22 := Rapid.close upper s22 (.cut 0xfdfc17efe0bf83060bf
(.cut 0xfe0bf7efe0c17efe0c1
(.win [0xec2f32da627b8875033ddcc,0xa88d73fe1b0e6d910228792,0x1e5d55a28e00f11886103387a1,0x17e1841107150cd8a8c002f841,0x163137116bb4b298a8c002f844,0x96843ac03d80afc002f845,0xc26e4e36c0c107c1,0xcc202f7cbcca4107c9,0x953a2c2ffa5022f812,0x1c8e4b9059002f821,0x246460f4147b9cf4a58ca,0x3b36569ae482bcf4a5cc5] 0x55e650c6572b88b1a8a689ce77ff9e5def246909ab2b3a7f4bf5f39b9df214ecb7b027f229c4ef97ef45430eec5570dace64ef189bb4e3b588f7a6e431c76b0da2724256f147b7a0f33a971d90b5c2a32a9b7811e5f13dbb651caf3c3fef6a6ba5e878bee02fd4612c81bf43ec4746edaae0e965879f01a7768e5e74cac36024b6a0863156e7503f536aac98222a6eb659935a6f829099334282a8fd1698c3793697f8d1949ca8965a8a889dd15ce6d199b8f3b2152dabd03c827a808250150803d9c8047f3a9fb02eafbd0503fe3d89cad92e009fb094040e064cc 0x3c827c9dd1daa4b587736fc8ac902a102)
(.win [25336575712716,0x1323f7cd0e6d910228792,0x2ccfe26c60f11886103387a1,0x16239e13b50cd8a8c002f841,0x157026d574b298a8c002f844,0x7a13507d80afc002f845,0x60304a3cca4107c9,0xfe99bfa5022f812,0x210096bf8889033f821,21572573748428] 0x1fb1b3473b5eead4490f252a145faa8dd95039cddf728e786b4db47e85b69c11a8e8c6a5f42b0262b9e6ceb1a0adb0f5f10f18d2410a134a2ab1aff50201b6f2303730a1cd8fb44db51ad12c787cc7d5bac9ba3bf48e97e37dfb42ae5baed126c32da0df79b6292fa5f121208275e15bf0682ab43ec88bbe664050d2205da1dfbe69081235f631fb4f3f47654feeaf8e023163520222222309838c8 0))
(.cut 0xfe0bf82fe0bf7efe0c1
(.win [0x5b84da150b8875033ddcc,0xcb70155b0e6d910228792,0x2a94765334b298a8c002f844,0x9c4a5ea4877cf4d07c8,0xacbf58bcca4107c9,0x1406897c78889033f821,0x28a782212b8875033ddcc] 0xadb963184bbdb2e207f80e8568f4277c1dd7f682d7ebe5c8dd343ec20fa284dc306d86a331760b74814be916d975276828ce92c9640c6d06c535c222fd15424b43b19eb95712160a27a745048332de133f8a8aed23a37e1051612e4330f29a2a95c195a56f68ebddacce9c68193021104326472d97c08eb71d46b4c77e0c70021a71891d2c1a52fd1f8a9c898128b84bbba9e6ece2d281efe18acc82f59bdec04313ff6cc846499a0076d82dce4e409838e4 0x38813963962901e101)
(.win [0x692825b0e6d910228792,0x435124734b298a8c002f844,0x1e2abd44b0bda6cde8e8e4853d07c1,0xdaa08bcca4107c9,0x3a953b675be899c613e81df447f821,2800279377356] 0x6e8747baece1ad11569455b36d2ffb9ca703e4e878fc85fa927155931650fa95bcc95a0fad63bef80e5090b4154c49983f61da2a2f57bd5805260968e2b60c488d07948291efba54666f02fc5db93d44b4c49f2706403c75feb4ef0c366039a764104bb63d275c4981f17a8af93eeee264e37c3015d80bfc06fae37312a3d89a861058f94074012600693270fc24b307a5a101ade20ed187e2c240802ce8 0x2c439639629016101))) (by decide +kernel)
def s29 := rsplit s21 0xfe0bf82fe0c17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c29 : Covers upper s29 := Rapid.close upper s29 (.win [0x115eb3040cf2a90228792,0x1ab501788e678a9d103387a1,0x139576f36ec881324002f841,0x82e2c0b6e7781324002f844,0xfc4ebf8d6bae4002f845,0x131fde6fcce8e7d07c8,0x3dc3804089b507c9,0x3a7d248a0d1033f812,0x8de9cc8388a0d1034f821] 0x26b0612c0610c675d86974a0d10a66fd617c6cbb0166c9d86fedfd07c11bec31859a680229f962a7d1be6fd0a85991cbd4752417fffa2865b0c48ee7d288c3372d8a9c901ef4ecb393e4e17c4513534edc4cbf77c4b43110303e66d7b781f3cce48630c1d52f6a27873840097a8008aa96a60983c90 0) (by decide +kernel)
theorem c21 : Covers upper s21 := join upper s21 0xfe0bf82fe0c17f05fbf (by decide +kernel) c22 c29
theorem verified : Covers upper base := join upper base 0xfdfbf7f060c18305fbf (by decide +kernel) c2 c21
end VPrice.Cert5

namespace VPrice.Cert6
def base : State := (35,0x8305ec183060bd7f060c9812604981260492f260c183060c183060b783260409326040932649783060c183060c18305bbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
def s2 := lsplit base 0xfdfbf7f060c18305fbf
def s3 := lsplit s2 0xfdfbf7f060c182fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c3 : Covers upper s3 := Rapid.close upper s3 (.win [0x305bd04dca3f7823,0x54910a702185c6,0x36801b2d0218783,0x17e6c9949f37836,370509644302268,0xf69a400c607bc,0x7c8072b2b97022ddcc,0xe5632e96cd022f86c] 0x1224f4819136f2119e8de2c05e63823cebaafacd473ae24f2156e8a2d72908a3c4b3edb690fc91dfbbc89ba8f66fc8497d4f5fd772ed41dfe0c9f4649de6fdd610f7c070c2564b370624dfc933282f779102896258356cd68d36effbef5f7d6e986b1132e51ae1188bfc172c1623ad4f8869ed61071d1e21c5589c2d629a8927d2f7a11fc27242e8425b4f896965063014a544105385c552564becc640a840bc 0) (by decide +kernel)
def s4 := rsplit s2 0xfdfbf7f060c182fe0c1
def s5 := lsplit s4 0xfdfc182fdfc18305fbf
def s6 := lsplit s5 0xfdfbf8305fc17f05fbf
def s7 := lsplit s6 0xfdfc17f05fc17f05fc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c7 : Covers upper s7 := Rapid.close upper s7 (.win [4607697557226950,6168715141711802,9212146818508,0x28a0bb77a22434efa7434479ceb9b961746fec48f072de8d59353923b93a78889bb364fea9b5de9b9cb8e2e6dc991c8,0x23427ed9599413b1e4c4598c5,22919916033372,0xe9993b9155c] 0x82b82f79af9c959eb16cce3214986b0a51526672c587fe8d9e51e1c1cbec253c44db5e07d5f0d5347713831356ee7d11ec11f3ed2376adc4466678ed67e62cd7bcd167e075bf4984e85b3d123cdf83d39a63bf002844e97da6e91a6f5a8ab7b8066627c74e88f1e9160fac89b8992e736d813b0e3d7cbe4ae36f33f4fca92098b6370b508018342199736adda70fe4b634210688d8e0308034dc 0x26148fd9326c16101) (by decide +kernel)
def s8 := rsplit s6 0xfdfc17f05fc17f05fc1
def s9 := lsplit s8 0xfdfc18305fc182fe0c1
def s10 := lsplit s9 0xfdfc182fdfbf8305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c10 : Covers upper s10 := Rapid.close upper s10 (.win [653443574367686,3184723843,0x3e670f021d84a,0xe728502188c9] 0xc86d5aa9a8239264ae032100d43e0cd59976258f9629294b605d02a7ba567ec8ff9630532eb00632e409fc575d1b259ef4e8356163e23590a8d591c9264802c07581f500aea905dda4105c2a884eb5bdb7b3643ef0facc7584c57bfc2528ba02b67a67ad5fc6cf554a0e68e4b041e3c8b506f9f8d1d54082a099b10606824d0 0) (by decide +kernel)
def s11 := rsplit s9 0xfdfc182fdfbf8305fbf
def s12 := lsplit s11 0xfe0bf7efe0c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c12 : Covers upper s12 := Rapid.close upper s12 (.cut 0xfdfbf7f060c17f05fc1
(.cut 0xfe0bf82fe0bf7efe0c1
(.cut 0xfdfbf82fe0c17efdfbf
(.win [0xecdeb2a90793,557120155355034,0x537ddbc0eb5dcc,369851319408837,0x1ca43a80a14acad7826,920355480864538,0x3d84223c715c8,693248531921059,720041495787686] 0x705b8c13b14c698e21669a111a8094844ae97d41d0c98b95ffc0f1a088b3f8278ed6dd6779f856aec6d0d7dd3d0c8fb56819e8e18806c7460efebcef652eec920a10661d8eb148441b6ae9bc710ec90d24a37b3b42c35de8999fd7ac05203aaa905ea1936cd962a4c587f741ea436c61cb4d8daa72aaded4f693555e9ae445c945a984b26fd9971a48953f910415d27612430af6bcaa27e8463472a3b47f99b6b0ae48b0fdca38488fe728e3a70e86498 0x1e748883b9d75c9034101)
(.win [229086266822,96352238001612,365446518981,108293878328,1666021001146,273946187208,1556273854518] 0x7d2e953865a4a863a1434681d700ebb09b49c0e092a90c2078127eb3590900346a72c4cdce6de8e681aab57d170d8db5f29e8ecda709a4dad767c0d27882c873899d0be56ff8ac8cb83f4a8a4a05844cac2aeefb9f658fa63d398795203fbbdcd755c4f673b161323fc643ce5bd9c610dda2046dde14ad3e086a3ef1e025cc80e2490e155b728d7562625068c7e6b635f16b86f7a2a14e73f80fcb13d961af23d8aa4f5d9997b730fd6921aed0beee0309840e0 0x4e8dcb4ceb99d974014201))
(.win [0x688ec702185c6,0x6db584c137836,23068301386,0x25ae8e25222c63571c77f83795c8] 0xe84bb526e284dd99b732cf8eb4183f5a550c35ba28dafbf4633ffbf15c2b5197201da65be7e88d6eb406f9821cf9114609293e4c0a5897d8cb8ec7dcbfe5e03fbe0008cc5cdd0cf8321099894ec462a2c7ed3242640c5353a3ede54fa3e20a6bd817e1c2a8402a7957f3412916ed5c1af3ae7e875e1ea19f357b161959d8c4bb2ac5220761b393e7ed082050a0235ce406828f4 0x20653e762900e101))
(.win [0x79cbe302185c6,3232696195,8528926917,0xbcf598078ac] 0x31445429481b22ef3c78d131bdade5611644713fefc7c2772e0d87acd437991a62a6bfcebeaac677f6b1cff77be43963bd6fd6b4f054bbc20a42ffa8c15a45493df677a54bf5a2a32b3dae8df40497561716a048329833a768ae3a5738af2e10219ef4120e0af6137ad9b075734ac77a29107dc172e4905e24ce6e2eff8ad36c7e09f81d740c9896e2306820e8 6977413187707009)) (by decide +kernel)
def s19 := rsplit s11 0xfe0bf7efe0c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c19 : Covers upper s19 := Rapid.close upper s19 (.win [5740068906042822,734725216630838,0x2b8e488b8a07ba,5728678190540,0x17d40513938753bd6fe436d8c5,9395070517,19687369891052] 0x173b47149e108ef703cc45364769ce98d1042adc3e8f24080a72e088f1d615071aea0449613fa0a64010e05be0855e793da9659e3ada1be6ee660b6c10010718a3d121eba2f7dc623e5f2e204fc78df15e0995f620497dceec4c7ea0e7e074e30c37d3eb8071910bd75c741ee70fa352693a377f7c562b4c6aeaf7abee0d3bb9bd02bb1e28d7842c04044c170f2acf6006b0047400c381127d2a67033a4c408030e4 0x21e653e7629016101) (by decide +kernel)
theorem c11 : Covers upper s11 := join upper s11 0xfe0bf7efe0c17efdfc1 (by decide +kernel) c12 c19
theorem c9 : Covers upper s9 := join upper s9 0xfdfc182fdfbf8305fbf (by decide +kernel) c10 c11
def s20 := rsplit s8 0xfdfc18305fc182fe0c1
def s21 := lsplit s20 0xfe0bf7efe0c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c21 : Covers upper s21 := Rapid.close upper s21 (.cut 0xfe0bf7f060bf82fe0c1
(.win [0x29b8aff02185c6,306283153338,8185399483852,9925384389,64661767333564] 0x12774a12912c09244c8bf707c796fbda4f864757ca30139799d234d839bdcf56f417247365e2e9b08914ed731a29db7d773df364586a5e3d9e729ea894ffcf1a1d498238973a07265d4fcfe4897b073b2e3188466ce724fd6a82bea1c924aab2241b6337d7fe066521b77576c6ae5ef5e68ba0677c47b03f5a27bcc0d7ca6ddbf400d5f512db03101fee30a2015e6889cd401e514490b560372e01eab4e04688207f211104409030ec 0xc44e77596a6c1a101)
(.cut 0xfdfc17f060c17efe0c1
(.win [0x8e453cebcf7836,317720954810,143634094154,0x7b9d088a19cc,229070407578,562167306437,0x6a10df1f6dbfd6d465cf19ae7d1836638,0x399b68ebcc7238,0xf5b3da98816746d369f6f83795c8] 0x48b0352abc09b242c47b8c00fb92b1c7d50748631eebd575dbaf5892e57fbef3468ad55fb5bc2397990a9a1379243ab5637d7125d3cba7e296287c9bdf1ecc939a6d3dfc8c347ab95fea45334118722b4584b31957d3aa4c2ad903e0cfe3d9565f5d61121eee86289ee127be18181fcf5e019b5c1e6c97db995fdac5cf4afcb5340c2c22c840cb766c64c4193bb09234ac33d60238390abbe6102bf7b26b402c4ae112d195995240409840d8 0x87a93757894288fafbc6859a580ff02ff010102fcff0300fe23920601fdfe09fe01fe060a041e383)
(.cut 0xfdfc17f060c182fdfc1
(.win [29453715347,1192652703619,127357683635,802942093242,247443585027,82627681786316,353296858421708] 0x6cef13c09284d9d26aea17c5b3bfe55cf3ba96caf110ea435cda39b2e1f4435754ebb5aa85aebe16e66b883a56c53a1bd0c0e82be69f23a65377998ea49d7eb60acf378a6951a998ed7c8ab897de6f49d824d56c0dc5284969e4e4533ecf0e9fb124b5b7283bdaae0eb5d854954c681759103207e7cfe9c2ca4b633621654071c95fb1e35f8235fed4f2740218802b25018eea51ca8798b8d7ad4f1d8964b212961430d3f844182c640983cd8 0x527c76969a3a39b9f6c1d5d400a7a93757894288fafbc6859c29a05fa060602020a05fdfdfc1c383)
(.win [0x829011b40793,345513661302682,0xc721574b58c5,0x13ce95f2fd04c6f7826,0x44b7827ee805d478103e1d0f837f8a3,0x7830153c071a,0x7871ffbc496236190834efe3edc6416a2a754781c9895c8,0x38f42fe675470bff78cfbe98fe047e8a6] 0x2595f841f4064c540a8953320670788e6025d7e6304d6036227783aac3b8c34c572f058959835aa9aba70a9d7714c99bc1d88f82b933908d026a960e6c1c68dc964179176a6b8e934c6f28b136acbe898f65713798c115673f069620c960376309e16ce7a1b438ee37e1460d3cf50caaea210ae2e82fac5fccb04745c0d87ee0ae25f28e354d2041dce338f9ca8b0c2b3ced44c833ae593a01eb2f988077f90402b40e05c98 0x65af433bb3d5373774d0395d95c9034102)))) (by decide +kernel)
def s28 := rsplit s20 0xfe0bf7efe0c17efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c28 : Covers upper s28 := Rapid.close upper s28 (.win [5783584440944070,0x5b23c32b477836,0x171e406ab4607ba,26467726990796,0x1f4a79c3a3e888d83e79c49e047d8c5,99946660125932] 0x15c00d6d178bd16fe5f2117c1958b0f3adec70c7c954b3550d9ad7471fbcd6cbacf11f820de675eca1f81853b7d48879162d687855ec54c8b1dadf12d83264e731fdc5ea47f4f39ee233ecc536fcb23769b3c19da80d4572cb7028db558a72ffa8394e15db713bb3f518e76830e4c89408f456ad69a30a32af288d35075f689b050fc7b9d01c78836df244912d2f93dfe6acfeae707ce0077659236328351bec1a6a631a584267a436c2806a5b11bf18850983ce0 0x3000677596a6c1e101) (by decide +kernel)
theorem c20 : Covers upper s20 := join upper s20 0xfe0bf7efe0c17efdfc1 (by decide +kernel) c21 c28
theorem c8 : Covers upper s8 := join upper s8 0xfdfc18305fc182fe0c1 (by decide +kernel) c9 c20
theorem c6 : Covers upper s6 := join upper s6 0xfdfc17f05fc17f05fc1 (by decide +kernel) c7 c8
def s29 := rsplit s5 0xfdfbf8305fc17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c29 : Covers upper s29 := Rapid.close upper s29 (.win [44685199251,0x379fab0a7b7836,0x345a8f0a7a07ba,6757537708108,0x4e4e570a656380c799daba079a,0x91c8e611dcc,0xb755ca15dcc,0x194689c2a1c6f9143cc4591c8,0x339eec42a1c95de1d4c4598c5] 0x1a5165528b5d1d3e91001f2529a0f07f146269adb6024adb19cf7f2c66e8ff1cd1b94e40088bcd8ce1a60a903770fa331562834a8824d5c5d80fd16004a1b9d3a7ca344eef18d4559f0d41353cdd422125226a2db24c264bded8c5062435741658a7d188e717a28cc7493a27ce46bbb5b43b7b10b5054d4a70d80a7502c77986ca421df109144e167b0c748f9141167c408030d4 0x4ff48fd9326e9d4eb92a76380a58de71dd41a103) (by decide +kernel)
theorem c5 : Covers upper s5 := join upper s5 0xfdfbf8305fc17f05fbf (by decide +kernel) c6 c29
def s30 := rsplit s4 0xfdfc182fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c30 : Covers upper s30 := Rapid.close upper s30 (.win [0xea50c07833,0x2c16923aa377836,0x3abb9f52a3607ba,58514753812556,0x26addec1e6169339522d7ec55ddcc,0x6cd817d2e98ef339522d7ec55ddcc] 0x1015b08ad4c8c48d01f482d1ffa81b28f04002ad5f20b16f888e621d33fab38253d7ecc0b80473c36fc8232d70683103e3bd1e3548b6e27bb919eebf1f8cd87ebe85dc30a1da5a619a656f2395966fc0fda2a1403b8b23061c0cf20272a1c7ec5fe46cfbe10653092cfa6826d7b1c993518dc47a25fce7086a1b17d08ff230a84498 0) (by decide +kernel)
theorem c4 : Covers upper s4 := join upper s4 0xfdfc182fdfc18305fbf (by decide +kernel) c5 c30
theorem c2 : Covers upper s2 := join upper s2 0xfdfbf7f060c182fe0c1 (by decide +kernel) c3 c4
def s31 := rsplit base 0xfdfbf7f060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c31 : Covers upper s31 := Rapid.close upper s31 (.cut 0xfdfc182fdfc18305fbf
(.win [0x9cef474d783c,0x2a568c02fce68cd0228792,0x6df534bb0f00287bc,0x413acf299ca3f07c9,0x647f225fa1022f821,0xcb6c5cdb060aaf002f844,0xd426542819cc,0xb9e064c819cc] 0x9643f7174ebdde6c66bdf00528aa625b4b9f9076bbdc6bf988491c5cc0a447eab506ed319deda270ee87741215e6956c19e0d0460d8188638cf67331f08cfa2176fdd116d1e998e1d6d7a68ec3ef038bcd874d929a562cdfa156c3006a8e36ce0e5e9d92ba0f47f2724f7e23ee7380eb0c57c4494ec47d67818f525f7b73c2b67ceb40711515198b029bb810f030749cc3b214cbfd0807cb992ca2201f47b1c3d0237012ea0202c0b3659ff30a844d0 0x6b069b9e681e081)
(.win [6884418222140,6884734498876,19125707569212,0x638659ce68cd0228792,0x638659ce6d8d02287a1,0x83f608a0700287bc] 0x149c043e80930d0b6636c890637e4b08b9f873cd59314377c7366dafd21f5168d2ba0eee4fd2e83a3a36541940837fd3f699e6f548789df0d63dad37bcc31ac2d10c5034742c3a668eb0400dc98270fc0c13fe067080287c 0)) (by decide +kernel)
theorem verified : Covers upper base := join upper base 0xfdfbf7f060c18305fbf (by decide +kernel) c2 c31
end VPrice.Cert6

namespace VPrice.Cert7
def base : State := (35,0x83060bd8305ec17f060c9812604981260492f260c183060c183060b783260409326040932649783060c183060c18305bbf7efdfbf7efdff3e6fdfbf7efdfbf7eff9bfe6fdfbf7efdfbf7eff9f38102040810204080fe0bf7efdfc183060c081020c183060c18305f3e7cf5ebd7b0a142850a1427af5ec2850a1428509ebd7b09ec2850a1427b09ec27af61428509ec28509ec28509ec28509ec284f614284f61428509ec284f614284f613d850a1427b0a1427b0a1427b0a1427b0a1427af6142850a13d850a13d84f6142850a13d7af5ec2850a1428509ebd7b0a1427b0a14284f5ec27b09ec2850a1427b09ebd7b0a141810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041810204081020408102041)
def s2 := lsplit base 0xfdfbf7f060c18305fbf
def s3 := lsplit s2 0xfdfbf7f060c182fe0c1
def s4 := lsplit s3 0xfdfc182fdfc18305fbf
def s5 := lsplit s4 0xfdfc17efdfbf8305fbf
def s6 := lsplit s5 0xfdfbf7f060bf83060bf
def s7 := lsplit s6 0xfe0bf7efe0c17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c7 : Covers upper s7 := Rapid.close upper s7 (.win [0x5c1452cfd522d94e8d54c4918a1dcc4787a3,0x11b594fb58316807bc,0x534a3fc930514c4d6c4f46758d72386639,0x1ae34cfd866869a7ad8b949ab54c4918a1dcc4787aa,0xb00b8d12d6975d1d83968f2ebef837d944,0x83a203ccb7b0954ed1e564d98c0f7816,0x6eb3e9059b1ef7fece0d225cd3f8378dc6,0xa73cea9a3f7a15b8ea0d225cd3f8378dc9,0x23063124edb34aff7913,0xaafc71aa09d13eedc7179c0f04b1827d5c0a24b7916] 0xbc4e83d764902cca1871b96c67cf32abcea91e34370845cb5d3727b8484b79ed8ed510ab9127e954878cea02812cca0cf1aca3c67edc9cdc6e8e2836080d5f7c2d69a401b201fe706cd7b248c8b63a2fe0d5f59ca2168daf1c3f56e0ec2d12f131880d8a5562b77bc9b685613b22da31233983d2144ff0fc02767aedc110f5c71b4fa677f4e949e93b31ea337b03526c15b577f82ffc75239ed876f5f2e0f0c5be2e67133124c92795f380db530aef6f77dfec1a96ea64897f4d0711df69b3f7e8df6512d00921c02b12388ed6ba62cf09a4a1d6a055ebcaa9a8cdffa24eb568e5eac1f004f9da9f88a84c2ace982ecd24a65f2629aa8bd295fcbebde825bd5e319e0f02e9056e76960f2b5dcaa5714048a35f79295c65fc959105b71a1cac850fdea1da1d8f388925386137ec514894cd 0) (by decide +kernel)
def s8 := rsplit s6 0xfe0bf7efe0c17f05fbf
def s9 := lsplit s8 0xfe0c18305fc182fe0bf
def s10 := lsplit s9 0xfdfbf8305fbf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c10 : Covers upper s10 := Rapid.close upper s10 (.win [0x8a8ff02185c6,1919619565500,231436720588,2864425471212,1541760093420] 0x10f3b0014a50a0fb71252c30ef3873c5f2b96f6847aa28acc18433069b4358762b08a0addfd8277a0e76ee440b375054e369c23d80464ca19ddee869e30c46fa4b6ccc2eb78656d1b3670a36865054cc773997dc95a20b32e7ac9ad955e876c4b469ee695c7e5ff52ce808cc257e30e729208c2a461a691f13e6ed7d5240581ce8 0x23d492b92b900f396499d3016102) (by decide +kernel)
def s11 := rsplit s9 0xfdfbf8305fbf83060bf
def s12 := lsplit s11 0xfdfbf83060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c12 : Covers upper s12 := Rapid.close upper s12 (.win [0x77d1a90218783,0x1395cfe0da7e7557aa43307841,0x2f6e45c2c287845,0x25565a6e53bb4d7f9930164ddf5885889c9,0x225a1022bddf10f2c0783687a1,0x36d784f686f0bb1b06706c3b7b5fd8de048d94a,6795126378412,33660199899052] 0x6929dc7ed134e142e891825619ba7353834ffb7907f34c12f59bf582bd7018dda49e745265b1db079aa011fabf37db2d7db8916b5e5f460a27e4364597306b41e49afc767cae20bb5ea81c54c10d7f5bfbb921c7ed7944372514cf734647f0f8f2db032c235cfb4f04e7dea2030c15d6e61c44109f49c8d042310ee94657d3384feca1d27484f9d2408030d0 0x25706dadd81c081) (by decide +kernel)
def s13 := rsplit s11 0xfdfbf83060c182fe0bf
def s14 := lsplit s13 0xfe0bf7efe0bf82fe0c1
def s15 := lsplit s14 0xfe0c17efe0bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c15 : Covers upper s15 := Rapid.close upper s15 (.cut 0xfdfbf8305fc183060bf
(.win [24228464070,123885258627,3949556533180,0xc9a93ea07bc,17867872580,23907686724,97001867169,196041838025,906170275,51365950787052] 0x86d1b20bbb8b8b290c51d6e7dc40bea6c031a1e63356f033a3ca7534e253a666ca82df980e72a3d6e1f400921316b4f89e3c3510588654d2e52a40b88005f5729f6e1710bdf4decb062910eeb4a6a18005bf750dbf904f1d67983cc26ba418869761a0e75f102e689fe0acec1cceebda0e83945175c173245d4159053d7954dd0516f118ae52f9185e7302f4a24e1f8516f110fdc2408034d0 0x999fa05f625f60dfe19edee004c78857e7f7d74967d8769940091cd102e635516a1ffef5cc14383)
(.cut 0xfe0bf83060bf82fe0bf
(.cut 0xfe0bf7f060bf82fe0bf
(.win [222554032035,222495049642,300875798852,64239007766,97007005974,139605405718] 0x5b13eb098c8358a69dcf7c0c6c242ac73cddfcd0c21d96a50dca947525c2b475c36bcd9a32961239bd9d2d4f0eba756b4816d31aebea19e94bf57643bd548ddcb3c9129ca3174ab229223fc83cc9dd0b563876867c623b8738927d005080347c 0x1cb62aa4925941c101)
(.win [222554032035,0x50f4e294cd7f07aa,300876060996,64239007766,97007005974,139605405718] 0x5b13eb098c8358a69dcf7c0c6c242ac73cddfcd0c21d96a50dca947525c2b475c36bcd9a32961239bd9d2d4f0eba756b4816d31aebea19e94bf57643bd548ddcb3c9129ca3174ab229223fc83cc9dd0b563876867c623b8738927d005080347c 0x1cb62aa4925941c101))
(.win [0x1f9539232bc07a3,0x54877d11b4376ed3907aa,0x3b48c51496f5944,76740205922777110,79557266039836105,0x446fc295e1a51dcc,0x1a91ed1f2a732731c,83269536465842454,0x9059a9c9a735705c] 0x44dafb1a97b4a1fc26472c310fc64bb20da1e955494743667b32b034c74eb617180fe8269e242dc06598f8de347a74da3f9c47a04e30eca673309545f7cd9b2fda054772ad5ff67674e4751c3708b01ae2875df98d9d3a3ba295a6cf6cdd48f41eec702504173fb3584174761d0e9ad6081565ce957d3a6a30bd7e0b9479271675de0cae1d24f81efc1223f44beca576a240e9153107d3ea62d4644f54859e9012d7ede5f15d9021892475e58f7160b74ada9037b03fb7f1377a37adaea1fefc33e84074e1b31466395b6615fbf41ac5ba7ebcaa7d7ecf713da4700de54fd0ee1a4bb147ec3037e2f14ca74c281496062c2ebfa4493f358f6c0412888b9 0))) (by decide +kernel)
def s22 := rsplit s14 0xfe0c17efe0bf7efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c22 : Covers upper s22 := Rapid.close upper s22 (.win [0x4993cb02185c6,800464536303670,0x13ba831484231fb31b60783789c9,10460467107] 0x4e127407c4f4b823a3c2d8c9690d6c5f7f65199048d645f8e111d9811ba6e253952770f3d1a13f8b8545441d3056828ec7eff3255158aeeafa4a15f2c2a500f153ea7bd3be0a27f1084a58c091a9bbc0a93693c7d28cf6ff4df61e730ce28c0051c00f47ad7e239fcec9772812c58eabb1862a188f251e8588864a06cb39076311a87cfc6d240d2e0406828f0 0x290e9ee3ace558e18404281) (by decide +kernel)
theorem c14 : Covers upper s14 := join upper s14 0xfe0c17efe0bf7efe0c1 (by decide +kernel) c15 c22
def s23 := rsplit s13 0xfe0bf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c23 : Covers upper s23 := Rapid.close upper s23 (.win [0x3a104702185c6,3784991573948,0x5018ed5ed6b5fbbe32cd91b50f837d94a,838433043] 0x23993219bd8f986d3243cbd780dac27200c15b22db9b3825c5f408fdae2caa6308079dc8e7d522c217115c20e400ae549eeb292259bd8f0816708be44294a71fe13e5d53cd6f5366c06c7fa5dd97f2487c62343addf49b1156425f078b361455295bb75b94dd34b5e62d69f20b7848cc624a15f510a8a1e2f9a178b49879472ca40581ce8 0) (by decide +kernel)
theorem c13 : Covers upper s13 := join upper s13 0xfe0bf7efe0bf82fe0c1 (by decide +kernel) c14 c23
theorem c11 : Covers upper s11 := join upper s11 0xfdfbf83060c182fe0bf (by decide +kernel) c12 c13
theorem c9 : Covers upper s9 := join upper s9 0xfdfbf8305fbf83060bf (by decide +kernel) c10 c11
def s24 := rsplit s8 0xfe0c18305fc182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c24 : Covers upper s24 := Rapid.close upper s24 (.win [0x28830e59be8fd650bd82c9a615744687a3,0x5fbb61db830007bc,0x1d5751a64cc88ccdae36939821a5883f2f63b2cd4a0bd13ea2631b5ef1d04b57770be562c2580abfd26d46639,0x3cfaf4107ff76fba0d6de625a2c9a615744687aa,0xa83f9f5c36319d0e5dd920200f7837d944,0xcf467d75c3ee78c52eed339e00fb17816,0x2f82e22a1addd2eaf8ae6cced0f4eddf066b339fbb28a57cecc40e0308888dbaa512b9325398dc9,0x120dda2a974feb437913,0x9190526c564d2260976d61ef32a700224a6fcfe3737916] 0x2e3d16de05badbb229eb62f0422e6ee91809b73dab69a1384a540fb9563ff3663fa3c661d2d4e415d87f82104f009b6f0f69cc6d98bca7cf015e8059d3186b970f61f01baa717d1f6b535d0468cc80944689dd5ffd9b37cfdc0fd713f636dbee10a38ba28f144c1613ca77122e02873774eebe8a27175202a5dd2398841b94d8cdd04f5965ce52d36ac48d019651b2e4934d533adadf1b42766f436eb8d43ce00be9e3f4b9deebd4e2fdaceb614d5ccbe280d583160d2804803dd62ee280f55a6c71c748e992da74908d9a16d9660be8fa9c0c0af7f8174f314ecde89f638053692829a66302e9c1e6a214ccbcff4ebc7a6957170dea1e967c01ad5ac79798768e2d81fc4a54ed229fe819aebaf4fd47fe29f66fa0514094c1 0) (by decide +kernel)
theorem c8 : Covers upper s8 := join upper s8 0xfe0c18305fc182fe0bf (by decide +kernel) c9 c24
theorem c6 : Covers upper s6 := join upper s6 0xfe0bf7efe0c17f05fbf (by decide +kernel) c7 c8
def s25 := rsplit s5 0xfdfbf7f060bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c25 : Covers upper s25 := Rapid.close upper s25 (.win [0x11259a4bc2f39d8be643687a3,405750662923718,0x12c73d539f3076cfc19787841,0x186384ad9efeba05cc4589c9,0x13f70152db41403e4c459944,2493559437596,2497984887068] 0x22868d505d633c0cbdc711af320d7c4f04f50b81d0061d8fc793117622258027a643f9f490ea2f2e62478696dcfee630a47c26dbcf155777a5866a6a02d237d0024ade5ec0cfa2c9ce61e08b0da0b08cce24616288a645b90e752e1a11714be6950cf662a31f768e18c59c6a500c0d5a8d6405820d8 0) (by decide +kernel)
theorem c5 : Covers upper s5 := join upper s5 0xfdfbf7f060bf83060bf (by decide +kernel) c6 c25
def s26 := rsplit s4 0xfdfc17efdfbf8305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c26 : Covers upper s26 := Rapid.close upper s26 (.win [0x27a0e92576f86d160608e615dcc,0x8f3e3a0d1e860655d95ca15dcc,0x93e0ad646cf9e443020b1cf502287a3,0x96cf052ff853619734c2b0a7b7836,0x22153ec557ab43252488d2c207bc,0x1ed33389bee74468dd492c207bc,0xab962421ec46a1b3c3d0c90aca7841,0x60d58af2dad965b638c46119cc,0x6490bc77ff2e6386a8fca119cc,0x18f3bf637e393e8ad15ba7c2a1c569143cc4589c9,0x14b6f3a6eb2d0f51cd104c2a1c95e31d4c459944,0x7e36f9895094197d20f4d28eed6f927d5b96634,0x1bc80a17311fbf3b3c681d28db0d652fd5b96639,0x8088d8b6be9dd19c1ef50c90acb7813] 0x3ada31e9f6708b1c73d172957a5f5e3762d386176835b9b0cf901770be38c2bb9ba5586091759b6e60ef75b3b83d30db65496384fc78915f331039288d30010030c882fec0b7455c73c49c11ed57278dd2f0496ea4e9a07ddbbbeae0892e45c48ddb48ae9880cedecb56b7a95bab1eff845af6049ad8678b5694490e70b0db969fd397435c43bfcbac1c250ae4107a0cfaf6013cfc265d0cb06fd903066ed8cd53889cd5cd31c6494b62a18da628512049198c2d2ed0b47088c0729a40a3b66caf63c219bc5f1e0c4a1ac51e9cf63f2ac63bf5e40795bc5aaabe56a13a97dead003a68cc37740ebb5963664568ec9fc437b5b3a2fa348bb3e9c1921a0a10ba1ca5b094295abbcb33fab54c43d0244cfca8b9287c7549c85151d35222e3ba14a2d1b7b8f1d9b025c14c7bb4d989b271d97370e4b1bcc6efe6316378a53dc3dcd592d068f19843bae4ae59632e44681fbce0f89178be0597c427cfea7df24c54ef126391198ee6ee141bd1bd95715b03230e5423b072406ad7a1850ca37d5c5dde2c855d7a3844720a1119d56eb98d8ebfdd0d8a50e24db8ff55c9d7a28444b2fd51cb1bfc819938c1baf7e95efae63ba46fdb45960b24f2eef0b918e58873ddd519882f18e854d2f9cef408fc57b5583999bd8472031b1ff293361a3b3bbcc08194e072ac4a9eff0f20409b2419b6f2353cbbfc428130be 0x124ffc8beacdf3afc80572c73392e4e1d74553ad93a24c396499d32a62e819a38151eb654395c95d7096103) (by decide +kernel)
theorem c4 : Covers upper s4 := join upper s4 0xfdfc17efdfbf8305fbf (by decide +kernel) c5 c26
def s27 := rsplit s3 0xfdfc182fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c27 : Covers upper s27 := Rapid.close upper s27 (.win [0x18e25b0cc040039a63b022ddcc,0xd7130861545664403102287a3,0x56d6475e1f3cfceb02185c6,0x3ed79ce3423afc6ea377833,0x20ebdf08107606edaa377836,0x1c3f991334026993807bc,0x6ce8cf5677711c9a4907bc,0xa8b9937e3eca5fb576a847845,0x146af55fcbb18307663c] 0x42213015cf380e69a6a1424ca70df2fe194a4a60a0433a9f56f9fce70ed3c642fc022fc321ff3c1ce064c858e2bd1a829e29d8b6876df4111a5a6d06f8fb2720989f69552e42f422fd78dac15ae103705cec6420b18555f5c70887c2cfa3fd49b612aed89b543112f1b06a9f6e359010ef483b751c40c8027e2cec172e9d5e6db34267743a5b7549a8f8c06303622f6e242f223ea341188835e8624e26ce3db5eb182b95caa17b19a49b8479dd605af1d20fa35bded83b7fde0b2081ee9b4853165d3917385e6955bcbaf32d69f343696398243b0a70e84adff191e3b7c6fc9f1fade215cc7790c6f6d44e4888b18270d90d62b5e75d6eee87437b45daad301fb20d57670402feedcc9509c30717224488c3b5920fd42a9d865b8f9c240b5245192f8a385706ce4210be8cb14e71569f00c3c8e06dc28aa5ac46b75166710fd6d5fae6b73520eb6fd4ee013a405c0ffc61e536053c3eea9d3dcc033139186c5de103a404891b3f5bd97607c3faa025079251c0c8c1 0) (by decide +kernel)
theorem c3 : Covers upper s3 := join upper s3 0xfdfc182fdfc18305fbf (by decide +kernel) c4 c27
def s28 := rsplit s2 0xfdfbf7f060c182fe0c1
def s29 := lsplit s28 0xfdfc182fdfc18305fbf
def s30 := lsplit s29 0xfe0c17efe0bf7efdfc1
def s31 := lsplit s30 0xfe0bf83060c17efe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c31 : Covers upper s31 := Rapid.close upper s31 (.win [0xd58b2265dcc,27783530403,102900725814,583557711820,15004272563,9879712914343866,76251297811,4089416391116,2504874400204,0x190a502f13ce693f46e456634,20276078137,6851874278,105549860297] 0x4f0f2e09f5b5c8fcbd571499de621a691c9ef950af2a289e3cf55cbb93b7e9f9d7b3ab482d6907539f514763ea455b286c4cf6ea2b0d5842f1eb1fc93f28bfe8796af3f74c312ff565dbd4a748b2a061ad33067c9ec7f0cbc4117d841fe94611479e7d42471b9115f6e2fd70776891711a6b1a1df570fb123fef2fe958334d23ce3dff4ed4330802cc8 0x3fb5aeb8f38c16101) (by decide +kernel)
def s32 := rsplit s30 0xfe0bf83060c17efe0c1
def s33 := lsplit s32 0xfdfc182fdfc17f05fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c33 : Covers upper s33 := Rapid.close upper s33 (.win [0xe7945167f569e3c51c403659adc7d5e010988000] 0 0) (by decide +kernel)
def s34 := rsplit s32 0xfdfc182fdfc17f05fbf
def s35 := lsplit s34 0xfe0bf82fe0bf82fe0c1
def s36 := lsplit s35 0xfdfc17f05fc18305fbf
def s37 := lsplit s36 0xfdfbf7f060bf83060bf
def s38 := lsplit s37 0xfe0c17efdfbf82fdfbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c38 : Covers upper s38 := Rapid.close upper s38 (.win [19324945980876,129528235939,9055363954764,295689615382,91561226262,259610512841,0x7b9df167660861a5034207aa,0x18b7ec37ca74b74de4ba5634c47d944,18045878956572,194746874131] 0x28b90f06233932e400cf90a21d4ab40dce92b7c073c85be7d76fb963a4a5b66a52212e117037fcd192421281e1551776e2314a9a8bd04f009acf4129ffcff5edab4670ba7e7d79f317db3dd83e2393d6ba44d6b15947f57fa40983874 0) (by decide +kernel)
def s39 := rsplit s37 0xfe0c17efdfbf82fdfbf
def s40 := lsplit s39 0xfdfbf83060bf8305fbf
def s41 := lsplit s40 0xfdfbf83060c182fe0bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c41 : Covers upper s41 := Rapid.close upper s41 (.win [43783108036538,0x5fdca3021d84a,5800949763,1900964026828,4586998217,5461511625,0xba796800fac] 0x659e1b219870991bc38328ec318f1ddbb8b42b983e9b9250367ba7d4f7c5075d80bd24b3c7465fd004f3fd928a233e17de70f5e0e147dfe0e1e6e0a12ebf8e57f8740dd0e5783c82b686d408f99c2b297f11d2cec4781df91a041ef3097d9575ff93ee092f315612052fb663ba89e2e3a59882aa3f6dba9a2546411a11e66306828d8 0x4c93471c8de399d6ebb63bf6475cb5c9014103) (by decide +kernel)
def s42 := rsplit s40 0xfdfbf83060c182fe0bf
def s43 := lsplit s42 0xfdfbf83060bf82fe0c1
def s44 := lsplit s43 0xfdfbf82fe0c18305fbf
def s45 := lsplit s44 0xfe0bf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c45 : Covers upper s45 := Rapid.close upper s45 (.cut 0xfdfc17f05fbf8305fbf
(.cut 0xfe0bf7f060bf82fe0bf
(.cut 0xfe0bf7efe0bf82fe0bf
(.win [0x6eb7f5feef2a05c6,0x426b422860b497813,0x1a6c7061766a209c9,0x45bea41c3bf047016,0x543ffd0c43c660dc9,0x50195be95c08e07aa,0x23df9e01f4e29550cc,0xe919f648627c5944,0x30553c25358697916,0x16e101f11d08e0fa3,0x1975b2b10adf65c26ac,0x2c7b1815dfa2606aa,0x6ab431f08fe8dc22ac] 0x1d95b0d58a9ff02601c1757bd1b2a6123c48b9d27836b284b6ec32266e0dd71767b3c95a4ab83b6ea4e0f120bcabbf3240d932bbf047466b51575d2d6d5e4176865b3fbef6a924ab0989e970eb063ca254e9806255f472031970d98737ec37c7d0b660223b8e2e723f52f732b684bbae6659d86abc0e1dfc8bad55e64be9868196ed866b1ec614fd99d6d6be5509901063a0064b0c8a80ac2b209933e78a9971e63ed51877d6ac79e7759443376570765e7373ad973d0ec631f7481da174c4421d6ad51ddc85924283d9c67ed75e457f768b0bf122953d958fc30250274ac826312108083eb76116108083eb7610a6156c1edd2b0216cabb4ad97126160a09d 0x401790be40ef59dbdbaad86c686675fbe2ac397258ef65aa05885e48b056efe454084)
(.win [5797185443,5068058646,5740562346,9647249732,4686049558] 0x1de1b9eba310a6a5e4681d1cb250a553923cb922cf2558b081dd10671699faebc320f9ac464a4a998b30602044 0x3e8ef59dbe876a6ac14082))
(.win [0x1a129f56edeb3a30d5dcc,0x5061ad2a1b3428b07a3,0x1ed5229f9ee2ebd05c6,0x27251d0508e39b7840,0xe1c604be659dd9e7813,0x1c99b91d8c57a727816,0x1488e6664fd5eb657016,0x1bcca18590f14d7a8c6e4e07aa,0x23d7157e819b04345944,0x22457551aab40b46059cc,0x199ff10d07b469fbd14cc,0x23c82e87cdb414626a1,0xe30c293d0ae1785d41] 0x10f329d15d5f94161bba5a59b4fe77ff2e1eefc9a9b7787b7a18327ad6fc34935a2f92115707299cf5aff56ca2cd0967862c70e05438efed22082a7f1bb3b0142b7ce28066170f82fc2a8938516563c75f9b376e697409d0231b248f6293590d0f9b88d8b526c7ab3eeb5da7d40ade0b05d826dd8d7d8b4c9aab1b36967a81481b6151aca4861c239f46d43e14ee15a0947b64f480d83e7fe3cc76a6662a415209916026ca50a9eb132f254cc1343f9372d2b4f3f573ed88b01b893baed8deef7916654c7c6e30c4cd0df62e5803be259b307967f59ad08e2522a6e6fd849fe38aa4dd1161c1874026adcc744595f180911c332e7e3dd1e8e64bb2268ed833aaaac377d63c31685485506ea31e284e43a7d8edc2c43c5bf847354a78415f038d1aea1851661b8cc99 0x5cf4e749a7099eed17d100afac813dd371c71d6ed91d2d15922eaac3ae48e4946c103))
(.win [0x842d7cb4d89c50863f8bc07a3,0x784320a6c22ea1dc81a77813,0x4668de29533fbc184ed6639,0x30db309ed4ae7d7031be27016,0xb0c9b5cdd056d5b5434c0dc9,0xe0135426bfb1cdc4a2b716b8e0807aa,0xd9eac0feb894d3d95c3995944,0xf999962999538ff604e77916,0xa099fec7688c5036aad057116,0x13ed1c16fa4d414115edb59cc,0xa06e49f398e3ed551a8b06973022a7ac] 0x3823f2d076a61a32cbd2474c88c52a2001a392164b08791a7914e994917a85afc1442c7759b08a98794df29904ed70cf75e430058614af1c1cba8f2642bc5ba0d8942e26f4d23331fa6448753cb4434de26cfede5319316d66464e1ac729e8b97e65ac607c90d34a4dae92d53d1644bea4432fd47d5ef8be9750c8b47e7ca28a45f7dddd00ffaabd3f724bf7bb64d9fbf67ffb65fb10cf706adcba9aa4e1aec7dbe0c882dfa573d452115effd1efafb37d8b20aedeb6b23a125beee46aaa51a9f9a07c285d9f4474bddeef0f4a672cc3a8d1c0272f7bc49933d9416f282c3ca71a4eb90c8faf7c50eb5166737628631009a70a8941341fa3e17502b39e694a3bcf4959b8316f05d8fdb1a0100a9d56381785b80049b9c5fda73f5d2c6344d6f6ee78da45de145d23b28cae4b21558d771c27153bf24e5e569962d90ffb3f581bfc919f10943e027076463864030cd93b8f5e053f5a24cf5f3e731df44fd80100a23bb9d13596777ffca8073621b3a17b3810fff220beca37123a03581e50c08048d45b4463236db7ff1a5f67dc064a10457d885c680bc64b9ea8043228fffaa0fda994cf101ffffc700b2148222e91eb35fff2a03198967da3179369ffff83f6a6533c407ffffac627108b2 0x33f72f5fc0a30000c7390e9c157740005f894d6fd7f703001a669b18d2048d80459ea59e59735c900108c2308422f83f2f6eb8e8739c9800b5118462f7c1f17c005b979a8f11ddaa580127ca6e7bdd17c401047f75932a8c7f000e839b4a268ea200571a2440627955f80127ca6f735f373418df54bcff532dfd000f83e0f8bdf18c3088a269d4ee355b02d0f8be1083e108446346e749da863561000f7be118463183c0016ae0d152e1bc0000f8c29183e6d7409a20b)) (by decide +kernel)
def s52 := rsplit s44 0xfe0bf7efe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c52 : Covers upper s52 := Rapid.close upper s52 (.win [39640827334,9980413827,6238326942468026,9255503932807242] 0x139f1bb1c41f5525eb8fcb7be7b3c0a5fd8cae3118a3851cb072f64fa30672945f8df944d5122a92e48d4cf7595e8f00edf166997bf791d06fd7e6f1a3dbee67f588e3a5387ca61b506d989c2a3b8e366c1c68bde3b5d14a835c9f8776d95d59c8904cd70c3dd24197f0e1ea972439043732c17390626c1022f124307186c3142d708e19040693cb632418190a9c3f0a6b72495b08608030d8 0x20f676a6ac1c081) (by decide +kernel)
theorem c44 : Covers upper s44 := join upper s44 0xfe0bf7efe0bf82fe0c1 (by decide +kernel) c45 c52
def s53 := rsplit s43 0xfdfbf82fe0c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c53 : Covers upper s53 := Rapid.close upper s53 (.win [40043378742,5180026058311610,60641136102,0x2c168e764342b6be54acb55718da3d42ff2634,61289625875] 0x3f90f35400ce2cb616abf98a3c3291defa938bd05249d6cfc28c9fc4051b9104b75196859b1803887a0442a05e590d988123655e66e8385929158fd31e5cc7006f447759d70e383eb1370bd452789fa9a82ea52ff251e2fb8225e02e1cc1b67b9c710f82ca72f73447d8061105f441b11109e0cd1407bc4a299818a5c76780ab8529ff00f1dc2d900f1f4f8763e1c010b1119c4408030dc 0x21b869ae9c1c081) (by decide +kernel)
theorem c43 : Covers upper s43 := join upper s43 0xfdfbf82fe0c18305fbf (by decide +kernel) c44 c53
def s54 := rsplit s42 0xfdfbf83060bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c54 : Covers upper s54 := Rapid.close upper s54 (.cut 0xfdfc18305fbf8305fbf
(.win [2959966341027,2800091361302,0x4035bf014cd7c07aa,0x3dadcada1eb4814df9fa9c05b28857d944,653787494678,1206583521558,0x3f6b7a6214b022a7ac] 0xbf88e478779a15983c5114180fdb62abc5f143feb1eaf2294abea08948a1dfff3f724666b3b24d3ba6b8a8db2264b1834e7c9820e0f6498b7832ee1e5c0d75c70a83848 0x30a22a95babb544ce59649639215ca596b71d72a26a3ae48e49426104)
(.win [0x1e119cbd80da35ce07a3,0x19fed86fcc0ee757813,0x1fa0788742f7206b7016,0x34c889f045190ca0dc9,0x5933c4f58df4466239,0x31f409ff1efc714994cd7c07aa,0x2d361d8904e5cdd68d52e4715710368674c47d944,0x11c08a12808fafe3c721c,0xf3e4effeb68d4bb0fde6c602554c859cbf72634,0x5f02714515c9fbd7916,0xb4c4e6d4e4b23337116] 0x6df3aaa6a47bc8a0b67936a569f19390e73879973dfcb115d636f8880440d2e2ee3f8af5b755088eed8e3f12394de21bd4eeda21c984ad7389523af34eb982f883be4e9f070f2d60342643629dc38e6a735f2678c5177ad0c380e39fc108426c9fc444d42f3833491c5843656ffb81a8c55959b91e9501779ae3e748345b7deb73047638e7892675cc7af639118ecf3c2879df4dee9090c6480c134a459a9d3c3d3ac39721edffb3d485eba4ec4f91bbc6b55aa0137c1f1b49e2547dfb14601ced01da84df1ae147fc03f0b12982c8c0c6f87b1688f8eae5537af686fad145e870197bf204e4db08b67fc00cf1bdf573f5fbbc531e5887d6fa35a0f21ecb56976891626455025d403d8d5c83275e6ab69067ebd41d5ac3a378aef47f5bcb876ebda0953713e86ea5128207bbafe260c477951d85b09db6e65f4006a6cb835c5bb061c0c4a9 0xc7291c9bdf9ff13132ef0f2f191cc811ea0d621e5e221e222430bb9d011fac44444cc3cbc4000b3a63ae3d20d4f8c7cc344280c1a742e88e0eef1313330e02c93f89b403e25e6662699dc6e186)) (by decide +kernel)
theorem c42 : Covers upper s42 := join upper s42 0xfdfbf83060bf82fe0c1 (by decide +kernel) c43 c54
theorem c40 : Covers upper s40 := join upper s40 0xfdfbf83060c182fe0bf (by decide +kernel) c41 c42
def s57 := rsplit s39 0xfdfbf83060bf8305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c57 : Covers upper s57 := Rapid.close upper s57 (.win [44312233891,40000059446,4861654614804410,20317407689,3228591673,28128535097,0x773255a86f18d7270bf5644c47d944,40301394195,16546953494] 0xb80af27d5e3b03bad4c89b50f6e788378590069fa63d6e026b9dda503bba80e94ff5bb3ea473153d0c0275544d6482a1e2c92cd03d5039aa294a13981c457f4915e376251d531343ce34f692de107c5fa51ff2231279398753da3948399bf61fc4412e01f6173a15e64188508b4f8415e108140215c288e06cb71252ce1f65989974211e40aa184494840802cd0 0x793aa3addb6350391c964741e102) (by decide +kernel)
theorem c39 : Covers upper s39 := join upper s39 0xfdfbf83060bf8305fbf (by decide +kernel) c40 c57
theorem c37 : Covers upper s37 := join upper s37 0xfe0c17efdfbf82fdfbf (by decide +kernel) c38 c39
def s58 := rsplit s36 0xfdfbf7f060bf83060bf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c58 : Covers upper s58 := Rapid.close upper s58 (.win [69322475395,40120383539,78329182262,6370078258759610,145227020307,128233966025,38521608516,0x2bdb35ab319f7b81f12436d944] 0x5032046191dd35f40eeafe157b9c7da06c4f70bf651b53c536bd731f5b8794af418c2ad7975508655634d5d3791bc44fcb17bc932902742217ee8eefd59dceb90bf2d214cb2375ad0687b8a4686e9296b88844375d748f228ec31f955f640aadf34ea0a35620160c658320c97203edd8e2d61756123b734e4024752acd07790086445ccd0a70fce261b787b556408030d4 0x61ce8c67083e4d7bc125dde6a1794aa753eb507c5f08c5f084080907c5d18c1d17c41a204) (by decide +kernel)
theorem c36 : Covers upper s36 := join upper s36 0xfdfbf7f060bf83060bf (by decide +kernel) c37 c58
def s59 := rsplit s35 0xfdfc17f05fc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c59 : Covers upper s59 := Rapid.close upper s59 (.win [0x60954454964e07a3,0x7ba417d0777833,0x20159f18a4a88b8a07ba,0x3826ff2d4b2b6784c,0x2f44591717177813,0xc8ccf5d2af81519cc,0x33561ec87d81519cc,0xa0595aef2756634,0x48fdd0fea7a77816,0x1b1bf64f0c56639,0x37efc0cf3ea77016,0x3269f25c375c0dc9,0x110ddbad7c456239,0x96b4bc8274d5088be207aa,0x339f458f795a5c11887302a7740b837d944,0x4d65f0778f430721c] 0x24c152c930c61c87a76603f3aae447c2c95dbf2bdfaded9097228f61603954de4255a6a6860267e1ff9c9ec08406cdcd155ae0e678dbed291a3da267fe40bbc0d6f740f557824ea1c097313d970aa4fa7ac0dfe277e66717a64fd6e84df03e3c525710f11a58578490a6d673373375625e523c0cbd947efd9bb60e6a167b476606069a17b29feef6784796c8b7e25a1b85dabd9ed14e9194dd52c99abf07df2296448d4871a875b98d1cfb2d60fbde45f35c876eee555861b30d7c340951ec55166177cc334ead6317283b7d58c40695d45443ed270ea562fc097818785c7a576f644869396e7a4916801b848c97f680a41d39cfc04937aa4a5fad8c2b2b3fc5d80ac76275fac3212145909b08615098b5 0x83f6c51fa576d9726c4a101) (by decide +kernel)
theorem c35 : Covers upper s35 := join upper s35 0xfdfc17f05fc18305fbf (by decide +kernel) c36 c59
def s60 := rsplit s34 0xfe0bf82fe0bf82fe0c1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c60 : Covers upper s60 := Rapid.close upper s60 (.win [0xeaec8ab4607ba,0xc1a2c4f4830317002436d94a,1694627550540] 0x8aa966dde1c9c7c992d50d7df008c4fe76c4b6d0a37d015d5fb015a89ab63760dfde48b8f793c080cc565f2c6444262fc0b92bac55f1e0b87a239bb0a8ccff0e2006631e5e5f35148028b13e7afa1d9cf2f7675ae1e8b95cd422f6397edb1b03c71c2386a1484ab0c1090b65acced3a1066c465ac4b274c2be97511e17e92a827baa4567ba541cec13333c053127021fa622810626c7a14092307828f0 0x5b7669f80e081) (by decide +kernel)
theorem c34 : Covers upper s34 := join upper s34 0xfe0bf82fe0bf82fe0c1 (by decide +kernel) c35 c60
theorem c32 : Covers upper s32 := join upper s32 0xfdfc182fdfc17f05fbf (by decide +kernel) c33 c34
theorem c30 : Covers upper s30 := join upper s30 0xfe0bf83060c17efe0c1 (by decide +kernel) c31 c32
def s61 := rsplit s29 0xfe0c17efe0bf7efdfc1
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c61 : Covers upper s61 := Rapid.close upper s61 (.cut 0xfe0bf83060c17efe0bf
(.win [231370284492,579026823513542,462358403,13897332787,0x6375f6abf7836,17427924915,0x572c7eabe07ba,304326083991626,0xa6f6c7e19cc,1436640221644,1965587569100,567048752620,3404602956236] 0x458003ebbc1aa3932f089cd25c9433115c5a67c8b78dcfadcfa797584884f2fa24a49876c09b628289552419cf86e49f014d39501e0a740673f8e8344086d688aaf80f7641b4d42274271fd27a7e9211304753a2424e0845ef2968312974a5be494fc51402b48c6abd84113610086376bb02c1c690c0406828c8 0x8cad75c79c6fc395c95d7014102)
(.win [0x3040a39dae6deef30d021f73c,0x16ac0be4deb012debe5dcc,0x18b6274063f7459107a3,0x6651f3193388fb156abf7836,0x83fd3e3782b2c049eabe07ba,0x1bcf7099400d063227784c,0x34658a098ef4a58a7813,0xa9688f20340c801272fec2bbd45cc4589c9,0x2f62fb352e854164b826e02a05b6e456639,0x95d6665493dcb5ebd4dec,0x205930dbf4449eb22659cc] 0x7564c7fe88339223cc1db27922fc71d9cd94add0ccaaaa4b9c6ad4dea3501ba60b05e7c5c24acc080e74e52cb83187f05f83f3b93fd2eb2e4ce031acf7deadca906c2027e77fe4deb9dcf92eb8c3b95fdfb15a48b5dc7fb52f45af928cd4e3cee2ee9b3387b304277f75cfe5128311f55734f69d08675859d77faca665f2010a876e2e9db492ddb28a855cbf5ab8c8d891804a0cca3aeedffcbb1a01ca02fb214d1615efca40ab25e7a7fea77395fe61c93958a1b330a154f0bb7c06465c1b2ae2a6523d5c6affb89e5d5978037e238045acc458a462852b3c78c395a074439e90affab91b9717171650f498c6bf4a468d23f095f1e62728db9de8a1c14b279523c6d3d6bdccc1436fa4b63995fbf49e757e0e73051d1590ece2344e6677b8b2efbbe28b0942d9a7bcd90f6ed29334635b6681e292ad22dc44720a7d2bdb23b2e69f9a5e5e783a9c50fc0cb3de0d7a00f1e847e2a18e3d566b4d0cc1c0b446ad07a6a0b3b1c33d04046b23f111c9441f86b4f190a370fbd3be3303edd1c0ca2935831c8220480b20331c8d8c9 0)) (by decide +kernel)
theorem c29 : Covers upper s29 := join upper s29 0xfe0c17efe0bf7efdfc1 (by decide +kernel) c30 c61
def s64 := rsplit s28 0xfdfc182fdfc18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c64 : Covers upper s64 := Rapid.close upper s64 (.win [0x297040a15c3a198ec5ebde8c3ec55ddcc,9786993102583859,0xb54927ec7faa377836,0x777d123be0607cc,0xe9a0a8f57d2a3607ba,4945917403756563] 0x27df8fc85537fe46b4484167be6271352eae243ce1f02a9f72cec410a2eddd8d711d31b1b0a604cda2dec1c11c8ba1628d944e10777b99a13fe5119cc9ea18249fa2473b7228298cd2bd0fe4c26c2da817971cd9e872afd164eab4ed9dfedc8f793b749ce856865909574533a5454f74e7ec79766af0f624091fa560a89e402898f17e11bc76bbeb5a05bce7af2dc66572ddb5716c6226b808f91d5202e6ef52db70f3e28c40be33e2934c3c06e405f34b8cdd66c31ef516e59251187895 0) (by decide +kernel)
theorem c28 : Covers upper s28 := join upper s28 0xfdfc182fdfc18305fbf (by decide +kernel) c29 c64
theorem c2 : Covers upper s2 := join upper s2 0xfdfbf7f060c182fe0c1 (by decide +kernel) c3 c28
def s65 := rsplit base 0xfdfbf7f060c18305fbf
set_option maxRecDepth 90000 in
set_option maxHeartbeats 55000000 in
def c65 : Covers upper s65 := Rapid.close upper s65 (.cut 0xfdfc182fdfc18305fbf
(.cut 0xfdfbf82fdfc18305fbf
(.win [287467800463557] 0x8a9e21b3f83e8027a1f671b5e4e0ae2613776fec0b3b0619c3ab8ebc334836785800f520ad920f46ad63727d5c71a93e4e76ad103846509d612b691cc2df31650501c78 0)
(.win [0x3c32851fa1d52b102287a3,0x8364f193ef32b102287a1,0x35c79a8122745a002f845,0x1ddb45026000287bc,0xb8bf3cc6a8507c2,0x9b59bda6aa8507c8,0x1f15196665022f812,31863054604748,32868363213260,0x1c13b173859022eeac,282100238793] 0x21ecbbedcb6c1f866f2b18fa8b13d504206bfd8dc0ae826a085e7b9135384d262cd032cbdd7380400ff9e8d5ff37e591836947674abf6d25d400e6cc4870e1d3ecf05af7e233b4e80d2ca92fae04d599e6dcf2aac722bd8734b6f08404bda361a7f64d3cdf8494b5e8eccbe27fdb50c54a12eb8d56aa66260057a210a7175dadf356ed4c1d891ea5a092915aaa98b1dddc2de09ce55359b40983cc8 0xcba8b9b9a820081))
(.win [519276689468,519592966204,2233601194044,0x80d4bce68cd0228792,0x80d4bce6d8d02287a1,0xd8208a0700287bc] 0x6f7299f183aa51805658160762e85c95087ed5f4b644f58ada4705683c9373c79dd8c1f223e6833ff364650a16ae92df4f1f616325f6f9f0609d0660601868 0)) (by decide +kernel)
theorem verified : Covers upper base := join upper base 0xfdfbf7f060c18305fbf (by decide +kernel) c2 c65
end VPrice.Cert7

/-! Linear consequences of the matching test. -/
namespace VPrice
open SidonPacking QuadraticCertificate Poly

def wide (a x y z u : V) : List L := [
  krow 1-times 10 (site a),
  krow 9-times 50 (site a)-times 9 (site x+site y+site z+site u)]

def short (a x y : V) : List L := [krow 1-times 2 (site a)-times 4 (site x+site y)]

def contact : L := site 8-(site 7+site 9+site 10)

lemma contactSign (w : Load) : Holds w [contact] ∨ Holds w [times (-1) contact] := by
  simp only [holds_cons,holds_nil,and_true,times_ev,Int.cast_neg,Int.cast_one,
    neg_one_mul,neg_nonneg]
  exact le_total _ _

variable {w : Load}

theorem region (a x y z u : V) (hw : Bounds w) (ha : w a ≤ 1/2)
    (none : ∀ i j k l : ℝ, (0 ≤ i ∧ i ≤ w x) → (0 ≤ j ∧ j ≤ w y) →
      (0 ≤ k ∧ k ≤ w z) → (0 ≤ l ∧ l ≤ w u) → w a+i+j+k+l=1/2 → 1/50 < i*j+k*l) :
    Holds w (wide a x y z u) ∨ Holds w (short a x y) ∨ Holds w (short a z u) := by
  by_cases first : 2*(w x+w y) ≤ 1/2-w a
  · right; left
    simp only [short,holds_cons,holds_nil,and_true,less_ev,site_ev,
      krow_ev w hw.mass,plus_ev,times_ev]
    push_cast
    linarith only [first]
  by_cases second : 2*(w z+w u) ≤ 1/2-w a
  · right; right
    simp only [short,holds_cons,holds_nil,and_true,less_ev,site_ev,
      krow_ev w hw.mass,plus_ev,times_ev]
    push_cast
    linarith only [second]
  left
  have r := Block.skew _ _ _ _ _ (hw.nn x) (hw.nn y) (hw.nn z) (hw.nn u) (hw.nn a)
    ha (le_of_not_ge first) (le_of_not_ge second) none
  simp only [wide,holds_cons,holds_nil,and_true,less_ev,site_ev,
    krow_ev w hw.mass,plus_ev,times_ev]
  push_cast
  exact ⟨by linarith only [r (5/2)],by linarith only [r 2]⟩

end VPrice

namespace VPrice

variable {w : Load} {d : Rate}

lemma test0 (hw : Bounds w) (bad : ¬Good d w) :
    Holds w (wide 0 4 9 5 8) ∨ Holds w (short 0 4 9) ∨ Holds w (short 0 5 8) := by
  apply region _ _ _ _ _ hw (by linarith only [hw.core,hw.nn 0,hw.nn 1,hw.nn 2])
  intro i j k l hi hj hk hl total
  let s : Load := ![w 0,0,0,0,i,k,0,0,l,j,0]
  have fit : ∀ r,0 ≤ s r ∧ s r ≤ w r := by
    intro r
    fin_cases r <;> simp [s] <;>
      first | exact hi | exact hj | exact hk | exact hl | exact hw.nn _
  have mass : (∑ r,s r)=1/2 := by
    simp [s,Fin.sum_univ_succ]
    linarith only [total]
  have bound := half bad fit mass
  have price : cost d s=50*(i*j+k*l) := by
    simp [cost,s]
    ring
  rw [price] at bound
  linarith only [bound]

lemma test1 (hw : Bounds w) (bad : ¬Good d w) :
    Holds w (wide 1 5 7 3 9) ∨ Holds w (short 1 5 7) ∨ Holds w (short 1 3 9) := by
  apply region _ _ _ _ _ hw (by linarith only [hw.core,hw.nn 0,hw.nn 1,hw.nn 2])
  intro i j k l hi hj hk hl total
  let s : Load := ![0,w 1,0,k,0,i,0,j,0,l,0]
  have fit : ∀ r,0 ≤ s r ∧ s r ≤ w r := by
    intro r
    fin_cases r <;> simp [s] <;>
      first | exact hi | exact hj | exact hk | exact hl | exact hw.nn _
  have mass : (∑ r,s r)=1/2 := by
    simp [s,Fin.sum_univ_succ]
    linarith only [total]
  have bound := half bad fit mass
  have price : cost d s=50*(i*j+k*l) := by
    simp [cost,s]
    ring
  rw [price] at bound
  linarith only [bound]

lemma test2 (hw : Bounds w) (bad : ¬Good d w) :
    Holds w (wide 2 3 8 4 7) ∨ Holds w (short 2 3 8) ∨ Holds w (short 2 4 7) := by
  apply region _ _ _ _ _ hw (by linarith only [hw.core,hw.nn 0,hw.nn 1,hw.nn 2])
  intro i j k l hi hj hk hl total
  let s : Load := ![0,0,w 2,i,k,0,0,l,j,0,0]
  have fit : ∀ r,0 ≤ s r ∧ s r ≤ w r := by
    intro r
    fin_cases r <;> simp [s] <;>
      first | exact hi | exact hj | exact hk | exact hl | exact hw.nn _
  have mass : (∑ r,s r)=1/2 := by
    simp [s,Fin.sum_univ_succ]
    linarith only [total]
  have bound := half bad fit mass
  have price : cost d s=50*(i*j+k*l) := by
    simp [cost,s]
    ring
  rw [price] at bound
  linarith only [bound]

end VPrice

/-! All eight branch tables have exactly the ordered rows proved below. -/
namespace VPrice
open Poly

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows0 : Matches Cert0.base (common++wide 0 4 9 5 8++wide 1 5 7 3 9++wide 2 3 8 4 7) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows1 : Matches Cert1.base (common++short 0 4 9++[contact]) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows2 : Matches Cert2.base (common++short 0 4 9++[times (-1) contact]) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows3 : Matches Cert3.base (common++short 0 5 8) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows4 : Matches Cert4.base (common++wide 0 4 9 5 8++short 1 5 7) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows5 : Matches Cert5.base (common++wide 0 4 9 5 8++short 1 3 9) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows6 : Matches Cert6.base (common++wide 0 4 9 5 8++wide 1 5 7 3 9++short 2 3 8) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows7 : Matches Cert7.base (common++wide 0 4 9 5 8++wide 1 5 7 3 9++short 2 4 7) := by decide +kernel

theorem ordered {w : Load} (hw : Bounds w) (h : w 1 ≤ w 0) : Good upper w := by
  by_contra bad
  have c := common_ok hw h
  rcases test0 hw bad with a|a|a
  · have f := c.comb a
    rcases test1 hw bad with b|b|b
    · have g := f.comb b
      rcases test2 hw bad with e|e|e
      · exact bad (covered Cert0.verified rows0 hw (g.comb e))
      · exact bad (covered Cert6.verified rows6 hw (g.comb e))
      · exact bad (covered Cert7.verified rows7 hw (g.comb e))
    · exact bad (covered Cert4.verified rows4 hw (f.comb b))
    · exact bad (covered Cert5.verified rows5 hw (f.comb b))
  · rcases contactSign w with b|b
    · exact bad (covered Cert1.verified rows1 hw ((c.comb a).comb b))
    · exact bad (covered Cert2.verified rows2 hw ((c.comb a).comb b))
  · exact bad (covered Cert3.verified rows3 hw (c.comb a))

end VPrice

/-! Simultaneous relabeling of the three core classes and the two shores.
Both generators carry every one of the fourteen strict tests to another test. -/
namespace VPrice
noncomputable section

def Uniform (d : Rate) : Prop := ∀ w : Load, Bounds w → Good d w

def cycleIndex : V → V := ![1,2,0,4,5,3,6,8,9,7,10]
def cycle (w : Load) : Load := fun i => w (cycleIndex i)

lemma cycle_mass (w : Load) : ∑ i,cycle w i=∑ i,w i := by
  simp [cycle,cycleIndex,Fin.sum_univ_succ]
  ring

lemma Bounds.cycle {w : Load} (h : Bounds w) : Bounds (cycle w) := by
  refine ⟨fun _ => h.nn _, (cycle_mass w).trans h.mass,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change w 1+w 2+w 0 ≤ 1/3
    linarith only [h.core]
  · change w 8+w 9+w 7+w 10 ≤ w 4+w 5+w 3+w 6
    linarith only [h.lean]
  · change w 4+w 5+w 3+w 6 < 2/5
    linarith only [h.left]
  · change w 8+w 9+w 7+w 10 < 2/5
    linarith only [h.right]
  · change w 1+w 5+w 3+w 6 < 2/5
    linarith only [h.x1]
  · change w 2+w 4+w 3+w 6 < 2/5
    linarith only [h.x2]
  · change w 0+w 4+w 5+w 6 < 2/5
    linarith only [h.x0]
  · change w 1+w 9+w 7+w 10 < 2/5
    linarith only [h.y1]
  · change w 2+w 8+w 7+w 10 < 2/5
    linarith only [h.y2]
  · change w 0+w 8+w 9+w 10 < 2/5
    linarith only [h.y0]
  · change w 2+w 4+w 8 < 2/5
    linarith only [h.z3]
  · change w 0+w 4+w 8 < 2/5
    linarith only [h.z2]
  · change w 1+w 5+w 9 < 2/5
    linarith only [h.z5]
  · change w 0+w 5+w 9 < 2/5
    linarith only [h.z4]
  · change w 1+w 3+w 7 < 2/5
    linarith only [h.z0]
  · change w 2+w 3+w 7 < 2/5
    linarith only [h.z1]
  · change 1/52 ≤ w 1+w 2
    linarith only [h.q]
  · change 1/52 ≤ w 2+w 0
    linarith only [h.r]
  · change 1/52 ≤ w 0+w 1
    linarith only [h.p]

lemma undo_cycle {d : Rate} {w : Load} (h : Good d (cycle w)) :
    Good ⟨d.c,d.a,d.b⟩ w := by
  obtain ⟨s,fit,m,c⟩ := h
  refine ⟨cycle (cycle (s)),?_,?_,?_⟩
  · intro i
    have e : cycleIndex (cycleIndex (cycleIndex (i)))=i := by fin_cases i <;> rfl
    simpa only [cycle,e] using fit (cycleIndex (cycleIndex (i)))
  · simpa only [cycle_mass] using m
  · have e : cost ⟨d.c,d.a,d.b⟩ (cycle (cycle (s)))=cost d s := by
      simp [cost,cycle,cycleIndex]
      ring
    rw [e]
    exact c

lemma Uniform.cycle {d : Rate} (h : Uniform d) : Uniform ⟨d.c,d.a,d.b⟩ :=
  fun _ hw => undo_cycle (h _ hw.cycle)

def swapSiteIndex : V → V := ![1,0,2,4,3,5,6,8,7,9,10]
def swapSite (w : Load) : Load := fun i => w (swapSiteIndex i)

lemma swapSite_mass (w : Load) : ∑ i,swapSite w i=∑ i,w i := by
  simp [swapSite,swapSiteIndex,Fin.sum_univ_succ]
  ring

lemma Bounds.swapSite {w : Load} (h : Bounds w) : Bounds (swapSite w) := by
  refine ⟨fun _ => h.nn _, (swapSite_mass w).trans h.mass,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change w 1+w 0+w 2 ≤ 1/3
    linarith only [h.core]
  · change w 8+w 7+w 9+w 10 ≤ w 4+w 3+w 5+w 6
    linarith only [h.lean]
  · change w 4+w 3+w 5+w 6 < 2/5
    linarith only [h.left]
  · change w 8+w 7+w 9+w 10 < 2/5
    linarith only [h.right]
  · change w 1+w 3+w 5+w 6 < 2/5
    linarith only [h.x1]
  · change w 0+w 4+w 5+w 6 < 2/5
    linarith only [h.x0]
  · change w 2+w 4+w 3+w 6 < 2/5
    linarith only [h.x2]
  · change w 1+w 7+w 9+w 10 < 2/5
    linarith only [h.y1]
  · change w 0+w 8+w 9+w 10 < 2/5
    linarith only [h.y0]
  · change w 2+w 8+w 7+w 10 < 2/5
    linarith only [h.y2]
  · change w 0+w 4+w 8 < 2/5
    linarith only [h.z2]
  · change w 2+w 4+w 8 < 2/5
    linarith only [h.z3]
  · change w 1+w 3+w 7 < 2/5
    linarith only [h.z0]
  · change w 2+w 3+w 7 < 2/5
    linarith only [h.z1]
  · change w 1+w 5+w 9 < 2/5
    linarith only [h.z5]
  · change w 0+w 5+w 9 < 2/5
    linarith only [h.z4]
  · change 1/52 ≤ w 1+w 0
    linarith only [h.p]
  · change 1/52 ≤ w 0+w 2
    linarith only [h.r]
  · change 1/52 ≤ w 2+w 1
    linarith only [h.q]

lemma undo_swapSite {d : Rate} {w : Load} (h : Good d (swapSite w)) :
    Good ⟨d.a,d.c,d.b⟩ w := by
  obtain ⟨s,fit,m,c⟩ := h
  refine ⟨swapSite (s),?_,?_,?_⟩
  · intro i
    have e : swapSiteIndex (swapSiteIndex (i))=i := by fin_cases i <;> rfl
    simpa only [swapSite,e] using fit (swapSiteIndex (i))
  · simpa only [swapSite_mass] using m
  · have e : cost ⟨d.a,d.c,d.b⟩ (swapSite (s))=cost d s := by
      simp [cost,swapSite,swapSiteIndex]
      ring
    rw [e]
    exact c

lemma Uniform.swapSite {d : Rate} (h : Uniform d) : Uniform ⟨d.a,d.c,d.b⟩ :=
  fun _ hw => undo_swapSite (h _ hw.swapSite)

end
end VPrice

namespace VPrice
noncomputable section

def value (A B C : ℕ) (s : Load) : ℝ :=
  50 * ((A:ℝ)/1000 * s 0 * s 1 + (B:ℝ)/1000 * s 1 * s 2 + (C:ℝ)/1000 * s 2 * s 0 +
    s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
    (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
    (s 3 * s 7 + s 4 * s 8 + s 5 * s 9))

theorem rate_cmp {a b : ℕ} {x y : ℝ} (h : a ≤ 20*b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    50*((a:ℝ)/1000)*x*y ≤ (b:ℝ)*x*y := by
  have e : (a:ℝ) ≤ 20*b := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [e]) hx) hy

theorem value_of {w : Load} {d : Rate} {A B C : ℕ} (h : Good d w)
    (ha : A ≤ 20*d.a) (hb : B ≤ 20*d.b) (hc : C ≤ 20*d.c) :
    ∃ s : Load, (∀ i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i)=1/2 ∧ value A B C s ≤ 1 := by
  obtain ⟨s,f,m,q⟩ := h
  refine ⟨s,f,m,?_⟩
  have x := rate_cmp ha (f 0).1 (f 1).1
  have y := rate_cmp hb (f 1).1 (f 2).1
  have z := rate_cmp hc (f 2).1 (f 0).1
  unfold value
  unfold cost at q
  linarith only [q,x,y,z]

end
end VPrice

namespace VPrice

theorem anyOrder : Uniform upper := by
  intro w hw
  rcases le_total (w 1) (w 0) with h|h
  · exact ordered hw h
  · exact undo_swapSite (ordered hw.swapSite h)

lemma high (w : Load) (hw : Bounds w) (A B C : ℕ)
    (cases : (A,B,C) ∈ ([(235,1000,1000), (1000,235,1000), (1000,1000,235)] : List (ℕ × ℕ × ℕ))) :
    ∃ s : Load, (∀ i,0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i)=1/2 ∧ value A B C s ≤ 1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at cases
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact value_of (anyOrder w hw) (by decide) (by decide) (by decide)
  · exact value_of (anyOrder.cycle w hw) (by decide) (by decide) (by decide)
  · exact value_of (anyOrder.cycle.cycle w hw) (by decide) (by decide) (by decide)

end VPrice

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro w nn mass core lean l r x0 x1 x2 y0 y1 y2 z0 z1 z2 z3 z4 z5 pairs A B C mem
  have hw : VPrice.Bounds w :=
    ⟨nn,mass,core,lean,l,r,x0,x1,x2,y0,y1,y2,z0,z1,z2,z3,z4,z5,pairs.1,pairs.2.1,pairs.2.2⟩
  obtain ⟨s,f,m,b⟩ := VPrice.high w hw A B C mem
  refine ⟨s,f,m,?_⟩
  have n : 0 ≤ min (s 0*s 1) (min (s 1*s 2) (s 2*s 0)) :=
    le_min (mul_nonneg (f 0).1 (f 1).1)
      (le_min (mul_nonneg (f 1).1 (f 2).1) (mul_nonneg (f 2).1 (f 0).1))
  unfold VPrice.value at b
  linarith only [b,n]
