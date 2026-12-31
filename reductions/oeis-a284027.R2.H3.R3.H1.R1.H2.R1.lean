import OMAReductions.R_oeis_a284027_R2_H3_R3_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A284027 (Robert Price, Chai Wah Wu)
-- The extension below uses the 94-site induction and grid calculation
-- from @qtyan0721 in oeis-a284027.R2.H3.R3.H1.R1, including localLinks.
-- The grid and front follow @qu1r0ra and @eskrishnaram-ai. The parity
-- argument is from @thehalvo and the packed test from @dchaplinsky
-- and @drdedge. Formal statement by @clementtrecourt.
-- The separate trace method is adapted by @qtyan0721 from @sturdy4days in oeis-a284027.R2.H3.R3.H2.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2463dc2f02f4d559ec544215d57a6246d7fa82e/reductions/oeis-a284027.R2.H3.R3.lean

namespace OMA.R_oeis_a284027_R2_H3_R3_H1_R1_H2_R1

open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R2 (cell_neg_j inv_base inv_step mid_step mid_base)
open OMA.R_oeis_a284027_R2_H3_R3
  (update_raw paired start step1 step2 step3 step4 step5 step6 step7 step8 step9 step10)
open OMA.R_oeis_a284027_R2_H3_R3_H1_R1 (localLinks exact_dark axisSteps)

/- At odd times the only inputs still needed are two forbidden
patterns. Both tests are equivalent together to keeping the pair
(20,6), (19,7) dark from time 46. They also imply the sibling step,
the three axis statements and hence both conjectures. -/

/-- The two consecutive entries on diagonal 27 cannot both be lit. -/
def H1 : Prop := ∀ t : ℕ, 47 ≤ t → t % 2 = 1 →
    cell 782 t 21 6 = true → cell 782 t 20 7 = false

/-- Three neighbors of (19,7) cannot all have the same value. -/
def H2 : Prop := ∀ t : ℕ, 47 ≤ t → t % 2 = 1 →
    cell 782 t 18 7 = cell 782 t 20 7 → cell 782 t 20 7 ≠ cell 782 t 19 8

lemma conditions (t : ℕ)
    (a : cell 782 t 20 6 = false) (b : cell 782 t 19 7 = false)
    (u : cell 782 t 20 5 = true) (v : cell 782 t 19 6 = true) :
    (cell 782 (t+1) 20 6 = false ∧ cell 782 (t+1) 19 7 = false) ↔
    ((cell 782 t 21 6 = true → cell 782 t 20 7 = false) ∧
    (cell 782 t 18 7 = cell 782 t 20 7 → cell 782 t 20 7 ≠ cell 782 t 19 8)) := by
  rw [update_raw,update_raw t 19 7]
  simp only [Int.reduceAdd,Int.reduceSub,a,b,u,v]
  cases cell 782 t 21 6 <;> cases cell 782 t 20 7 <;>
    cases cell 782 t 18 7 <;> cases cell 782 t 19 8 <;> decide

set_option maxHeartbeats 3200000 in
lemma seed :
    cell 782 45 18 4 = false ∧ cell 782 45 19 4 = false ∧
      cell 782 46 18 4 = false ∧
      cell 782 46 19 4 = false ∧
      cell 782 46 20 6 = false ∧
      cell 782 46 19 7 = false ∧
      cell 782 46 20 5 = true ∧
      cell 782 46 19 6 = true ∧
      cell 782 46 18 1 = true ∧
      cell 782 46 18 2 = false ∧
      cell 782 46 18 3 = true ∧
      cell 782 46 19 1 = false ∧
      cell 782 46 19 2 = false ∧
      cell 782 46 19 3 = false ∧
      cell 782 46 19 5 = false ∧
      cell 782 46 20 1 = true ∧
      cell 782 46 20 2 = false ∧
      cell 782 46 20 3 = true ∧
      cell 782 46 20 4 = false := by
  let gate (x a b c d : ℕ) : ℕ :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : ℕ) :
      (gate x a b c d).testBit k = (782 : ℕ).testBit
        ((x.testBit k).toNat + 2*((a.testBit k).toNat + (b.testBit k).toNat +
         (c.testBit k).toNat + (d.testBit k).toNat)) := by
    simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize x.testBit k = p
    generalize a.testBit k = q
    generalize b.testBit k = r
    generalize c.testBit k = s
    generalize d.testBit k = t
    revert p q r s t
    decide +kernel

  let idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
  let grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
  have gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : ℕ) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl
  have exact_grid (n t : ℕ) (i j : ℤ)
      (hi : - (n : ℤ) + t ≤ i ∧ i + t ≤ n)
      (hj : - (n : ℤ) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n+i).toNat ≤ 2*n := by omega
      constructor
      · intro e
        have eq : (n+j).toNat = (n+(0:ℤ)).toNat := by
          rcases lt_trichotomy (n+j).toNat (n+(0:ℤ)).toNat with l|l|l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
          · exact l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at e
        omega
      · rintro ⟨rfl,rfl⟩
        rfl
    | succ t ih =>
      have v : (n+j).toNat = (n+(j-1)).toNat + 1 := by omega
      have w : (n+(j+1)).toNat = (n+j).toNat + 1 := by omega
      have e : idx n i j = idx n i (j-1) + (2*n+1) := by
        unfold idx
        rw [v, Nat.add_mul, one_mul, add_assoc]
      have f : 2*n+1 + idx n i j = idx n i (j+1) := by
        unfold idx
        rw [w, Nat.add_mul, one_mul]
        omega
      have g : 1 + idx n i j = idx n (i+1) j := by unfold idx; omega
      have h : idx n i j = idx n (i-1) j + 1 := by unfold idx; omega
      rw [gs]
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
        decide_eq_true (show idx n i j ≥ 1 by omega),
        decide_eq_true (show idx n i j ≥ 2*n+1 by omega),
        show idx n i j - 1 = idx n (i-1) j by omega,
        show idx n i j - (2*n+1) = idx n i (j-1) by omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
        ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]
  rw [← exact_grid 68 45 18 4 (by omega) (by omega),
      ← exact_grid 68 45 19 4 (by omega) (by omega),
      ← exact_grid 68 46 18 4 (by omega) (by omega),
      ← exact_grid 68 46 19 4 (by omega) (by omega),
      ← exact_grid 68 46 20 6 (by omega) (by omega),
      ← exact_grid 68 46 19 7 (by omega) (by omega),
      ← exact_grid 68 46 20 5 (by omega) (by omega),
      ← exact_grid 68 46 19 6 (by omega) (by omega),
      ← exact_grid 68 46 18 1 (by omega) (by omega),
      ← exact_grid 68 46 18 2 (by omega) (by omega),
      ← exact_grid 68 46 18 3 (by omega) (by omega),
      ← exact_grid 68 46 19 1 (by omega) (by omega),
      ← exact_grid 68 46 19 2 (by omega) (by omega),
      ← exact_grid 68 46 19 3 (by omega) (by omega),
      ← exact_grid 68 46 19 5 (by omega) (by omega),
      ← exact_grid 68 46 20 1 (by omega) (by omega),
      ← exact_grid 68 46 20 2 (by omega) (by omega),
      ← exact_grid 68 46 20 3 (by omega) (by omega),
      ← exact_grid 68 46 20 4 (by omega) (by omega)]
  decide +kernel

set_option maxHeartbeats 1600000 in
lemma advanceBand (ok : (H1 ∧ H2) ∨ (∀ t : ℕ, 46 ≤ t → cell 782 t 20 6 = false ∧ cell 782 t 19 7 = false))
    (t : ℕ) (ht : 46 ≤ t)
    (w17_1 : cell 782 t 17 1 = false)
    (w17_2 : cell 782 t 17 2 = true)
    (w17_3 : cell 782 t 17 3 = false)
    (w17_4 : cell 782 t 17 4 = true)
    (w18_0 : cell 782 t 18 0 = false)
    (w19_0 : cell 782 t 19 0 = false)
    (w20_0 : cell 782 t 20 0 = false)
    (old : cell 782 t 18 4 = false ∧
      cell 782 t 19 4 = false ∧
      cell 782 t 20 6 = false ∧
      cell 782 t 19 7 = false ∧
      cell 782 t 20 5 = true ∧
      cell 782 t 19 6 = true ∧
      cell 782 t 18 1 = true ∧
      cell 782 t 18 2 = false ∧
      cell 782 t 18 3 = true ∧
      cell 782 t 19 1 = false ∧
      cell 782 t 19 2 = false ∧
      cell 782 t 19 3 = false ∧
      cell 782 t 19 5 = false ∧
      cell 782 t 20 1 = true ∧
      cell 782 t 20 2 = false ∧
      cell 782 t 20 3 = true ∧
      cell 782 t 20 4 = false) :
    cell 782 (t+1) 18 4 = false ∧
      cell 782 (t+1) 19 4 = false ∧
      cell 782 (t+1) 20 6 = false ∧
      cell 782 (t+1) 19 7 = false ∧
      cell 782 (t+1) 20 5 = true ∧
      cell 782 (t+1) 19 6 = true ∧
      cell 782 (t+1) 18 1 = true ∧
      cell 782 (t+1) 18 2 = false ∧
      cell 782 (t+1) 18 3 = true ∧
      cell 782 (t+1) 19 1 = false ∧
      cell 782 (t+1) 19 2 = false ∧
      cell 782 (t+1) 19 3 = false ∧
      cell 782 (t+1) 19 5 = false ∧
      cell 782 (t+1) 20 1 = true ∧
      cell 782 (t+1) 20 2 = false ∧
      cell 782 (t+1) 20 3 = true ∧
      cell 782 (t+1) 20 4 = false := by
  obtain ⟨w18_4,w19_4,w20_6,w19_7,w20_5,w19_6,w18_1,w18_2,w18_3,w19_1,w19_2,w19_3,w19_5,w20_1,w20_2,w20_3,w20_4⟩ := old
  have both : cell 782 (t+1) 20 6 = false ∧ cell 782 (t+1) 19 7 = false := by
    rcases ok with ⟨c,d⟩|dark
    · by_cases odd : t%2 = 1
      · exact (conditions t w20_6 w19_7 w20_5 w19_6).mpr ⟨c t (by omega) odd,d t (by omega) odd⟩
      exact ⟨(paired t 20 6 (by omega)).trans w20_6,(paired t 19 7 (by omega)).trans w19_7⟩
    exact dark (t+1) (by omega)
  refine ⟨?_,?_,both.1,both.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w18_4,w19_4,w17_4,w18_3]
    cases cell 782 t 18 5 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w19_4,w20_4,w18_4,w19_5,w19_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w20_5,w19_5,w20_6,w20_4]
    cases cell 782 t 21 5 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w19_6,w20_6,w19_7,w19_5]
    cases cell 782 t 18 6 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w18_1,w19_1,w17_1,w18_2,w18_0]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w18_2,w19_2,w17_2,w18_3,w18_1]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w18_3,w19_3,w17_3,w18_4,w18_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w19_1,w20_1,w18_1,w19_2,w19_0]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w19_2,w20_2,w18_2,w19_3,w19_1]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w19_3,w20_3,w18_3,w19_4,w19_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w19_5,w20_5,w19_6,w19_4]
    cases cell 782 t 18 5 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w20_1,w19_1,w20_2,w20_0]
    cases cell 782 t 21 1 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w20_2,w19_2,w20_3,w20_1]
    cases cell 782 t 21 2 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w20_3,w19_3,w20_4,w20_2]
    cases cell 782 t 21 3 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd,Int.reduceSub,w20_4,w19_4,w20_5,w20_3]
    cases cell 782 t 21 4 <;> rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2500 in
lemma band (ok : (H1 ∧ H2) ∨ (∀ t : ℕ, 46 ≤ t → cell 782 t 20 6 = false ∧ cell 782 t 19 7 = false)) {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false) :
    ∀ t : ℕ, 44 ≤ t → cell 782 t 19 4 = false ∧
      (46 ≤ t → cell 782 t 20 6 = false ∧ cell 782 t 19 7 = false ∧
        cell 782 t 20 5 = true ∧ cell 782 t 19 6 = true) := by
  let Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
  let Patch (t : ℕ) : Prop :=
     (cell 782 t 2 1 = true ∧
      cell 782 t 3 1 = false ∧
      cell 782 t 2 2 = false ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 5 1 = false ∧
      cell 782 t 4 2 = false ∧
      cell 782 t 3 3 = false ∧
      cell 782 t 6 1 = true) ∧
     (cell 782 t 5 2 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 1 = false ∧
      cell 782 t 6 2 = false ∧
      cell 782 t 5 3 = false ∧
      cell 782 t 8 1 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 9 1 = false) ∧
     (cell 782 t 8 2 = false ∧
      cell 782 t 7 3 = true ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false) ∧
     (cell 782 t 11 1 = true ∧
      cell 782 t 10 2 = false ∧
      cell 782 t 9 3 = true ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 6 6 = true ∧
      cell 782 t 12 1 = false ∧
      cell 782 t 11 2 = false ∧
      cell 782 t 10 3 = false) ∧
     (cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 7 6 = false ∧
      cell 782 t 13 1 = true ∧
      cell 782 t 12 2 = true ∧
      cell 782 t 11 3 = true ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true ∧
      cell 782 t 8 6 = true) ∧
     (cell 782 t 7 7 = false ∧
      cell 782 t 14 1 = true ∧
      cell 782 t 13 2 = false ∧
      cell 782 t 11 4 = false ∧
      cell 782 t 10 5 = false ∧
      cell 782 t 9 6 = false ∧
      cell 782 t 8 7 = false ∧
      cell 782 t 15 1 = false ∧
      cell 782 t 14 2 = false) ∧
     (cell 782 t 12 4 = true ∧
      cell 782 t 11 5 = false ∧
      cell 782 t 10 6 = true ∧
      cell 782 t 9 7 = false ∧
      cell 782 t 8 8 = true ∧
      cell 782 t 16 1 = true ∧
      cell 782 t 15 2 = true ∧
      cell 782 t 14 3 = true ∧
      cell 782 t 13 4 = false) ∧
     (cell 782 t 12 5 = false ∧
      cell 782 t 11 6 = false ∧
      cell 782 t 10 7 = false ∧
      cell 782 t 9 8 = false ∧
      cell 782 t 17 1 = false ∧
      cell 782 t 16 2 = false ∧
      cell 782 t 15 3 = false ∧
      cell 782 t 14 4 = false ∧
      cell 782 t 13 5 = true) ∧
     (cell 782 t 12 6 = true ∧
      cell 782 t 11 7 = false ∧
      cell 782 t 10 8 = true ∧
      cell 782 t 9 9 = true ∧
      cell 782 t 17 2 = true ∧
      cell 782 t 16 3 = false ∧
      cell 782 t 15 4 = true ∧
      cell 782 t 12 7 = false ∧
      cell 782 t 11 8 = false) ∧
     (cell 782 t 10 9 = false ∧
      cell 782 t 17 3 = false ∧
      cell 782 t 16 4 = false ∧
      cell 782 t 12 8 = true ∧
      cell 782 t 11 9 = false ∧
      cell 782 t 10 10 = false ∧
      cell 782 t 17 4 = true ∧
      cell 782 t 12 9 = false ∧
      cell 782 t 11 10 = false) ∧
     (cell 782 t 12 10 = true ∧
      cell 782 t 11 11 = true ∧
      cell 782 t 12 11 = false ∧
      cell 782 t 12 12 = false) ∧
     (cell 782 t 14 5 = true → cell 782 t 13 6 = false) ∧
     (cell 782 t 18 4 = true → cell 782 t 17 5 = false)
  let Trace (t : ℕ) : Prop := cell 782 t 18 4 = false ∧ cell 782 t 19 4 = false ∧
      (46 ≤ t → cell 782 t 18 4 = false ∧
      cell 782 t 19 4 = false ∧
      cell 782 t 20 6 = false ∧
      cell 782 t 19 7 = false ∧
      cell 782 t 20 5 = true ∧
      cell 782 t 19 6 = true ∧
      cell 782 t 18 1 = true ∧
      cell 782 t 18 2 = false ∧
      cell 782 t 18 3 = true ∧
      cell 782 t 19 1 = false ∧
      cell 782 t 19 2 = false ∧
      cell 782 t 19 3 = false ∧
      cell 782 t 19 5 = false ∧
      cell 782 t 20 1 = true ∧
      cell 782 t 20 2 = false ∧
      cell 782 t 20 3 = true ∧
      cell 782 t 20 4 = false)
  have grow (t : ℕ) (ht : 44 ≤ t) (zero : cell 782 t 2 0 = false) (mid : Mid t)
      (p : Patch t) (r : Trace t) : Patch (t+1) ∧ Trace (t+1) := by
    obtain ⟨⟨v3_1, v4_1, v4_2, v5_1, v5_2, v6_1, v6_2, v6_3, v7_1⟩,
      ⟨v7_2, v7_3, v8_1, v8_2, v8_3, v9_1, v9_2, v9_3, v10_1⟩,
      ⟨v10_2, v10_3, v10_4, v10_5, v11_1, v11_2, v11_3, v11_4, v11_5⟩,
      ⟨v12_1, v12_2, v12_3, v12_4, v12_5, v12_6, v13_1, v13_2, v13_3⟩,
      ⟨v13_4, v13_5, v13_6, v14_1, v14_2, v14_3, v14_4, v14_5, v14_6⟩,
      ⟨v14_7, v15_1, v15_2, v15_4, v15_5, v15_6, v15_7, v16_1, v16_2⟩,
      ⟨v16_4, v16_5, v16_6, v16_7, v16_8, v17_1, v17_2, v17_3, v17_4⟩,
      ⟨v17_5, v17_6, v17_7, v17_8, v18_1, v18_2, v18_3, v18_4, v18_5⟩,
      ⟨v18_6, v18_7, v18_8, v18_9, v19_2, v19_3, v19_4, v19_7, v19_8⟩,
      ⟨v19_9, v20_3, v20_4, v20_8, v20_9, v20_10, v21_4, v21_9, v21_10⟩,
      ⟨v22_10, v22_11, v23_11, v24_12⟩, sideA, sideB⟩ := p
    have nextTrace : Trace (t+1) := by
      by_cases h : 46 ≤ t
      · have z := advanceBand ok t h v18_1 v19_2 v20_3 v21_4
          (mid 18 (by decide) (by omega)) (mid 19 (by decide) (by omega))
          (mid 20 (by decide) (by omega)) (r.2.2 h)
        exact ⟨z.1,z.2.1,fun _ => z⟩
      rcases show t+1=45 ∨ t+1=46 by omega with h|h
      · rw [h]
        exact ⟨seed.1,seed.2.1,fun h => by omega⟩
      rw [h]
      exact ⟨seed.2.2.1,seed.2.2.2.1,fun _ => seed.2.2⟩
    refine ⟨?_, nextTrace⟩
    have v2_0 : cell 782 t 2 0 = false := zero
    have v3_0 : cell 782 t 3 0 = false := mid 3 (by decide) (by omega)
    have v4_0 : cell 782 t 4 0 = false := mid 4 (by decide) (by omega)
    have v5_0 : cell 782 t 5 0 = false := mid 5 (by decide) (by omega)
    have v6_0 : cell 782 t 6 0 = false := mid 6 (by decide) (by omega)
    have v7_0 : cell 782 t 7 0 = false := mid 7 (by decide) (by omega)
    have v8_0 : cell 782 t 8 0 = false := mid 8 (by decide) (by omega)
    have v9_0 : cell 782 t 9 0 = false := mid 9 (by decide) (by omega)
    have v10_0 : cell 782 t 10 0 = false := mid 10 (by decide) (by omega)
    have v11_0 : cell 782 t 11 0 = false := mid 11 (by decide) (by omega)
    have v12_0 : cell 782 t 12 0 = false := mid 12 (by decide) (by omega)
    have v13_0 : cell 782 t 13 0 = false := mid 13 (by decide) (by omega)
    have v14_0 : cell 782 t 14 0 = false := mid 14 (by decide) (by omega)
    have v15_0 : cell 782 t 15 0 = false := mid 15 (by decide) (by omega)
    have v16_0 : cell 782 t 16 0 = false := mid 16 (by decide) (by omega)
    have v17_0 : cell 782 t 17 0 = false := mid 17 (by decide) (by omega)
    obtain ⟨n3_1, n4_1, n4_2, n5_1, n5_2, n6_1, n6_2, n6_3, n7_1, n7_2⟩ :=
      step1 t v3_1 v2_0 v4_1 v4_2 v3_0 v5_1 v5_2 v4_0 v6_1 v6_2 v6_3
        v5_0 v7_1 v7_2 v7_3 v6_0 v8_1 v8_2 v8_3
    obtain ⟨n7_3, n8_1, n8_2, n8_3, n9_1, n9_2, n9_3, n10_1, n10_2, n10_3⟩ :=
      step2 t v7_3 v6_2 v6_3 v8_3 v8_1 v7_0 v7_1 v9_1 v9_2 v8_2 v7_2
        v9_3 v8_0 v10_1 v10_2 v10_3 v10_4 v9_0 v11_1 v11_2 v11_3 v11_4
    obtain ⟨n10_4, n10_5, n11_1, n11_2, n11_3, n11_4, n11_5, n12_1, n12_2, n12_3⟩ :=
      step3 t v10_4 v9_3 v11_4 v11_5 v10_5 v11_1 v10_0 v10_1 v12_1 v12_2 v11_2
        v10_2 v12_3 v11_3 v10_3 v12_4 v12_5 v12_6 v11_0 v13_1 v13_2 v13_3 v13_4
    obtain ⟨n12_4, n12_5, n12_6, n13_1, n13_2, n13_3, n13_4, n13_5, n13_6, n14_1⟩ :=
      step4 t v12_4 v11_3 v11_4 v13_4 v13_5 v12_5 v11_5 v13_6 v12_6 v13_1 v12_0
        v12_1 v14_1 v14_2 v13_2 v12_2 v14_3 v13_3 v12_3 v14_4 v14_5 v14_6 v14_7 v13_0 v15_1 v15_2
    obtain ⟨n14_2, n14_3, n14_4, n14_5, n14_6, n14_7, n15_1, n15_2, n15_4, n15_5⟩ :=
      step5 t v14_2 v13_1 v13_2 v15_2 v14_3 v13_3 v15_4 v14_4 v13_4 v15_5 v14_5
        v13_5 v15_6 v14_6 v13_6 v15_7 v14_7 v15_1 v14_0 v14_1 v16_1 v16_2 v16_4 v16_5 v16_6
    obtain ⟨n15_6, n15_7, n16_1, n16_2, n16_4, n16_5, n16_6, n16_7, n16_8, n17_1⟩ :=
      step6 t v15_6 v14_5 v14_6 v16_6 v16_7 v15_7 v14_7 v16_8 v16_1 v15_0 v15_1
        v17_1 v17_2 v16_2 v15_2 v17_3 v16_4 v15_4 v17_4 v17_5 v16_5 v15_5 v17_6 v17_7 v17_8 v16_0 v18_1 v18_2
    obtain ⟨n17_2, n17_3, n17_4, n17_5, n17_6, n17_7, n17_8, n18_1, n18_2, n18_3⟩ :=
      step7 t v17_2 v16_1 v16_2 v18_2 v18_3 v17_3 v18_4 v17_4 v16_4 v18_5 v17_5
        v16_5 v18_6 v17_6 v16_6 v18_7 v17_7 v16_7 v18_8 v17_8 v16_8 v18_9 v18_1 v17_0 v17_1 v19_2 v19_3 v19_4
    obtain ⟨n18_4, n18_6, n18_7, n18_8, n18_9, n19_2, n19_3, n19_4, n19_7, n19_8⟩ :=
      step8 t v18_4 v17_3 v17_4 v19_4 v18_6 v17_5 v17_6 v19_7 v18_7 v17_7 v19_8
        v18_8 v17_8 v19_9 v18_9 v19_2 v18_1 v18_2 v20_3 v19_3 v18_3 v20_4 v20_8 v20_9
    obtain ⟨n19_9, n20_3, n20_4, n20_8, n20_9, n20_10, n21_9, n21_10, n22_10, n22_11⟩ :=
      step9 t v19_9 v18_8 v18_9 v20_9 v20_10 v20_3 v19_2 v19_3 v21_4 v20_4 v19_4
        v20_8 v19_7 v19_8 v21_9 v21_10 v22_10 v22_11 v23_11
    obtain ⟨n23_11, n24_12⟩ :=
      step10 t v23_11 v22_10 v22_11 v24_12
    obtain ⟨n18_5,n21_4,na,nb⟩ :=
      localLinks t nextTrace.1 v17_4 v17_5 v18_4 v18_5 v18_6 v20_3 v20_4 v21_4 sideA sideB
    exact ⟨⟨n3_1,n4_1,n4_2,n5_1,n5_2,n6_1,n6_2,n6_3,n7_1⟩,
      ⟨n7_2,n7_3,n8_1,n8_2,n8_3,n9_1,n9_2,n9_3,n10_1⟩,
      ⟨n10_2,n10_3,n10_4,n10_5,n11_1,n11_2,n11_3,n11_4,n11_5⟩,
      ⟨n12_1,n12_2,n12_3,n12_4,n12_5,n12_6,n13_1,n13_2,n13_3⟩,
      ⟨n13_4,n13_5,n13_6,n14_1,n14_2,n14_3,n14_4,n14_5,n14_6⟩,
      ⟨n14_7,n15_1,n15_2,n15_4,n15_5,n15_6,n15_7,n16_1,n16_2⟩,
      ⟨n16_4,n16_5,n16_6,n16_7,n16_8,n17_1,n17_2,n17_3,n17_4⟩,
      ⟨n17_5,n17_6,n17_7,n17_8,n18_1,n18_2,n18_3,n18_4,n18_5⟩,
      ⟨n18_6,n18_7,n18_8,n18_9,n19_2,n19_3,n19_4,n19_7,n19_8⟩,
      ⟨n19_9,n20_3,n20_4,n20_8,n20_9,n20_10,n21_4,n21_9,n21_10⟩,
      ⟨n22_10,n22_11,n23_11,n24_12⟩,na,nb⟩
  have early (k : ℕ) (hk : 22 ≤ k) (hle : k ≤ 44) : Edge k ∧ Mid k := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨base,middle22⟩
    | succ k h ih =>
      obtain ⟨e,m⟩ := ih (by omega)
      have hzero : cell 782 k 2 0 = false := by
        have z := start.1 ⟨k-22, by omega⟩
        change cell 782 (22+(k-22)) 2 0 = false at z
        rwa [show 22+(k-22) = k by omega] at z
      exact ⟨advance k h e, move k e m hzero⟩
  have run (t : ℕ) (ht : 44 ≤ t) :
      Edge t ∧ Mid t ∧ cell 782 t 2 0 = false ∧ Patch t ∧ Trace t := by
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨e,m⟩ := early 44 (by decide) le_rfl
      exact ⟨e, m, start.2.2.2.1, start.2.2.2.2,
        OMA.R_oeis_a284027_R2_H3_R3_H1_R1.initial.1,
        OMA.R_oeis_a284027_R2_H3_R3_H1_R1.initial.2.2.1,fun h => by omega⟩
    | succ t ht ih =>
      obtain ⟨e,m,z,p,r⟩ := ih
      refine ⟨advance t (by omega) e, move t e m z, ?_, grow t ht z m p r⟩
      have n : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
      have h3 : cell 782 t 3 0 = false := m 3 (by decide) (by omega)
      have h21 : cell 782 t 2 1 = true := p.1.1
      simp only [update_raw, Int.reduceAdd, Int.reduceSub, n, z, h21, h3]
      cases cell 782 t 1 0 <;> rfl
  intro t ht
  have z := (run t ht).2.2.2.2
  refine ⟨z.2.1,fun h => ?_⟩
  have e := z.2.2 h
  exact ⟨e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2.1⟩

theorem pair_iff : (H1 ∧ H2) ↔ ∀ t : ℕ, 46 ≤ t →
    cell 782 t 20 6 = false ∧ cell 782 t 19 7 = false := by
  constructor
  · intro ok t ht
    have z := (band (.inl ok) inv_base inv_step mid_step mid_base t (by omega)).2 ht
    exact ⟨z.1,z.2.1⟩
  · intro dark
    have both (t : ℕ) (ht : 47 ≤ t) :
        (cell 782 t 21 6 = true → cell 782 t 20 7 = false) ∧
        (cell 782 t 18 7 = cell 782 t 20 7 → cell 782 t 20 7 ≠ cell 782 t 19 8) := by
      obtain ⟨a,b,c,d⟩ := (band (.inr dark) inv_base inv_step mid_step mid_base t
        (by omega)).2 (by omega)
      exact (conditions t a b c d).mp (dark (t+1) (by omega))
    exact ⟨fun t h _ => (both t h).1,fun t h _ => (both t h).2⟩

theorem both_steps (a : H1) (b : H2) :
    OMA.R_oeis_a284027_R2_H3_R3_H1_R1.H1 ∧ OMA.R_oeis_a284027_R2_H3_R3_H1_R1.H2 := by
  apply exact_dark.mpr
  intro t ht
  exact (band (.inl ⟨a,b⟩) inv_base inv_step mid_step mid_base t ht).1

theorem recurrence_and_series (a : H1) (b : H2) : type_of% @OMA.S_oeis_a284027.main := by
  obtain ⟨x,y⟩ := both_steps a b
  obtain ⟨_,i,j,k⟩ := axisSteps x y
  exact OMA.R_oeis_a284027_R2.main i j k

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H3_R3_H1_R1.H2 :=
  fun a b => (both_steps a b).2

end OMA.R_oeis_a284027_R2_H3_R3_H1_R1_H2_R1
