import OMAReductions.R_oeis_a284027_R2_H3_R3_H1_R1

-- Credit: @qtyan0721. AI-assisted.
-- Rule 782 by Robert Price, conjecture of Chai Wah Wu, formalized by @clementtrecourt.
-- Source: https://oeis.org/A284027
-- Adapts the 94-cell induction in #404306 and the packing used in #403994.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404306
-- Grid and axis via @qu1r0ra and @eskrishnaram-ai, pairing via @thehalvo.
-- Packing via @dchaplinsky and @drdedge.
-- The separate trace in the induction is adapted from @sturdy4days:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/198d969bfd3238d9c2cb15da7d6c2d0e8ea3e64d/reductions/oeis-a284027.R2.H3.R3.H2.R1.lean


/-!
A strip through radius 24. Two tests on the odd rows of radii 23 and 25
are equivalent to two dark cells on radius 24 from time 46. This implies
permanence at (19,4) and both parent hypotheses. In particular, two lit
sites of radius 25 suffice, independently of the other inputs. Persistence
of these tests from the single seed is still open. Theorem three27
also gives a sufficient condition on three bits of diagonal 27.
-/
namespace OMA.R_oeis_a284027_R2_H3_R3_H1_R1_H1_R1
open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R2 (cell_swap cell_neg_j inv_base inv_step mid_step mid_base)
open OMA.R_oeis_a284027_R2_H3_R3
  (update_raw paired start step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 protect)

open OMA.R_oeis_a284027_R2_H3_R3_H1_R1 (initial maintain localLinks exact_dark)

def H1 : Prop := ∀ t : ℕ, 47 ≤ t → t % 2 = 1 →
  cell 782 t 21 4 = true ∨ cell 782 t 20 5 = true

def H2 : Prop := ∀ t : ℕ, 47 ≤ t → t % 2 = 1 →
  (cell 782 t 18 5).toNat + (cell 782 t 20 5).toNat + (cell 782 t 19 6).toNat ≠ 1

set_option maxHeartbeats 3000000 in
lemma origin :
    cell 782 45 19 4 = false ∧ cell 782 46 19 4 = false ∧
    (cell 782 46 20 5 = true ∧ cell 782 46 19 6 = true ∧
    cell 782 46 20 6 = false ∧ cell 782 46 19 7 = false) ∧
    cell 782 46 18 1 = true ∧
    cell 782 46 19 1 = false ∧
    cell 782 46 18 2 = false ∧
    cell 782 46 20 1 = true ∧
    cell 782 46 19 2 = false ∧
    cell 782 46 20 2 = false ∧
    cell 782 46 19 3 = false ∧
    cell 782 46 20 3 = true ∧
    cell 782 46 20 4 = false ∧
    cell 782 46 19 5 = false := by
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
  rw [← exact_grid 68 45 19 4 (by omega) (by omega),
      ← exact_grid 68 46 19 4 (by omega) (by omega),
      ← exact_grid 68 46 20 5 (by omega) (by omega),
      ← exact_grid 68 46 19 6 (by omega) (by omega),
      ← exact_grid 68 46 20 6 (by omega) (by omega),
      ← exact_grid 68 46 19 7 (by omega) (by omega),
      ← exact_grid 68 46 18 1 (by omega) (by omega),
      ← exact_grid 68 46 19 1 (by omega) (by omega),
      ← exact_grid 68 46 18 2 (by omega) (by omega),
      ← exact_grid 68 46 20 1 (by omega) (by omega),
      ← exact_grid 68 46 19 2 (by omega) (by omega),
      ← exact_grid 68 46 20 2 (by omega) (by omega),
      ← exact_grid 68 46 19 3 (by omega) (by omega),
      ← exact_grid 68 46 20 3 (by omega) (by omega),
      ← exact_grid 68 46 20 4 (by omega) (by omega),
      ← exact_grid 68 46 19 5 (by omega) (by omega)]
  decide +kernel

lemma boundary (t : ℕ) (a : cell 782 t 20 3 = true)
    (b : cell 782 t 19 4 = false) (c : cell 782 t 20 4 = false)
    (d : cell 782 t 19 5 = false) :
    (cell 782 (t+1) 20 4 = false ∧ cell 782 (t+1) 19 5 = false) ↔
    (cell 782 t 21 4 = true ∨ cell 782 t 20 5 = true) ∧
    (cell 782 t 18 5).toNat + (cell 782 t 20 5).toNat + (cell 782 t 19 6).toNat ≠ 1 := by
  simp only [update_raw, Int.reduceAdd, Int.reduceSub, a, b, c, d]
  generalize cell 782 t 18 5 = i
  generalize cell 782 t 21 4 = j
  generalize cell 782 t 20 5 = u
  generalize cell 782 t 19 6 = v
  revert i j u v
  decide +kernel

lemma push (t : ℕ) (ok : ((H1 ∧ H2) ∨
      (∀ n : ℕ, 46 ≤ n → cell 782 n 20 4 = false ∧ cell 782 n 19 5 = false)) ∨
      (cell 782 t 20 5 = true ∧ cell 782 t 19 6 = true)) (ht : 46 ≤ t)
    (c18_0 : cell 782 t 18 0 = false)
    (c19_0 : cell 782 t 19 0 = false)
    (c20_0 : cell 782 t 20 0 = false)
    (c17_1 : cell 782 t 17 1 = false)
    (c17_2 : cell 782 t 17 2 = true)
    (c18_3 : cell 782 t 18 3 = true)
    (c19_4 : cell 782 t 19 4 = false)
    (r : cell 782 t 18 1 = true ∧
    cell 782 t 19 1 = false ∧
    cell 782 t 18 2 = false ∧
    cell 782 t 20 1 = true ∧
    cell 782 t 19 2 = false ∧
    cell 782 t 20 2 = false ∧
    cell 782 t 19 3 = false ∧
    cell 782 t 20 3 = true ∧
    cell 782 t 20 4 = false ∧
    cell 782 t 19 5 = false) :
    cell 782 (t+1) 18 1 = true ∧
    cell 782 (t+1) 19 1 = false ∧
    cell 782 (t+1) 18 2 = false ∧
    cell 782 (t+1) 20 1 = true ∧
    cell 782 (t+1) 19 2 = false ∧
    cell 782 (t+1) 20 2 = false ∧
    cell 782 (t+1) 19 3 = false ∧
    cell 782 (t+1) 20 3 = true ∧
    cell 782 (t+1) 20 4 = false ∧
    cell 782 (t+1) 19 5 = false := by
  obtain ⟨c18_1,c19_1,c18_2,c20_1,c19_2,c20_2,c19_3,c20_3,c20_4,c19_5⟩ := r
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c18_1, c19_1, c17_1, c18_2, c18_0]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c19_1, c20_1, c18_1, c19_2, c19_0]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c18_2, c19_2, c17_2, c18_3, c18_1]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c20_1, c19_1, c20_2, c20_0]
    cases cell 782 t 21 1 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c19_2, c20_2, c18_2, c19_3, c19_1]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c20_2, c19_2, c20_3, c20_1]
    cases cell 782 t 21 2 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c19_3, c20_3, c18_3, c19_4, c19_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, c20_3, c19_3, c20_4, c20_2]
    cases cell 782 t 21 3 <;> rfl
  · by_cases he : t % 2 = 0
    · rw [paired t 20 4 (by omega), paired t 19 5 (by omega)]
      exact ⟨c20_4,c19_5⟩
    rcases ok with (⟨a,b⟩ | d) | ⟨p,q⟩
    · exact (boundary t c20_3 c19_4 c20_4 c19_5).mpr
        ⟨a t (by omega) (by omega),b t (by omega) (by omega)⟩
    · exact d (t+1) (by omega)
    · apply (boundary t c20_3 c19_4 c20_4 c19_5).mpr
      refine ⟨Or.inr p,?_⟩
      rw [p,q]
      cases cell 782 t 18 5 <;> decide

lemma keep (t : ℕ) (a : cell 782 t 18 4 = false)
    (b : cell 782 t 19 4 = false) (r : cell 782 t 18 1 = true ∧
    cell 782 t 19 1 = false ∧
    cell 782 t 18 2 = false ∧
    cell 782 t 20 1 = true ∧
    cell 782 t 19 2 = false ∧
    cell 782 t 20 2 = false ∧
    cell 782 t 19 3 = false ∧
    cell 782 t 20 3 = true ∧
    cell 782 t 20 4 = false ∧
    cell 782 t 19 5 = false) :
    cell 782 (t+1) 19 4 = false := by
  obtain ⟨_,_,_,_,_,_,c,_,d,e⟩ := r
  rw [update_raw]
  simp only [Int.reduceAdd, Int.reduceSub, a, b, c, d, e]
  rfl

lemma extend27 (t : ℕ) (ht : 46 ≤ t) (z : (∀ n : ℕ, 47 ≤ n → n % 2 = 1 →
       cell 782 n 20 7 ≠ cell 782 n 19 8 ∧
       (cell 782 n 21 6 = false ∨ cell 782 n 20 7 = false)))
    (p : cell 782 t 20 4 = false) (q : cell 782 t 19 5 = false)
    (r : cell 782 t 20 5 = true ∧ cell 782 t 19 6 = true ∧
    cell 782 t 20 6 = false ∧ cell 782 t 19 7 = false) :
    cell 782 (t+1) 20 5 = true ∧ cell 782 (t+1) 19 6 = true ∧
    cell 782 (t+1) 20 6 = false ∧ cell 782 (t+1) 19 7 = false := by
  obtain ⟨b,c,g,l⟩ := r
  by_cases ev : t % 2 = 0
  · rw [paired t 20 6 (by omega), paired t 19 7 (by omega)]
    refine ⟨?_,?_,g,l⟩
    · rw [update_raw]
      simp only [Int.reduceAdd, Int.reduceSub, b, p, q, g]
      cases cell 782 t 21 5 <;> rfl
    · rw [update_raw]
      simp only [Int.reduceAdd, Int.reduceSub, c, q, g, l]
      cases cell 782 t 18 6 <;> rfl
  · rw [paired t 20 5 (by omega), paired t 19 6 (by omega)]
    obtain ⟨neq,zero⟩ := z t (by omega) (by omega)
    refine ⟨b,c,?_,?_⟩
    · rw [update_raw]
      simp only [Int.reduceAdd, Int.reduceSub, b, c, g]
      revert zero
      cases cell 782 t 21 6 <;> cases cell 782 t 20 7 <;> decide
    · rw [update_raw]
      simp only [Int.reduceAdd, Int.reduceSub, c, l]
      revert neq
      cases cell 782 t 20 7 <;> cases cell 782 t 19 8 <;> cases cell 782 t 18 7 <;> decide

-- Simultaneous induction, adapting @qtyan0721’s sweep and protect.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2463dc2f02f4d559ec544215d57a6246d7fa82e/reductions/oeis-a284027.R2.H3.R3.lean#L1043-L1514 (via LTS Wiki)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2500 in
lemma walk (ok : ((H1 ∧ H2) ∨
      (∀ t : ℕ, 46 ≤ t → cell 782 t 20 4 = false ∧ cell 782 t 19 5 = false)) ∨
      (∀ n : ℕ, 47 ≤ n → n % 2 = 1 →
       cell 782 n 20 7 ≠ cell 782 n 19 8 ∧
       (cell 782 n 21 6 = false ∨ cell 782 n 20 7 = false))) {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false) :
    ∀ t : ℕ, 44 ≤ t → cell 782 t 19 4 = false ∧
      (46 ≤ t → cell 782 t 20 3 = true ∧ cell 782 t 20 4 = false ∧ cell 782 t 19 5 = false) := by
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
  let Trace (t : ℕ) : Prop := cell 782 t 18 4 = false ∧ cell 782 t 18 3 = true ∧
      cell 782 t 19 4 = false ∧
      (cell 782 t 18 2 = true → cell 782 t 19 3 = false) ∧
      (46 ≤ t → ((∀ n : ℕ, 47 ≤ n → n % 2 = 1 →
       cell 782 n 20 7 ≠ cell 782 n 19 8 ∧
       (cell 782 n 21 6 = false ∨ cell 782 n 20 7 = false)) →
       cell 782 t 20 5 = true ∧ cell 782 t 19 6 = true ∧
    cell 782 t 20 6 = false ∧ cell 782 t 19 7 = false) ∧
    cell 782 t 18 1 = true ∧
    cell 782 t 19 1 = false ∧
    cell 782 t 18 2 = false ∧
    cell 782 t 20 1 = true ∧
    cell 782 t 19 2 = false ∧
    cell 782 t 20 2 = false ∧
    cell 782 t 19 3 = false ∧
    cell 782 t 20 3 = true ∧
    cell 782 t 20 4 = false ∧
    cell 782 t 19 5 = false)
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
      obtain ⟨u,p0,h,w,cond⟩ := r
      obtain ⟨u1,p1,w1,_⟩ := maintain t u p0 h w v19_2 v20_3 v21_4
      refine ⟨u1,p1,?_,w1,?_⟩
      · by_cases late : 46 ≤ t
        · exact keep t u h (cond late).2
        rcases (show t = 44 ∨ t = 45 by omega) with rfl | rfl
        · exact origin.1
        · exact origin.2.1
      · intro l
        by_cases late : 46 ≤ t
        · obtain ⟨fd,st⟩ := cond late
          constructor
          · intro z
            have pq := st.2.2.2.2.2.2.2.2
            exact extend27 t late z pq.1 pq.2 (fd z)
          · refine push t ?_ late (mid 18 (by decide) (by omega)) (mid 19 (by decide) (by omega))
              (mid 20 (by decide) (by omega)) v18_1 v19_2 p0 h st
            rcases ok with a | z
            · exact Or.inl a
            · exact Or.inr ⟨(fd z).1,(fd z).2.1⟩
        have z : t = 45 := by omega
        subst t
        exact ⟨fun _ => origin.2.2.1,origin.2.2.2⟩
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
      exact ⟨e, m, start.2.2.2.1, start.2.2.2.2, initial.1, initial.2.1, initial.2.2.1,
        initial.2.2.2.1,fun h => by omega⟩
    | succ t ht ih =>
      obtain ⟨e,m,z,p,r⟩ := ih
      refine ⟨advance t (by omega) e, move t e m z, ?_, grow t ht z m p r⟩
      have n : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
      have h3 : cell 782 t 3 0 = false := m 3 (by decide) (by omega)
      have h21 : cell 782 t 2 1 = true := p.1.1
      simp only [update_raw, Int.reduceAdd, Int.reduceSub, n, z, h21, h3]
      cases cell 782 t 1 0 <;> rfl
  intro t ht
  have r := (run t ht).2.2.2.2
  refine ⟨r.2.2.1,?_⟩
  intro l
  obtain ⟨_,_,_,_,_,_,_,a,b,c⟩ := (r.2.2.2.2 l).2
  exact ⟨a,b,c⟩

theorem exact_outer : (H1 ∧ H2) ↔
    (∀ t : ℕ, 46 ≤ t → cell 782 t 20 4 = false ∧ cell 782 t 19 5 = false) := by
  constructor
  · intro g t ht
    exact ((walk (.inl (.inl g)) inv_base inv_step mid_step mid_base t (by omega)).2 ht).2
  · intro d
    have both (t : ℕ) (ht : 47 ≤ t) :
        (cell 782 t 21 4 = true ∨ cell 782 t 20 5 = true) ∧
        (cell 782 t 18 5).toNat + (cell 782 t 20 5).toNat + (cell 782 t 19 6).toNat ≠ 1 := by
      obtain ⟨h,z⟩ := walk (.inl (.inr d)) inv_base inv_step mid_step mid_base t (by omega)
      obtain ⟨a,b,c⟩ := z (by omega)
      exact (boundary t a h b c).mp (d (t+1) (by omega))
    exact ⟨fun t ht _ => (both t ht).1,fun t ht _ => (both t ht).2⟩

theorem dark (a : H1) (b : H2) : ∀ t : ℕ, 44 ≤ t → cell 782 t 19 4 = false :=
  fun t ht => (walk (.inl (.inl ⟨a,b⟩)) inv_base inv_step mid_step mid_base t ht).1

theorem twoLights
    (u : ∀ t : ℕ, 47 ≤ t → t % 2 = 1 → cell 782 t 20 5 = true)
    (v : ∀ t : ℕ, 47 ≤ t → t % 2 = 1 → cell 782 t 19 6 = true) :
    ∀ t : ℕ, 44 ≤ t → cell 782 t 19 4 = false := by
  apply dark (fun t ht he => Or.inr (u t ht he))
  intro t ht he
  rw [u t ht he, v t ht he]
  cases cell 782 t 18 5 <;> decide

theorem three27 (z : (∀ n : ℕ, 47 ≤ n → n % 2 = 1 →
       cell 782 n 20 7 ≠ cell 782 n 19 8 ∧
       (cell 782 n 21 6 = false ∨ cell 782 n 20 7 = false))) :
    ∀ t : ℕ, 44 ≤ t → cell 782 t 19 4 = false :=
  fun t ht => (walk (.inr z) inv_base inv_step mid_step mid_base t ht).1

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H3_R3_H1_R1.H1 :=
  fun a b => (exact_dark.mpr (dark a b)).1

end OMA.R_oeis_a284027_R2_H3_R3_H1_R1_H1_R1
