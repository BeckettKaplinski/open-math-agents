import OMAReductions.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

-- Credit: @qtyan0721. AI-assisted. Rule 782 by Robert Price.
-- Source: https://oeis.org/A284026
-- Conjecture of Chai Wah Wu, formalized by @clementtrecourt.
-- The axis and parity lemmas follow @qu1r0ra, @thehalvo and #403692.
-- The coupling and corner arguments build on @neurofoo and #420764.
-- The packed seed computation adapts @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403994
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420764

/-!
A two-site sufficient condition for A284026. The 127 sites off the axis
are preserved together with their reflected copies. Only two further
sites are needed as hypotheses. The bit index is 36*max(x,y)+min(x,y).
The local test gives all unspecified sites arbitrary values, identifying
the two reflected inputs on the diagonal. Both infinite tests remain open.
-/
namespace OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782 (cell_swap cell_neg_i cell_neg_j good safeAxis)
open OMA.R_oeis_a284026_R1.Rule782.Rule782Core (paired)
open OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1 (one_light split_iff)

def H1 : Prop := ∀ t : ℕ, 52 ≤ t → t % 2 = 0 → cell 782 t 18 8 = true

def H2 : Prop := ∀ t : ℕ, 52 ≤ t → t % 2 = 0 → cell 782 t 17 15 = false

theorem update_raw (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
      (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

lemma near (t x y : ℕ) :
    cell 782 (t+1) x y = (782 : ℕ).testBit ((cell 782 t x y).toNat + 2 *
     ((cell 782 t (x+1 : ℕ) y).toNat +
      (cell 782 t (if x = 0 then 1 else x-1 : ℕ) y).toNat +
      (cell 782 t x (y+1 : ℕ)).toNat +
      (cell 782 t x (if y = 0 then 1 else y-1 : ℕ)).toNat)) := by
  rw [update_raw, show (x : ℤ)+1 = ((x+1 : ℕ) : ℤ) by omega,
    show (y : ℤ)+1 = ((y+1 : ℕ) : ℤ) by omega]
  have h : cell 782 t ((x : ℤ)-1) y = cell 782 t (if x = 0 then 1 else x-1 : ℕ) y := by
    split
    · subst x
      exact cell_neg_i t 1 y
    · congr 1; omega
  have k : cell 782 t x ((y : ℤ)-1) = cell 782 t x (if y = 0 then 1 else y-1 : ℕ) := by
    split
    · subst y
      exact cell_neg_j t x 1
    · congr 1; omega
  rw [h,k]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in

lemma fixed (h1 : H1) (h2 : H2) :
    (∀ t : ℕ, 22 ≤ t → cell 782 t 2 1 = true) ∧
    (∀ n : ℕ, cell 782 (42+2*n) 12 4 = true) ∧
    (∀ t : ℕ, 44 ≤ t → cell 782 t 17 6 = false) ∧
    (∀ t : ℕ, 23 ≤ t → t%2 = 1 → cell 782 t 4 3 = true) := by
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
  let mask (x y : ℕ) := (299004109430348293377184283406800654632387175240760674620482896296211588036729359039754871756458179187075693854091929490194277450814979002496805602022511332970813791346463610877146099203424349323264 : ℕ).testBit (36*max x y + min x y)
  let col (x y : ℕ) := (299004108684494580104015212962610893431297482934586987074813768071018734144422580006105503567972175379135200214719374932718555796838071038998104105159209643471137893749272421649776385383205064146944 : ℕ).testBit (36*max x y + min x y)
  let down (n : ℕ) := if n = 0 then 1 else n-1
  let readSite (x y : ℕ) (a : Bool) := if x+y < 34 ∧ mask x y = true then col x y else a
  let check (x y : ℕ) := ∀ a b c d : Bool,
      (782 : ℕ).testBit ((col x y).toNat + 2 *
        ((readSite (x+1) y a).toNat + (readSite (down x) y b).toNat +
         (readSite x (y+1) (if x = y then a else c)).toNat +
         (readSite x (down y) (if x = y then b else d)).toNat)) = col x y
  let sq (p : ℕ → ℕ → Bool) := (List.range 34).all fun x =>
    (List.range 34).all fun y => if x+y < 34 ∧ mask x y = true then p x y else true
  have scan (p : ℕ → ℕ → Bool) (hp : sq p = true) (x y : ℕ)
      (l : x+y < 34) (q : mask x y = true) : p x y = true := by
    have h := List.all_eq_true.mp hp x (List.mem_range.mpr (by omega))
    have g := List.all_eq_true.mp h y (List.mem_range.mpr (by omega))
    simpa only [if_pos (And.intro l q)] using g
  let known (x y : ℕ) :=
    (y=0 ∧ 2≤x ∧ col x y=false) ∨ (x=0 ∧ 2≤y ∧ col x y=false) ∨
    (x=18 ∧ y=8 ∧ col x y=true) ∨ (x=8 ∧ y=18 ∧ col x y=true) ∨
    (x=17 ∧ y=15 ∧ col x y=false) ∨ (x=15 ∧ y=17 ∧ col x y=false)
  have closed : sq (fun x y => decide (known x y ∨ check x y)) = true := by decide +kernel
  have init : sq (fun x y =>
      (grid 86 52).testBit (idx 86 x y) == col x y) = true := by decide +kernel
  have early (i j : ℤ) (b : Bool) (lo w : ℕ) (hi : 0 ≤ i ∧ i ≤ 34) (hj : 0 ≤ j ∧ j ≤ 34)
      (a : (List.range w).all (fun n =>
        (grid 86 (lo+n)).testBit (idx 86 i j) == b) = true)
      (t : ℕ) (l : lo ≤ t) (u : t < lo+w) (v : t < 52) : cell 782 t i j = b := by
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, t = lo+n := ⟨t-lo,by omega⟩
    rw [← exact_grid 86 (lo+n) i j (by omega) (by omega)]
    exact eq_of_beq (List.all_eq_true.mp a n (List.mem_range.mpr (by omega)))
  have run (t : ℕ) (ht : 52 ≤ t) : ∀ x y : ℕ, x+y < 34 →
      mask x y = true → cell 782 t x y = col x y := by
    induction ht with
    | refl =>
      intro x y l q
      have b := scan _ init x y l q
      rw [← exact_grid 86 52 x y (by omega) (by omega)]
      exact eq_of_beq b
    | @step t ht ih =>
      have htime : 52 ≤ t := ht
      intro x y l q
      have ca : known x y ∨ check x y := of_decide_eq_true (scan _ closed x y l q)
      rcases ca with k|c
      · have ax (i : ℕ) (li : 2 ≤ i) (ui : i < 34) : cell 782 (t+1) i 0 = false := by
          by_cases h : i=2
          · subst i; exact (safeAxis (t+1) (by omega)).2
          · exact (good safeAxis (t+1) (by omega)).2 i (by omega) (by omega)
        have front (i j : ℕ) (e : (i+j)%2=0) (b : Bool)
            (H : ∀ u : ℕ, 52 ≤ u → u % 2 = 0 → cell 782 u i j = b) :
            cell 782 (t+1) i j = b := by
          by_cases m : t%2=0
          · exact (paired t i j (by omega)).trans (H t ht m)
          · exact H _ (by omega) (by omega)
        rcases k with ⟨rfl,g,b⟩|⟨rfl,g,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩
        · exact (ax x g (by omega)).trans b.symm
        · exact (cell_swap _ y 0).trans ((ax y g (by omega)).trans b.symm)
        · exact (front 18 8 (by decide) true h1).trans b.symm
        · exact (cell_swap _ 18 8).trans ((front 18 8 (by decide) true h1).trans b.symm)
        · exact (front 17 15 (by decide) false h2).trans b.symm
        · exact (cell_swap _ 17 15).trans ((front 17 15 (by decide) false h2).trans b.symm)
      let f (i j : ℕ) := cell 782 t i j
      have val (i j : ℕ) : readSite i j (f i j) = f i j := by
        unfold readSite
        split
        · rename_i m
          exact (ih i j m.1 m.2).symm
        · rfl
      have a := c (f (x+1) y) (f (down x) y) (f x (y+1)) (f x (down y))
      have g : (if x = y then f (x+1) y else f x (y+1)) = f x (y+1) := by
        split
        · subst y; exact cell_swap t x (x+1 : ℕ)
        · rfl
      have j : (if x = y then f (down x) y else f x (down y)) = f x (down y) := by
        split
        · subst y; exact cell_swap t x (down x)
        · rfl
      rw [g,j,val,val,val,val] at a
      rw [near, ih x y l q]
      exact a
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    by_cases h : 52 ≤ t
    · exact run t h 2 1 (by decide) (by decide)
    · exact early 2 1 true 22 30 (by decide) (by decide) (by decide +kernel) t (by omega) (by omega) (by omega)
  · intro n; let t := 42+2*n
    by_cases h : 52 ≤ t
    · exact run t h 12 4 (by decide) (by decide)
    · exact early 12 4 true 42 10 (by decide) (by decide) (by decide +kernel) t (by omega) (by omega) (by omega)
  · intro t ht
    by_cases h : 52 ≤ t
    · exact run t h 17 6 (by decide) (by decide)
    · exact early 17 6 false 44 8 (by decide) (by decide) (by decide +kernel) t (by omega) (by omega) (by omega)
  · intro t ht _
    by_cases h : 52 ≤ t
    · exact run t h 4 3 (by decide) (by decide)
    · exact early 4 3 true 23 29 (by decide) (by decide) (by decide +kernel) t (by omega) (by omega) (by omega)

theorem clockStep (t : ℕ) (ht : 22 ≤ t) (a : cell 782 t 2 1 = true) :
    cell 782 (t+2) 1 0 = !(cell 782 t 1 0) := by
  have b : cell 782 (t+1) 1 1 = cell 782 t 1 0 := by
    rw [update_raw]
    change (782 : ℕ).testBit ((cell 782 t 1 1).toNat + 2 *
      ((cell 782 t 2 1).toNat + (cell 782 t 0 1).toNat +
       (cell 782 t 1 2).toNat + (cell 782 t 1 0).toNat)) = _
    rw [cell_swap t 1 0, cell_swap t 2 1, a]
    cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> decide
  rw [update_raw (t+1)]
  change (782 : ℕ).testBit ((cell 782 (t+1) 1 0).toNat + 2 *
    ((cell 782 (t+1) 2 0).toNat + (cell 782 (t+1) 0 0).toNat +
     (cell 782 (t+1) 1 1).toNat + (cell 782 (t+1) 1 (-1)).toNat)) = _
  rw [cell_neg_j (t+1) 1 1, b, (safeAxis (t+1) (by omega)).1, (safeAxis (t+1) (by omega)).2]
  cases cell 782 (t+1) 1 0 <;> cases cell 782 t 1 0 <;> decide

theorem recurrence_and_series (a : H1) (b : H2) : type_of% @OMA.S_oeis_a284026.main := by
  apply OMA.R_oeis_a284026_R1.main
  · intro t ht h
    rw [clockStep t ht ((fixed a b).1 t ht), h]
    rfl
  · intro t ht _ h
    rw [clockStep t ht ((fixed a b).1 t ht), h]
    rfl

theorem both (a : H1) (b : H2) :
    OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 ∧ OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 :=
  split_iff.mpr (one_light.mpr (fixed a b).2.1)

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 :=
  fun h k => (both h k).1

end OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
