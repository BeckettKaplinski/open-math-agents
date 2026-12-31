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
A finite invariant for the single seed. Four tests of adjacent pairs on diagonal 34
suffice for 264 fixed representatives under reflection and transposition.
The mask uses index 36*max(x,y)+min(x,y) in the first quadrant. Two
diagonal cells need the equality of reflected neighbours. We verify the
truth table for all unspecified bits and use a packed seed computation.
The four hypotheses about the infinite trajectory are open.
Their conjunction allows 120 of the 512 assignments on the nine sites.
The last step to the recurrence and series uses R2.main as in the
independent diagonal-27 approach by @PythonProgrammer77 in
oeis-a284027.R2.H3.R3.H1.R1.H2.R1.
-/
namespace OMA.R_oeis_a284027_R2_H3_R3_H1_R1_H2_R2
open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R2 (cell_swap cell_neg_i cell_neg_j)
open OMA.R_oeis_a284027_R2_H3_R3 (update_raw paired)
open OMA.R_oeis_a284027_R2_H3_R3_H1_R1 (exact_dark axisSteps)

def H1 : Prop := ∀ t : ℕ, 114 ≤ t → t % 2 = 0 →
    cell 782 t 27 7 = true → cell 782 t 28 6 = false ∧ cell 782 t 26 8 = false

def H2 : Prop := ∀ t : ℕ, 114 ≤ t → t % 2 = 0 →
    cell 782 t 26 8 = true → cell 782 t 25 9 = false

def H3 : Prop := ∀ t : ℕ, 114 ≤ t → t % 2 = 0 →
    cell 782 t 22 12 = false → cell 782 t 23 11 = true ∧ cell 782 t 21 13 = true

def H4 : Prop := ∀ t : ℕ, 114 ≤ t → t % 2 = 0 →
    cell 782 t 17 17 = true → cell 782 t 18 16 = false

lemma one (a b : Bool) (h : a = true → b = false) :
    (782 : ℕ).testBit (1 + 2*(b.toNat + 0 + a.toNat + 0)) = true ∧
    (782 : ℕ).testBit (1 + 2*(a.toNat + 0 + b.toNat + 0)) = true := by
  revert a b
  decide +kernel

lemma zeroPair (a b : Bool) (h : a = false → b = true) :
    (782 : ℕ).testBit (0 + 2*(b.toNat + 0 + a.toNat + 1)) = false ∧
    (782 : ℕ).testBit (0 + 2*(a.toNat + 1 + b.toNat + 0)) = false := by
  revert a b
  decide +kernel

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
lemma fixed (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ t : ℕ, 44 ≤ t → cell 782 t 19 4 = false ∧ cell 782 t 17 6 = false := by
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
  let mask (x y : ℕ) := (175555970206467472250704970875317885148131469367779344919549126272295544515987294867610009161192584006999126604227294195302744651341742850075111511041886563526758131513011057051788836035462465035768309872576191309135113335861768592228965011806404304166074224810523343105093991750100093554504261954999156736 : ℕ).testBit (36*max x y + min x y)
  let col (x y : ℕ) := (3273178107718261728301146053851688213790742363271967002310431099410796216402257804124967617566594200834014572168700751917901640863711217213928378160980915077686469906187724656811037695795655611663354393880858782329350285164869295158608780590509955822940266911213679821307040945604261948705210368 : ℕ).testBit (36*max x y + min x y)
  let down (n : ℕ) := if n = 0 then 1 else n-1
  let readSite (x y : ℕ) (a : Bool) := if mask x y then col x y else a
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
  have closed : sq (fun x y => decide (x+y < 33 → check x y)) = true := by decide +kernel
  have init : sq (fun x y =>
      (grid 148 114).testBit (idx 148 x y) == col x y) = true := by decide +kernel
  have earlier : (List.range 70).all (fun n =>
      !(grid 148 (44+n)).testBit (idx 148 19 4) &&
      !(grid 148 (44+n)).testBit (idx 148 17 6)) = true := by decide +kernel
  have run (t : ℕ) (ht : 114 ≤ t) : ∀ x y : ℕ, x+y < 34 →
      mask x y = true → cell 782 t x y = col x y := by
    induction ht with
    | refl =>
      intro x y l q
      have b := scan _ init x y l q
      rw [← exact_grid 148 114 x y (by omega) (by omega)]
      exact eq_of_beq b
    | @step t ht ih =>
      intro x y l q
      by_cases edge : x+y = 33
      · have keys : (List.range 34).all (fun k =>
            decide (mask (33-k) k = true → k ≤ 16 →
              k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 11 ∨ k = 12 ∨ k = 16)) = true := by
          decide +kernel
        have upper (i j : ℕ) (e : i+j = 33) (d : j ≤ i) (m : mask i j = true) :
            cell 782 (t+1) i j = col i j := by
          by_cases even : t%2 = 0
          · rw [show i = 33-j by omega] at m ⊢
            have ky := of_decide_eq_true (List.all_eq_true.mp keys j (List.mem_range.mpr (by omega))) m (by omega)
            have a := h1 t ht even
            have b := h2 t ht even
            have c := h3 t ht even
            have d' := h4 t ht even
            have u : cell 782 t 27 7 = true → cell 782 t 28 6 = false := fun h => (a h).1
            have v : cell 782 t 27 7 = true → cell 782 t 26 8 = false := fun h => (a h).2
            have w : cell 782 t 22 12 = false → cell 782 t 23 11 = true := fun h => (c h).1
            have z : cell 782 t 22 12 = false → cell 782 t 21 13 = true := fun h => (c h).2
            rcases ky with rfl|rfl|rfl|rfl|rfl|rfl
            · erw [near, ih 27 6 (by decide) (by decide), ih 26 6 (by decide) (by decide),
                  ih 27 5 (by decide) (by decide)]
              exact (one _ _ u).1
            · erw [near, ih 26 7 (by decide) (by decide), ih 25 7 (by decide) (by decide),
                  ih 26 6 (by decide) (by decide)]
              exact (one _ _ v).2
            · erw [near, ih 25 8 (by decide) (by decide), ih 24 8 (by decide) (by decide),
                  ih 25 7 (by decide) (by decide)]
              exact (one _ _ b).2
            · erw [near, ih 22 11 (by decide) (by decide), ih 21 11 (by decide) (by decide),
                  ih 22 10 (by decide) (by decide)]
              exact (zeroPair _ _ w).1
            · erw [near, ih 21 12 (by decide) (by decide), ih 20 12 (by decide) (by decide),
                  ih 21 11 (by decide) (by decide)]
              exact (zeroPair _ _ z).2
            · erw [near, ih 17 16 (by decide) (by decide), ih 16 16 (by decide) (by decide),
                  ih 17 15 (by decide) (by decide)]
              exact (one _ _ d').1
          · exact (paired t i j (by omega)).trans (ih i j (by omega) m)
        by_cases d : y ≤ x
        · exact upper x y edge d q
        · rw [cell_swap (t+1) y x]
          have mc : mask y x = mask x y := by unfold mask; rw [Nat.max_comm y x, Nat.min_comm y x]
          have cc : col y x = col x y := by unfold col; rw [Nat.max_comm y x, Nat.min_comm y x]
          rw [← cc]
          exact upper y x (by omega) (by omega) (mc.trans q)
      let f (i j : ℕ) := cell 782 t i j
      have val (i j : ℕ) (h : i+j < 34) : readSite i j (f i j) = f i j := by
        unfold readSite
        split
        · rename_i m
          exact (ih i j h m).symm
        · rfl
      have c : check x y := of_decide_eq_true (scan _ closed x y l q) (by omega)
      have a := c (f (x+1) y) (f (down x) y) (f x (y+1)) (f x (down y))
      have g : (if x = y then f (x+1) y else f x (y+1)) = f x (y+1) := by
        split
        · subst y; exact cell_swap t x (x+1 : ℕ)
        · rfl
      have j : (if x = y then f (down x) y else f x (down y)) = f x (down y) := by
        split
        · subst y; exact cell_swap t x (down x)
        · rfl
      rw [g,j,val (x+1) y (by omega), val (down x) y (by unfold down; split <;> omega),
          val x (y+1) (by omega), val x (down y) (by unfold down; split <;> omega)] at a
      rw [near, ih x y l q]
      exact a
  intro t ht
  by_cases late : 114 ≤ t
  · exact ⟨run t late 19 4 (by decide) (by decide),run t late 17 6 (by decide) (by decide)⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, t=44+n := ⟨t-44,by omega⟩
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp earlier n (List.mem_range.mpr (by omega)))
  rw [← exact_grid 148 (44+n) 19 4 (by omega) (by omega),
      ← exact_grid 148 (44+n) 17 6 (by omega) (by omega)]
  exact ⟨(Bool.not_eq_true' _).mp h.1,(Bool.not_eq_true' _).mp h.2⟩

theorem both (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    OMA.R_oeis_a284027_R2_H3_R3_H1_R1.H1 ∧ OMA.R_oeis_a284027_R2_H3_R3_H1_R1.H2 :=
  exact_dark.mpr (fun t ht => (fixed h1 h2 h3 h4 t ht).1)

theorem axis (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    (∀ t : ℕ, 23 ≤ t → t % 2 = 1 → cell 782 t 4 3 = true) ∧
    OMA.R_oeis_a284027_R2.H1 ∧ OMA.R_oeis_a284027_R2.H2 ∧ OMA.R_oeis_a284027_R2.H3 :=
  axisSteps (both h1 h2 h3 h4).1 (both h1 h2 h3 h4).2

theorem recurrence_and_series (a : H1) (b : H2) (c : H3) (d : H4) :
    type_of% @OMA.S_oeis_a284027.main := by
  obtain ⟨_,i,j,k⟩ := axis a b c d
  exact OMA.R_oeis_a284027_R2.main i j k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a284027_R2_H3_R3_H1_R1.H2 :=
  fun a b c d => (both a b c d).2

end OMA.R_oeis_a284027_R2_H3_R3_H1_R1_H2_R2
