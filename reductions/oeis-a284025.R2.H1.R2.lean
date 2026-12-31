import OMAReductions.R_oeis_a284025_R2

-- Credit: @qtyan0721. AI-assisted. Rule 782 by Robert Price.
-- Source: https://oeis.org/A284025
-- Conjecture of Chai Wah Wu, formalized by @clementtrecourt.
-- Conservation and gap extension by @erubboli in the parent.
-- Reflection and stuttering follow @perturbedmuffin, @qu1r0ra and @thehalvo.
-- The packed computation follows @dchaplinsky and @drdedge.
-- The mask builds on @neurofoo and the two-site certificate of #423065.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423065
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403994

/-!
Two independent repairs for Rule 782. Track 126 sites, their reflections,
a variable pair on the left, one site on the right and the growing axis gap.
At odd times the left pair is complementary. After a collision (two or
three of the three inputs live), require the outer two inputs to be dark
until and including the first dark middle input. Further pulses on the
middle wire can delay recovery arbitrarily. On the right, the pulse 11 may
be followed by arbitrarily long runs of 00 provided a three-site local
test holds. We also allow the previous forbidden simultaneous firing
under a bound on three other sites. The three infinite conditions remain
open. Together they imply both frequency hypotheses and the registered
recurrence and series. The 126-site proof adapts the earlier A284025
R2.H2.R2 certificate by @qtyan0721 with a different right-hand invariant.
-/
namespace OMA.R_oeis_a284025_R2_H1_R2
open OMA.S_oeis_a284025 (cell)
open OMA.R_oeis_a284025_R2 (grow reflectY deficit)
open Finset

def H1 : Prop := ∀ t : ℕ, 53 ≤ t → t % 2 = 1 →
  2 ≤ (cell 782 t 18 7).toNat + (cell 782 t 19 8).toNat + (cell 782 t 18 9).toNat →
  ∀ n : ℕ, (∀ j : ℕ, j < n → cell 782 (t+2+2*j) 19 8 = true) →
    cell 782 (t+2+2*n) 18 7 = false ∧ cell 782 (t+2+2*n) 18 9 = false

def H2 : Prop := ∀ t : ℕ, 53 ≤ t → t % 2 = 1 →
  cell 782 t 19 14 = true → cell 782 t 19 16 = true →
    (cell 782 t 18 13).toNat + (cell 782 t 20 15).toNat + (cell 782 t 18 17).toNat ≤ 1

def H3 : Prop := ∀ t : ℕ, 53 ≤ t → t % 2 = 1 →
  cell 782 t 19 16 = true → cell 782 t 18 17 = true →
  ∀ n : Nat, (∀ j : Nat, j ≤ n → cell 782 (t+2+2*j) 19 16 = false ∧
      cell 782 (t+2+2*j) 18 17 = false) →
    (cell 782 (t+2+2*n) 19 14 = true ∨ cell 782 (t+2+2*n) 20 15 = true) ∧
    (cell 782 (t+2+2*n) 19 14 = true → cell 782 (t+2+2*n) 18 13 = false)

theorem cell_swap (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

private theorem axisNext (t : ℕ) (x : ℤ) :
    cell 782 (t + 1) x 0 =
      (782 : ℕ).testBit ((cell 782 t x 0).toNat +
        2 * ((cell 782 t (x + 1) 0).toNat + (cell 782 t (x - 1) 0).toNat +
          (cell 782 t x 1).toNat + (cell 782 t x 1).toNat)) := by
  simp only [cell, zero_add, zero_sub, reflectY]

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have evolve (t : ℕ) (i j : ℤ) :
      cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
        (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl
  have idempotent (c e w n s : Bool) : update (update c e w n s) e w n s = update c e w n s := by
    unfold update
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have isolated (c : Bool) : update c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

private theorem firstGapNext (t : ℕ) (hsupport : cell 782 t 2 1 = true)
    (hzero : cell 782 t 2 0 = false) (hthree : cell 782 t 3 0 = false) :
    cell 782 (t + 1) 2 0 = false := by
  rw [axisNext, show (2 : ℤ) + 1 = 3 by decide,
    show (2 : ℤ) - 1 = 1 by decide, hzero, hthree, hsupport]
  cases hc : cell 782 t 1 0 <;> decide


theorem cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j :=
  (cell_swap t j (-i)).trans ((reflectY t j i).trans (cell_swap t i j))

private def stepBit (a b c d e : Bool) : Bool :=
  (782 : ℕ).testBit (a.toNat + 2*(b.toNat+c.toNat+d.toNat+e.toNat))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
theorem pulseGate : ∀ A B a c s b x y z u v : Bool,
    (A = true ∨ B = true) →
    (B = false → c = true → u = false → v = false →
      (y = true ∨ z = true) ∧ (y = true → x = false)) →
    (y = true → u = true → x.toNat + z.toNat + v.toNat ≤ 1) →
    let S := stepBit s y true A x
    let P := stepBit a z A u y
    let Q := stepBit b u B v A
    let R := stepBit c v B v B
    let L := stepBit A P false Q S
    let M := stepBit B Q false R false
    (L = true ∨ M = true) ∧
      (M = false → R = true → (u = true ∧ v = true) ∨
      (B = false ∧ c = true ∧ u = false ∧ v = false)) := by
  dsimp only
  decide +kernel

/-- The right-hand condition advances by two ticks. The second conjunct
    tracks the pulse until the first nonzero successor, allowing delayed repair. -/
theorem rightPulse (t : Nat) (odd : t % 2 = 1)
    (h31 : cell 782 t 17 14 = true)
    (h32 : cell 782 (t+1) 17 15 = false)
    (hdiag : cell 782 (t+1) 16 16 = false)
    (guard : cell 782 t 18 15 = true ∨ cell 782 t 17 16 = true)
    (repair : cell 782 t 17 16 = false → cell 782 t 17 17 = true →
      cell 782 t 19 16 = false → cell 782 t 18 17 = false →
      (cell 782 t 19 14 = true ∨ cell 782 t 20 15 = true) ∧
      (cell 782 t 19 14 = true → cell 782 t 18 13 = false))
    (avoid : cell 782 t 19 14 = true → cell 782 t 19 16 = true →
      (cell 782 t 18 13).toNat + (cell 782 t 20 15).toNat + (cell 782 t 18 17).toNat ≤ 1) :
    (cell 782 (t+2) 18 15 = true ∨ cell 782 (t+2) 17 16 = true) ∧
    (cell 782 (t+2) 17 16 = false → cell 782 (t+2) 17 17 = true →
      (cell 782 t 19 16 = true ∧ cell 782 t 18 17 = true) ∨
      (cell 782 t 17 16 = false ∧ cell 782 t 17 17 = true ∧
       cell 782 t 19 16 = false ∧ cell 782 t 18 17 = false)) := by
  let A := cell 782 t 18 15
  let B := cell 782 t 17 16
  let s := cell 782 t 18 14
  let a := cell 782 t 19 15
  let b := cell 782 t 18 16
  let c := cell 782 t 17 17
  let x := cell 782 t 18 13
  let y := cell 782 t 19 14
  let z := cell 782 t 20 15
  let u := cell 782 t 19 16
  let v := cell 782 t 18 17
  have hS : cell 782 (t+1) 18 14 = stepBit s y (cell 782 t 17 14) A x := rfl
  have hP : cell 782 (t+1) 19 15 = stepBit a z A u y := rfl
  have hQ : cell 782 (t+1) 18 16 = stepBit b u B v A := rfl
  have hR : cell 782 (t+1) 17 17 =
      stepBit c v (cell 782 t 16 17) (cell 782 t 17 18) B := rfl
  rw [h31] at hS
  rw [cell_swap t 17 16, cell_swap t 18 17] at hR
  have hL : cell 782 (t+2) 18 15 = stepBit (cell 782 (t+1) 18 15)
      (cell 782 (t+1) 19 15) (cell 782 (t+1) 17 15)
      (cell 782 (t+1) 18 16) (cell 782 (t+1) 18 14) := rfl
  have hM : cell 782 (t+2) 17 16 = stepBit (cell 782 (t+1) 17 16)
      (cell 782 (t+1) 18 16) (cell 782 (t+1) 16 16)
      (cell 782 (t+1) 17 17) (cell 782 (t+1) 17 15) := rfl
  rw [paired t 18 15 (by omega), hP, h32, hQ, hS] at hL
  rw [paired t 17 16 (by omega), hQ, hdiag, hR, h32] at hM
  rw [hL, hM, paired (t+1) 17 17 (by omega), hR]
  exact pulseGate A B a c s b x y z u v guard repair avoid


theorem leftGate : ∀ c u v w : Bool,
    (c = false → u = false ∧ w = false) →
    stepBit c v (!c) w u = false →
    2 ≤ u.toNat + v.toNat + w.toNat ∨ (c = false ∧ v = true) := by decide +kernel

theorem protect : ∀ e u w : Bool,
    (e = true → u = false ∧ w = false) →
    stepBit true u false e false = true ∧ stepBit false w true true e = false := by
  decide +kernel

theorem doubleZero : ∀ u v : Bool, stepBit false u false v true = false ↔
    u = true ∨ v = true := by decide +kernel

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
      exact reflectY t x 1
    · congr 1; omega
  rw [h,k]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in


theorem fixed (h1 : H1) (h2 : H2) (h3 : H3) :
    (∀ t : ℕ, 22 ≤ t → cell 782 t 2 1 = true) ∧
    (∀ t : ℕ, 52 ≤ t → cell 782 t 17 15 = false) ∧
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
  let mask (x y : ℕ) := (1109509025091161504983161255776106728794635024189625089928314844298403771875323268181443707912625833145677305025529651161877199119909268212067953516263475184780465421337831314890043007434752 : ℕ).testBit (36*max x y + min x y)
  let col (x y : ℕ) := (368006394255147390611436601163094859483545363464375807217971836786234698804054001565476923323242097814504291855205260844218010334344617692909894614429855170770398097881145142320131639083008 : ℕ).testBit (36*max x y + min x y)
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
    (x=17 ∧ y=7 ∧ col x y=true) ∨ (x=7 ∧ y=17 ∧ col x y=true) ∨
    (x=17 ∧ y=9 ∧ col x y=false) ∨ (x=9 ∧ y=17 ∧ col x y=false) ∨
    (x=17 ∧ y=15 ∧ col x y=false) ∨ (x=15 ∧ y=17 ∧ col x y=false)
  have closed : sq (fun x y => decide (known x y ∨ check x y)) = true := by decide +kernel
  have init : sq (fun x y =>
      (grid 90 52).testBit (idx 90 x y) == col x y) = true := by decide +kernel
  have early (i j : ℤ) (b : Bool) (lo w : ℕ) (hi : 0 ≤ i ∧ i ≤ 34) (hj : 0 ≤ j ∧ j ≤ 34)
      (a : (List.range w).all (fun n =>
        (grid 90 (lo+n)).testBit (idx 90 i j) == b) = true)
      (t : ℕ) (l : lo ≤ t) (u : t < lo+w) (v : t < 52) : cell 782 t i j = b := by
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, t = lo+n := ⟨t-lo,by omega⟩
    rw [← exact_grid 90 (lo+n) i j (by omega) (by omega)]
    exact eq_of_beq (List.all_eq_true.mp a n (List.mem_range.mpr (by omega)))

  let Inside (t : ℕ) := ∀ x y : ℕ, x+y < 34 →
      mask x y = true → cell 782 t x y = col x y
  let Fit (t : ℕ) := Inside t ∧ ∀ k : ℕ, 2 ≤ k → k+14 ≤ t → cell 782 t k 0 = false
  have start : Fit 52 := by
    constructor
    · intro x y l q
      rw [← exact_grid 90 52 x y (by omega) (by omega)]
      exact eq_of_beq (scan _ init x y l q)
    · have z : (List.range 39).all (fun i =>
          decide (i < 2) || ((grid 90 52).testBit (idx 90 i 0) == false)) = true := by
        decide +kernel
      intro k lo hi
      have v := List.all_eq_true.mp z k (List.mem_range.mpr (by omega))
      rw [decide_eq_false (show ¬ k < 2 by omega), Bool.false_or] at v
      rw [← exact_grid 90 52 k 0 (by omega) (by omega)]
      exact eq_of_beq v
  have advance (t : ℕ) (ht : 52 ≤ t) (old : Fit t)

      (cond : t%2=1 → cell 782 t 17 8 = true →
          cell 782 t 18 7 = false ∧ cell 782 t 18 9 = false)
      (gb : cell 782 (t+1) 17 15 = false) :
      Fit (t+1) := by
    have ih : ∀ x y : ℕ, x+y < 34 → mask x y = true → cell 782 t x y = col x y := old.1
    have ax := grow t (by omega) old.2 (firstGapNext t (ih 2 1 (by decide) (by decide))
      (ih 2 0 (by decide) (by decide)) (ih 3 0 (by decide) (by decide)))
    have keep : cell 782 (t+1) 17 7 = true ∧ cell 782 (t+1) 17 9 = false := by
      have a : cell 782 t 17 7 = true := ih 17 7 (by decide) (by decide)
      have b : cell 782 t 17 9 = false := ih 17 9 (by decide) (by decide)
      by_cases ev : t%2=0
      · exact ⟨(paired t 17 7 (by omega)).trans a,(paired t 17 9 (by omega)).trans b⟩
      have g : cell 782 t 16 7 = false := ih 16 7 (by decide) (by decide)
      have h : cell 782 t 17 6 = false := ih 17 6 (by decide) (by decide)
      have k : cell 782 t 16 9 = true := ih 16 9 (by decide) (by decide)
      have l : cell 782 t 17 10 = true := ih 17 10 (by decide) (by decide)
      change stepBit (cell 782 t 17 7) (cell 782 t 18 7) (cell 782 t 16 7)
          (cell 782 t 17 8) (cell 782 t 17 6) = true ∧
        stepBit (cell 782 t 17 9) (cell 782 t 18 9) (cell 782 t 16 9)
          (cell 782 t 17 10) (cell 782 t 17 8) = false
      rw [a,b,g,h,k,l]
      exact protect _ _ _ (cond (by omega))
    refine ⟨?_,ax⟩
    intro x y l q
    have ca : known x y ∨ check x y := of_decide_eq_true (scan _ closed x y l q)
    rcases ca with k|c
    · rcases k with ⟨rfl,g,b⟩|⟨rfl,g,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|
          ⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩
      · exact (ax x g (by omega)).trans b.symm
      · exact (cell_swap _ y 0).trans ((ax y g (by omega)).trans b.symm)
      · exact keep.1.trans b.symm
      · exact (cell_swap _ 17 7).trans (keep.1.trans b.symm)
      · exact keep.2.trans b.symm
      · exact (cell_swap _ 17 9).trans (keep.2.trans b.symm)
      · exact gb.trans b.symm
      · exact (cell_swap _ 17 15).trans (gb.trans b.symm)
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


  have skip (t : ℕ) (ht : 52 ≤ t) (ev : t%2=0) (p : Fit t) : Fit (t+1) :=
    advance t ht p (by intro h; omega)
      ((paired t 17 15 (by omega)).trans (p.1 17 15 (by decide) (by decide)))
  let hold (t : ℕ) := ∀ n : ℕ, (∀ j : ℕ, j < n → cell 782 (t+2*j) 19 8 = true) →
      cell 782 (t+2*n) 18 7 = false ∧ cell 782 (t+2*n) 18 9 = false
  let relay (t : Nat) := ∀ n : Nat, (∀ j : Nat, j ≤ n →
      cell 782 (t+2*j) 19 16 = false ∧ cell 782 (t+2*j) 18 17 = false) →
      (cell 782 (t+2*n) 19 14 = true ∨ cell 782 (t+2*n) 20 15 = true) ∧
      (cell 782 (t+2*n) 19 14 = true → cell 782 (t+2*n) 18 13 = false)
  let live (t : ℕ) := Fit t ∧
    cell 782 t 17 8 = (!(cell 782 t 18 8)) ∧
    (cell 782 t 18 8 = false → hold t) ∧
    (cell 782 t 18 15 = true ∨ cell 782 t 17 16 = true) ∧
    (cell 782 t 17 16 = false → cell 782 t 17 17 = true →
        relay t)
  have oddStep (t : ℕ) (ht : 53 ≤ t) (odd : t%2=1) (p : live t) : Fit (t+1) ∧ live (t+2) := by
    obtain ⟨old,comp,rescue,guard,repair⟩ := p
    have cond (e : cell 782 t 18 8 = false) :
        cell 782 t 18 7 = false ∧ cell 782 t 18 9 = false :=
      rescue e 0 (by intro j h; omega)
    have right : cell 782 (t+1) 17 15 = false := by
      have k : cell 782 t 17 15 = false := old.1 17 15 (by decide) (by decide)
      have l : cell 782 t 16 15 = false := old.1 16 15 (by decide) (by decide)
      have m : cell 782 t 17 14 = true := old.1 17 14 (by decide) (by decide)
      change stepBit (cell 782 t 17 15) (cell 782 t 18 15)
        (cell 782 t 16 15) (cell 782 t 17 16) (cell 782 t 17 14) = false
      rw [k,l,m,doubleZero]
      exact guard
    have q := advance t (by omega) old (by
      intro _ h
      rw [comp] at h
      exact cond ((Bool.not_eq_true' _).mp h)) right
    have next := rightPulse t odd (old.1 17 14 (by decide) (by decide)) right
      (q.1 16 16 (by decide) (by decide)) guard
      (fun b c u v => repair b c 0 (fun j hj => by
        obtain rfl : j = 0 := by omega
        exact ⟨u,v⟩)) (h2 t ht odd)
    refine ⟨q,skip (t+1) (by omega) (by omega) q,?_,?_,next.1,?_⟩
    · have a : cell 782 (t+1) 16 8 = false := q.1 16 8 (by decide) (by decide)
      have b : cell 782 (t+1) 17 9 = false := q.1 17 9 (by decide) (by decide)
      have c : cell 782 (t+1) 17 7 = true := q.1 17 7 (by decide) (by decide)
      rw [paired (t+1) 18 8 (by omega)]
      change stepBit (cell 782 (t+1) 17 8) (cell 782 (t+1) 18 8) (cell 782 (t+1) 16 8)
        (cell 782 (t+1) 17 9) (cell 782 (t+1) 17 7) = _
      rw [a,b,c]
      cases cell 782 (t+1) 17 8 <;> cases cell 782 (t+1) 18 8 <;> decide
    · intro e
      rw [paired (t+1) 18 8 (by omega)] at e
      change stepBit (cell 782 t 18 8) (cell 782 t 19 8) (cell 782 t 17 8)
        (cell 782 t 18 9) (cell 782 t 18 7) = false at e
      rw [comp] at e
      rcases leftGate _ _ _ _ cond e with coll|⟨prev,v⟩
      · exact h1 t ht odd coll
      · intro n chain
        rw [show t+2+2*n=t+2*(n+1) by omega]
        apply rescue prev (n+1)
        intro j hj
        cases j with
        | zero => exact v
        | succ j =>
          rw [show t+2*(j+1)=t+2+2*j by omega]
          exact chain j (by omega)
    · intro a b
      rcases next.2 a b with ⟨u,v⟩|⟨d,e,u,v⟩
      · exact h3 t ht odd u v
      · intro n chain
        rw [show t+2+2*n=t+2*(n+1) by omega]
        apply repair d e (n+1)
        intro j hj
        cases j with
        | zero => exact ⟨u,v⟩
        | succ j =>
          rw [show t+2*(j+1)=t+2+2*j by omega]
          exact chain j (by omega)
  have runOdd (n : ℕ) : live (53+2*n) := by
    induction n with
    | zero =>
      have u : cell 782 53 18 8 = true := by
        rw [← exact_grid 90 53 18 8 (by omega) (by omega)]
        decide +kernel
      have v : cell 782 53 17 8 = false := by
        rw [← exact_grid 90 53 17 8 (by omega) (by omega)]
        decide +kernel
      have w : cell 782 53 17 16 = true := by
        rw [← exact_grid 90 53 17 16 (by omega) (by omega)]
        decide +kernel
      refine ⟨skip 52 (by decide) (by decide) start,?_,?_,Or.inr w,?_⟩
      · exact v.trans (congrArg Bool.not u.symm)
      · intro e; exact absurd (u.symm.trans e) (by decide)
      · intro e; exact absurd (w.symm.trans e) (by decide)
    | succ n ih =>
      rw [show 53+2*(n+1)=53+2*n+2 by omega]
      exact (oddStep _ (by omega) (by omega) ih).2
  have run (t : ℕ) (ht : 52 ≤ t) : Inside t := by
    obtain ⟨n,e⟩ : ∃ n : ℕ, t=52 ∨ t=53+2*n ∨ t=53+2*n+1 := ⟨(t-53)/2,by omega⟩
    rcases e with rfl|rfl|rfl
    · exact start.1
    · exact (runOdd n).1.1
    · exact (oddStep _ (by omega) (by omega) (runOdd n)).1.1
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    by_cases h : 52 ≤ t
    · exact run t h 2 1 (by decide) (by decide)
    · exact early 2 1 true 22 30 (by decide) (by decide) (by decide +kernel) t (by omega) (by omega) (by omega)


  · intro t ht
    exact run t ht 17 15 (by decide) (by decide)
  · intro t ht
    by_cases h : 52 ≤ t
    · exact run t h 17 6 (by decide) (by decide)
    · exact early 17 6 false 44 8 (by decide) (by decide) (by decide +kernel) t (by omega) (by omega) (by omega)
  · intro t ht _
    by_cases h : 52 ≤ t
    · exact run t h 4 3 (by decide) (by decide)
    · exact early 4 3 true 23 29 (by decide) (by decide) (by decide +kernel) t (by omega) (by omega) (by omega)


theorem density (s : ∀ t : ℕ, 22 ≤ t → cell 782 t 2 1 = true) :
    OMA.R_oeis_a284025_R2.H1 ∧ OMA.R_oeis_a284025_R2.H2 := by
  have lit (i : ℕ) : cell 782 (23+2*i) 2 1 = true := s _ (by omega)
  constructor
  · intro k N
    let n := k+N
    refine ⟨n,by omega,?_⟩
    have d := deficit n
    have z : (∑ i ∈ range n, if cell 782 (23+2*i) 2 1 = false then (1 : ℕ) else 0) = 0 := by
      simp [lit]
    rw [z, Nat.add_zero] at d
    have bound : (cell 782 (23+2*n) 1 0).toNat ≤ 1 := by
      cases cell 782 (23+2*n) 1 0 <;> decide
    have m := Nat.mul_le_mul_left k (show n ≤
        2*(∑ i ∈ range n, (cell 782 (23+2*i) 1 0).toNat)+1 by omega)
    rw [Nat.mul_add k _ 1, Nat.mul_one, ← Nat.mul_assoc k 2, Nat.mul_comm k 2] at m
    exact m.trans (Nat.add_le_add_left (show k ≤ n by omega) _)
  · rintro b ⟨i,e⟩
    rw [lit] at e
    subst b
    exact ⟨1,0,fun n _ => by simp [lit]⟩

theorem recurrence_and_series (a : H1) (b : H2) (c : H3) :
    type_of% @OMA.S_oeis_a284025.main := by
  obtain ⟨u,v⟩ := density (fixed a b c).1
  exact OMA.R_oeis_a284025_R2.main u v

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284025_R2.H1 :=
  fun a b c => (density (fixed a b c).1).1

end OMA.R_oeis_a284025_R2_H1_R2
