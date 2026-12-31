import OMAReductions.R_oeis_a284026_R3_H1_R1

-- Credit: @qtyan0721. AI-assisted.
-- Rule 782 by Robert Price. Conjecture of Chai Wah Wu, formalized by @clementtrecourt.
-- Source: https://oeis.org/A284026
-- The symmetry, support and paired-step arguments follow @V16-git,
-- @qu1r0ra and @thehalvo. Moving coordinates follow @sunrulin123.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f44d1c5bebd7c4b9658cf61f8d2b693066473796/reductions/oeis-a284026.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381503
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423439
-- The axis seed certificate uses the packing of @dchaplinsky and @drdedge
-- via #423238. The axis gap is related to the invariant in @erubboli's
-- A284025.R2. Here we obtain darkness by an interlacing train of pulses.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423238

/-!
From a spatial column to triangular return at the doubled scale.

On the ray x=4n it suffices to compare the two columns x=4n and x=6n,
reading the second one 2n ticks later. Only the annulus i in [n,2n)
is new. The old triangle already transports the smaller indices twice.
In coordinates (i,j) the edge j=0 is Pascal addition modulo two. The
axis j=i is handled here by propagating descents in the adjacent strip. The two remaining
tests treat the first three inner layers and the bulk separately.
The first hypothesis concerns the bulk. The column only supplies boundary data. Finite propagation fills the
whole half-plane to its right inside the moving triangle.
-/
namespace OMA.R_oeis_a284026_R3_H1_R1_H1_R1
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R3 (evolve)

def H1 : Prop :=
  ∀ k : ℕ, let n := 8*2^k
    ∀ i j : ℕ, 4 ≤ j → j < i → n ≤ i → i < 2*n →
      cell 782 (6*n+i+j) (6*n : ℕ) ((i : ℤ)-j) =
      cell 782 (4*n+i+j) (4*n : ℕ) ((i : ℤ)-j)

def H2 : Prop :=
  ∀ k : ℕ, let n := 8*2^k
    ∀ i j : ℕ, 1 ≤ j → j ≤ 3 → j < i → n ≤ i → i < 2*n →
      cell 782 (6*n+i+j) (6*n : ℕ) ((i : ℤ)-j) =
      cell 782 (4*n+i+j) (4*n : ℕ) ((i : ℤ)-j)

theorem negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
private lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

private lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [evolve, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t+1) i j = cell 782 t i j := by
  let F (c e w n s : Bool) := (782 : ℕ).testBit (c.toNat +
    2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have st (u : ℕ) (a b : ℤ) : cell 782 (u+1) a b = F (cell 782 u a b)
      (cell 782 u (a+1) b) (cell 782 u (a-1) b)
      (cell 782 u a (b+1)) (cell 782 u a (b-1)) := rfl
  have idem (c e w n s) : F (F c e w n s) e w n s = F c e w n s := by
    unfold F
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have iso (c) : F c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [st, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), iso]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [st (t + 1), he, hw, hn, hs, st t i j, idem]


namespace Pascal
private def val (t : Nat) (d y : Int) := cell 782 t ((t : Int)-d) y
private def F (c a z b e : Bool) := (782:Nat).testBit
  (c.toNat + 2 * (a.toNat+z.toNat+b.toNat+e.toNat))
private theorem evolve (t : Nat) (d y : Int) : val (t+1) d y =
    F (val t (d-1) y) (val t (d-2) y) (val t d y)
      (val t (d-1) (y+1)) (val t (d-1) (y-1)) := by
  unfold val F
  simp only [cell, show ((t+1:Nat):Int)-d=(t:Int)-(d-1) by omega,
    show (t:Int)-(d-1)+1=(t:Int)-(d-2) by omega, show (t:Int)-(d-1)-1=(t:Int)-d by omega]

private def edge (n : Nat) (d : Int) := val n d d

private theorem east (t : Nat) (x y : Int) (h : (t:Int)<x+y) : cell 782 t x y = false := by
  induction t generalizing x y with
  | zero =>
    by_cases hx : x=0
    · simp [cell,hx,show y≠0 by omega]
    · simp [cell,hx]
  | succ t ih =>
    simp only [cell,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega)]
    rfl

private theorem past (n : Nat) (i y : Int) (h : i < y) : val n i y = false :=
  east n _ _ (by omega)

private theorem rule (n : Nat) (d : Int) :
    edge (n+1) d = (edge n d ^^ edge n (d-1)) := by
  unfold edge
  rw [evolve,past n (d-1) d (by omega),past n (d-2) d (by omega),
    past n (d-1) (d+1) (by omega)]
  cases val n d d <;> cases val n (d-1) (d-1) <;> rfl

private theorem cancel4 : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  decide +kernel

private theorem stride (k n : Nat) (d : Int) :
    edge (n+2^k) d = (edge n d ^^ edge n (d-↑(2^k:Nat))) := by
  induction k generalizing n d with
  | zero =>
    simpa using rule n d
  | succ k ih =>
    rw [Nat.pow_succ,show n+2^k*2=n+2^k+2^k by omega,ih,ih n,ih n,
      show d-↑(2^k:Nat)-↑(2^k:Nat)=d-↑(2^k*2:Nat) by omega,cancel4]


theorem edge_shift (k i : Nat) (h : i < 2*(8*2^k)) :
    let n := 8*2^k
    cell 782 (6*n+i) (6*n : Nat) i = cell 782 (4*n+i) (4*n : Nat) i := by
  intro n
  have pow : 2^(k+4) = 2*n := by
    unfold n
    rw [Nat.pow_add]
    omega
  have e := stride (k+4) (4*n+i) i
  rw [pow] at e
  have z : edge (4*n+i) ((i:Int)-↑(2*n:Nat)) = false := by
    unfold edge val
    exact cell_outside _ _ _ (by omega)
  rw [z, Bool.xor_false] at e
  unfold edge val at e
  rw [show 4*n+i+2*n=6*n+i by omega,
    show ((6*n+i:Nat):Int)-i=↑(6*n:Nat) by omega,
    show ((4*n+i:Nat):Int)-i=↑(4*n:Nat) by omega] at e
  exact e
end Pascal

private def Slice (n : ℕ) : Prop :=
  ∀ u v : ℤ, (4*n : ℕ)-u+v.natAbs < (2*n : ℕ) →
    cell 782 (4*n+n) (u+n) v = cell 782 (4*n) u v

private theorem inner (n : ℕ) (r : Slice n) (t : ℕ) (ht : 4*n ≤ t) :
    ∀ u v : ℤ, (t:ℤ)-u+v.natAbs < (2*n:ℕ) →
      cell 782 (t+n) (u+n) v = cell 782 t u v := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : t=4*n
    · subst t
      exact r
    obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
    intro u v d
    have f := ih s (by omega) (by omega)
    rw [show s+1+n=s+n+1 by omega, evolve, evolve s,
      show u+n+1=u+1+n by omega,show u+n-1=u-1+n by omega,
      f u v (by omega),f (u+1) v (by omega),f (u-1) v (by omega),
      f u (v+1) (by omega),f u (v-1) (by omega)]

namespace AxisPulse

theorem evolve (t : Nat) (i j : Int) :
    cell 782 (t+1) i j = (782 : Nat).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
        (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

private theorem negLeft (i : Int) : -i + 1 = -(i - 1) := by omega
private theorem negRight (i : Int) : -i - 1 = -(i + 1) := by omega

private theorem cell_neg_i (t : Nat) (i j : Int) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private theorem cell_neg_j (t : Nat) (i j : Int) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private theorem cell_natAbs (t : Nat) (i j : Int) :
    cell 782 t i j = cell 782 t (i.natAbs : Int) (j.natAbs : Int) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv => lhs; rw [hi, hj]
  · conv => lhs; rw [hi, hj]
    exact cell_neg_j t _ _
  · conv => lhs; rw [hi, hj]
    exact cell_neg_i t _ _
  · conv => lhs; rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

private theorem cell_outside (t : Nat) (i j : Int) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [evolve, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl


private theorem paired (t : Nat) (i j : Int) (h : ((t : Int) - i - j) % 2 = 0) :
    cell 782 (t+1) i j = cell 782 t i j := by
  let F (c e w n s : Bool) := (782 : Nat).testBit (c.toNat +
    2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have st (u : Nat) (a b : Int) : cell 782 (u+1) a b = F (cell 782 u a b)
      (cell 782 u (a+1) b) (cell 782 u (a-1) b)
      (cell 782 u a (b+1)) (cell 782 u a (b-1)) := rfl
  have idem (c e w n s) : F (F c e w n s) e w n s = F c e w n s := by
    unfold F
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have iso (c) : F c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : Int) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [st, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), iso]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [st (t + 1), he, hw, hn, hs, st t i j, idem]


private def A (d t : Nat) := cell 782 t ((t:Int)-↑(2*d:Nat)) 0
private def B (d t : Nat) := cell 782 t ((t:Int)-↑(2*d:Nat)+1) 1
private def signal (t : Nat) := decide (t%8=0 ∨ t%8=2 ∨ t%8=4 ∨ t%8=5)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem seed :
    (∀ u v : Int, (32 : Int) - u + v.natAbs < 16 →
      cell 782 40 (u+8) v = cell 782 32 u v) ∧

    (∀ t : Nat, 32 ≤ t → t < 40 → A 7 t = false ∧ B 7 t = signal t) := by
  let gate (x a b c d : Nat) : Nat :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : Nat) :
      (gate x a b c d).testBit k = (782 : Nat).testBit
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

  let idx (n : Nat) (i j : Int) := (n+i).toNat + (n+j).toNat * (2*n+1)
  let grid (n : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
  have gz (n : Nat) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : Nat) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl
  have exact_grid (n t : Nat) (i j : Int)
      (hi : - (n : Int) + t ≤ i ∧ i + t ≤ n)
      (hj : - (n : Int) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n+i).toNat ≤ 2*n := by omega
      constructor
      · intro e
        have eq : (n+j).toNat = (n+(0:Int)).toNat := by
          rcases Nat.lt_trichotomy (n+j).toNat (n+(0:Int)).toNat with l|l|l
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
        rw [v, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have f : 2*n+1 + idx n i j = idx n i (j+1) := by
        unfold idx
        rw [w, Nat.add_mul, Nat.one_mul]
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

  have tri : ∀ i : Fin 33, ∀ j : Fin 17, 16+j.val < i.val →
      (grid 80 40).testBit (idx 80 (i.val+8) j.val) =
        (grid 80 32).testBit (idx 80 i.val j.val) := by decide +kernel

  have seq : ∀ k : Fin 40, 32 ≤ k.val →
      (grid 80 k.val).testBit (idx 80 ((k.val:Int)-14) 0) = false ∧
      (grid 80 k.val).testBit (idx 80 ((k.val:Int)-14+1) 1) = signal k.val := by decide +kernel
  constructor
  · intro u v h
    by_cases a : 32 < u.natAbs + v.natAbs
    · rw [cell_outside _ _ _ (by omega), cell_outside 32 _ _ a]
    have b := tri ⟨u.natAbs, by omega⟩ ⟨v.natAbs, by omega⟩ (by dsimp; omega)
    dsimp only at b
    rw [exact_grid _ _ _ _ (by omega) (by omega), exact_grid _ _ _ _ (by omega) (by omega)] at b
    rw [cell_natAbs, cell_natAbs 32, show ((u+8).natAbs : Int) = (u.natAbs : Int)+8 by omega]
    exact b

  · intro t ht hb
    have e := seq ⟨t,hb⟩ ht
    dsimp only at e
    rw [exact_grid _ _ _ _ (by omega) (by omega),exact_grid _ _ _ _ (by omega) (by omega)] at e
    exact e

private def F (c a z b e : Bool) : Bool :=
  (782:Nat).testBit (c.toNat + 2*(a.toNat+z.toNat+b.toNat+e.toNat))

private theorem axis (d t : Nat) : A (d+1) (t+1) =
    F (cell 782 t ((t:Int)-↑(2*d:Nat)-1) 0) (A d t) (A (d+1) t)
      (B (d+1) t) (B (d+1) t) := by
  unfold A B F
  rw [evolve,
    show ((t+1:Nat):Int)-↑(2*(d+1):Nat)=(t:Int)-↑(2*d:Nat)-1 by omega,
    show (t:Int)-↑(2*d:Nat)-1+1=(t:Int)-↑(2*d:Nat) by omega,
    show (t:Int)-↑(2*d:Nat)-1-1=(t:Int)-↑(2*(d+1):Nat) by omega,
    show (0:Int)-1= -1 by omega,cell_neg_j,
    show (t:Int)-↑(2*(d+1):Nat)+1=(t:Int)-↑(2*d:Nat)-1 by omega]
  rfl

private theorem side (d t : Nat) : B (d+1) (t+1) =
    F (cell 782 t ((t:Int)-↑(2*d:Nat)) 1) (B d t) (B (d+1) t)
      (cell 782 t ((t:Int)-↑(2*d:Nat)) 2) (A d t) := by
  unfold A B F
  rw [evolve,
    show ((t+1:Nat):Int)-↑(2*(d+1):Nat)+1=(t:Int)-↑(2*d:Nat) by omega,
    show (t:Int)-↑(2*(d+1):Nat)+1=(t:Int)-↑(2*d:Nat)-1 by omega]
  rfl

/-- A lit side at t forces the next diagonal dark. -/
private theorem darkNow (d t : Nat) (ha : A d t = false) (hb : B (d+1) t = true) :
    A (d+1) (t+1) = false := by
  rw [axis,ha,hb]
  exact (by decide +kernel : ∀ c z : Bool, F c false z true true = false) _ _

private theorem darkLater (d s : Nat) (ha : ∀ t : Nat, s ≤ t → A d t = false)
    (hb : B (d+1) s = true) : ∀ t : Nat, s+1 ≤ t → A (d+1) t = false := by
  intro t ht
  obtain ⟨k,rfl⟩ : ∃ k, t=s+k+1 := ⟨t-(s+1),by omega⟩
  clear ht
  induction k with
  | zero => exact darkNow d s (ha _ (by omega)) hb
  | succ k ih =>
    rw [show s+k.succ=s+k+1 by omega,axis,ha _ (by omega),ih,paired _ _ _ (by omega),
      show ((s+k+1:Nat):Int)-↑(2*d:Nat)-1=((s+k:Nat):Int)-↑(2*d:Nat) by omega]
    change F (A d (s+k)) _ _ _ _ = _
    rw [ha _ (by omega)]
    exact (by decide +kernel : ∀ b : Bool, F false false false b b = false) _

private def pulse (d s : Nat) : Prop :=
  B d s = true ∧ B d (s+1) = false ∧ (∀ t : Nat, s+1 ≤ t → A d t = false)

private theorem rise (d s : Nat) (h : pulse d s) (b : B (d+1) (s+1) = false) :
    B (d+1) (s+2) = true := by
  rw [show s+2=s+1+1 by omega,side,b,h.2.1,h.2.2 _ (by omega),paired _ _ _ (by omega),
    show ((s+1:Nat):Int)-↑(2*d:Nat)=(s:Int)-↑(2*d:Nat)+1 by omega]
  change F (B d s) _ _ _ _ = _
  rw [h.1]
  exact (by decide +kernel : ∀ b : Bool, F true false false b false = true) _

private theorem fall (d t : Nat) (ha : A d t = false) (hb : B d t = true)
    (hc : B (d+1) t = true) : B (d+1) (t+1) = false := by
  rw [side,ha,hb,hc]
  exact (by decide +kernel : ∀ c b : Bool, F c true true b false = false) _ _

private theorem crosses (f : Nat → Bool) (l r : Nat) (fl : f l = true) (fr : f r = false)
    (h : l < r) : ∃ s : Nat, l ≤ s ∧ s < r ∧ f s = true ∧ f (s+1) = false := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases e : f r with
    | true => exact ⟨r,by omega,by omega,e,fr⟩
    | false =>
      have p : l < r := by
        by_cases z : l=r
        · rw [z,e] at fl
          contradiction
        omega
      obtain ⟨s,u,v,w,x⟩ := ih e p
      exact ⟨s,u,by omega,w,x⟩

/-- Every two pulses induce a pulse in the next layer in the half-open interval. -/
private theorem between (d s t : Nat) (hs : pulse d s) (ht : pulse d t) (lt : s<t) :
    ∃ r : Nat, s<r ∧ r≤t ∧ pulse (d+1) r := by
  have gap : s+2 ≤ t := by
    by_cases z : t=s+1
    · have eq := ht.1
      rw [z,hs.2.1] at eq
      contradiction
    omega
  obtain ⟨l,lo,hi,fl⟩ : ∃ l : Nat, s<l ∧ l ≤ s+2 ∧ B (d+1) l = true := by
    cases e : B (d+1) (s+1) with
    | true => exact ⟨s+1,by omega,by omega,e⟩
    | false => exact ⟨s+2,by omega,by omega,rise _ _ hs e⟩
  obtain ⟨r,hi',lo',fr⟩ : ∃ r : Nat, r≤t+1 ∧ l<r ∧ B (d+1) r = false := by
    cases e : B (d+1) t with
    | true => exact ⟨t+1,by omega,by omega,fall d t (hs.2.2 _ (by omega)) ht.1 e⟩
    | false =>
      refine ⟨t,by omega,?_,e⟩
      by_cases z : l=t
      · rw [z,e] at fl
        contradiction
      omega
  obtain ⟨j,u,v,w,x⟩ := crosses (B (d+1)) l r fl fr lo'
  exact ⟨j,by omega,by omega,w,x,darkLater d j (fun t h => hs.2.2 _ (by omega)) w⟩

private theorem period (t : Nat) (ht : 32 ≤ t) :
    ∀ u v : Int, (t:Int)-u+v.natAbs < 16 →
      cell 782 (t+8) (u+8) v = cell 782 t u v := by
  obtain ⟨k,rfl⟩ : ∃ k, t=32+k := ⟨t-32,by omega⟩
  clear ht
  induction k with
  | zero => exact seed.1
  | succ k ih =>
    intro u v d
    rw [show 32+k.succ+8=32+k+8+1 by omega,show 32+k.succ=32+k+1 by omega,
      evolve,evolve (32+k),show u+8+1=u+1+8 by omega,show u+8-1=u-1+8 by omega]
    rw [ih u v (by omega),ih (u+1) v (by omega),ih (u-1) v (by omega),
      ih u (v+1) (by omega),ih u (v-1) (by omega)]

private theorem row7 (t : Nat) (ht : 32 ≤ t) : A 7 t = false ∧ B 7 t = signal t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases z : t < 40
    · exact seed.2 t ht z
    obtain ⟨s,rfl⟩ : ∃ s, t=s+8 := ⟨t-8,by omega⟩
    have eq := ih s (by omega) (by omega)
    unfold A B at eq ⊢
    have h : signal (s+8) = signal s := by
      unfold signal
      rw [show (s+8)%8=s%8 by omega]
    rw [show ((s+8:Nat):Int)-↑(2*7:Nat)=(s:Int)-↑(2*7:Nat)+8 by omega,
      show (s:Int)-↑(2*7:Nat)+8+1=(s:Int)-↑(2*7:Nat)+1+8 by omega,
      period s (by omega) _ _ (by omega), period s (by omega) _ _ (by omega),h]
    exact eq

private def Train (d : Nat) := ∃ f : Nat → Nat,
  ∀ k : Nat, pulse d (f k) ∧ f k < f (k+1) ∧ f k ≤ 3*d+11+3*k

private theorem base : Train 7 := by
  let f := fun k : Nat => 32+(8*k)/3
  refine ⟨f,?_⟩
  intro k
  have x : 32 ≤ f k := by unfold f; omega
  have pos : f k % 8 = 0 ∨ f k % 8 = 2 ∨ f k % 8 = 5 := by
    unfold f
    have p : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases p with p|p|p <;> omega
  refine ⟨⟨?_,?_,fun t ht => (row7 t (by omega)).1⟩,?_,?_⟩
  · rw [(row7 _ x).2]
    unfold signal
    exact decide_eq_true (by omega)
  · rw [(row7 _ (by omega)).2]
    unfold signal
    exact decide_eq_false (by omega)
  · unfold f
    omega
  · unfold f
    omega

private theorem nextTrain (d : Nat) (h : Train d) : Train (d+1) := by
  obtain ⟨f,hf⟩ := h
  have ex (k : Nat) := between d (f k) (f (k+1)) (hf k).1 (hf (k+1)).1 (hf k).2.1
  let g := fun k => Classical.choose (ex k)
  have h (k : Nat) : f k < g k ∧ g k ≤ f (k+1) ∧ pulse (d+1) (g k) :=
    Classical.choose_spec (ex k)
  refine ⟨g,?_⟩
  intro k
  have a := (h k).2.1
  have b := (h (k+1)).1
  have c := (hf (k+1)).2.2
  exact ⟨(h k).2.2,by omega,by omega⟩

/-- Starting from depth 14 the axis goes dark by a linear time in the moving layer. -/
theorem axisDark : ∀ d : Nat, 7 ≤ d → ∀ t : Nat, 3*d+12 ≤ t →
    cell 782 t ((t:Int)-↑(2*d:Nat)) 0 = false := by
  intro d hd
  have h : Train d := by
    obtain ⟨k,rfl⟩ : ∃ k, d=7+k := ⟨d-7,by omega⟩
    clear hd
    induction k with
    | zero => exact base
    | succ k ih => exact nextTrain _ ih
  obtain ⟨f,hf⟩ := h
  intro t ht
  have bound := (hf 0).2.2
  exact (hf 0).1.2.2 t (by omega)

end AxisPulse

private theorem band (c : H1) (b : H2) (k : ℕ) :
    let n := 8*2^k
    ∀ i j : ℕ, j ≤ i → n ≤ i → i < 2*n →
      cell 782 (6*n+i+j) (6*n : ℕ) ((i:ℤ)-j) =
      cell 782 (4*n+i+j) (4*n : ℕ) ((i:ℤ)-j) := by
  intro n i j le low high
  by_cases z : j = 0
  · subst j
    rw [show (i:ℤ)-↑(0:ℕ)=(i:ℤ) by omega]
    exact Pascal.edge_shift k i high
  by_cases d : j = i
  · subst j
    have hn : 8 ≤ n := by
      have h : 0 < 2^k := Nat.pow_pos (by decide)
      unfold n
      omega
    have l := AxisPulse.axisDark i (by omega) (6*n+i+i) (by omega)
    have m := AxisPulse.axisDark i (by omega) (4*n+i+i) (by omega)
    rw [show ((6*n+i+i:ℕ):ℤ)-↑(2*i:ℕ)=↑(6*n:ℕ) by omega] at l
    rw [show ((4*n+i+i:ℕ):ℤ)-↑(2*i:ℕ)=↑(4*n:ℕ) by omega] at m
    rw [show (i:ℤ)-i=0 by omega,l,m]
  by_cases thin : j ≤ 3
  · exact b k i j (by omega) thin (by omega) low high
  exact c k i j (by omega) (by omega) low high

private theorem column (c : H1) (b : H2) (k : ℕ) :
    let n := 8*2^k
    ∀ t : ℕ, ∀ v : ℤ, (2*n : ℕ) ≤ (t:ℤ)-↑(4*n:ℕ)+v.natAbs →
      (t:ℤ)-↑(4*n:ℕ)+v.natAbs < (4*n:ℕ) →
      cell 782 (t+2*n) (6*n : ℕ) v = cell 782 t (4*n : ℕ) v := by
  intro n t v lo hi
  by_cases outside : t < 4*n+v.natAbs
  · rw [cell_outside _ _ _ (by omega),cell_outside t _ _ (by omega)]
  have active (s : ℕ) (out : 4*n+v.natAbs ≤ s)
      (hl : 6*n ≤ s+v.natAbs) (hr : s+v.natAbs < 8*n)
      (par : (s+v.natAbs)%2 = 0) :
      cell 782 (s+2*n) (6*n:ℕ) v.natAbs = cell 782 s (4*n:ℕ) v.natAbs := by
    let i := (s+v.natAbs-4*n)/2
    let j := i-v.natAbs
    have f := band c b k i j (by unfold j; omega) (by change n ≤ i; unfold i; omega)
      (by change i < 2*n; unfold i; omega)
    change cell 782 (6*n+i+j) (6*n:ℕ) ((i:ℤ)-j) = cell 782 (4*n+i+j) (4*n:ℕ) ((i:ℤ)-j) at f
    have ei : 2*i=s+v.natAbs-4*n := by unfold i; omega
    have ej : j = i-v.natAbs := rfl
    rw [show 6*n+i+j=s+2*n by omega,show 4*n+i+j=s by omega,
        show (i:ℤ)-j=(v.natAbs:ℤ) by omega] at f
    exact f
  have pos : cell 782 (t+2*n) (6*n:ℕ) v.natAbs = cell 782 t (4*n:ℕ) v.natAbs := by
    by_cases e : (t+v.natAbs)%2=0
    · exact active t (by omega) (by omega) (by omega) e
    obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
    rw [show s+1+2*n=s+2*n+1 by omega,
      paired (s+2*n) _ _ (by omega),paired s _ _ (by omega)]
    exact active s (by omega) (by omega) (by omega) (by omega)
  rcases Int.natAbs_eq v with e|e
  · rw [← e] at pos
    exact pos
  · have l := cell_neg_j (t+2*n) (6*n:ℕ) v.natAbs
    have m := cell_neg_j t (4*n:ℕ) v.natAbs
    rw [← l,← m,← e] at pos
    exact pos

private theorem double (c : H1) (b : H2) (k : ℕ) :
    let n := 8*2^k
    Slice n → Slice (2*n) := by
  intro n r
  have half (t : ℕ) : ∀ u v : ℤ, (4*n:ℕ) ≤ u → (t:ℤ)-u+v.natAbs < (4*n:ℕ) →
      cell 782 (t+2*n) (u+↑(2*n:ℕ)) v = cell 782 t u v := by
    induction t with
    | zero =>
      intro u v l d
      have hn : 8 ≤ n := by
        have h : 0 < 2^k := Nat.pow_pos (by decide)
        unfold n
        omega
      rw [cell_outside _ _ _ (by omega),cell_outside 0 _ _ (by omega)]
    | succ t ih =>
      intro u v l d
      by_cases e : (t+1:ℕ) < u.natAbs+v.natAbs
      · rw [cell_outside _ _ _ (by omega),cell_outside (t+1) _ _ e]
      by_cases atEdge : u = ↑(4*n:ℕ)
      · subst u
        by_cases inside : ((t+1:ℕ):ℤ)-↑(4*n:ℕ)+v.natAbs < (2*n:ℕ)
        · have f := inner n r (t+1) (by omega) _ _ inside
          have g := inner n r (t+1+n) (by omega) (↑(4*n:ℕ)+n) v (by omega)
          rw [show t+1+2*n=t+1+n+n by omega,
            show (↑(4*n:ℕ):ℤ)+↑(2*n:ℕ)=↑(4*n:ℕ)+n+n by omega,g,f]
        rw [show (↑(4*n:ℕ):ℤ)+↑(2*n:ℕ)=↑(6*n:ℕ) by omega]
        exact column c b k (t+1) v (by change ((2*n:ℕ):ℤ) ≤ ((t+1:ℕ):ℤ)-↑(4*n:ℕ)+v.natAbs; omega) d
      rw [show t+1+2*n=t+2*n+1 by omega,evolve,evolve t,
        show u+↑(2*n:ℕ)+1=u+1+↑(2*n:ℕ) by omega,
        show u+↑(2*n:ℕ)-1=u-1+↑(2*n:ℕ) by omega,
        ih u v (by omega) (by omega),ih (u+1) v (by omega) (by omega),
        ih (u-1) v (by omega) (by omega),ih u (v+1) (by omega) (by omega),
        ih u (v-1) (by omega) (by omega)]
  intro u v d
  exact half _ u v (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a284026_R3_H1_R1.H1 := by
  intro c b k r
  have e := double c b k r
  rwa [show 8*2^(k+1)=2*(8*2^k) by rw [Nat.pow_succ]; omega]

end OMA.R_oeis_a284026_R3_H1_R1_H1_R1
