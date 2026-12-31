import OMAReductions.R_oeis_a284026_R3

-- Credit: @qtyan0721. AI-assisted.
-- Rule 782 by Robert Price, conjecture by Chai Wah Wu, formalized by @clementtrecourt.
-- Source: https://oeis.org/A284026
-- Parent tip criterion, symmetry and support by @V16-git via @qu1r0ra and @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c781db4a23f84cb94a66ea51fe66d787841f974b/reductions/oeis-a284026.R3.lean
-- The rewind argument and star windows are adapted from @ipt01titus.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/302948
-- Moving fronts by @sunrulin123, horizontal transport via @cubeysoft.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393409
-- The finite seed uses the packing of @dchaplinsky and @drdedge via #423238.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423238

/-!
Two tests on a family of finite regions imply *both* parent hypotheses.
The first concerns doubling a single-slice return in a moving triangle.
The second tests stars in a sector of linear width, using only times
linear in the row. Neither test quantifies over arbitrary future times
at a fixed site. Both tests over unbounded scales remain open.

A triangle follows the right edge. For a point (u,v) at time t the
quantity t-u+|v| never increases along any backward dependency step.
Consequently matching one slice at lag n suffices for the whole moving
triangle forever. For row y use the first dyadic n at least 6*y+42.
A column at x >= 5*n translates back by n, including the full star,
the whole test interval and the candidate return interval. The linear
start x+6*y+65 avoids any switching between two time formulas.
-/
namespace OMA.R_oeis_a284026_R3_H1_R1

open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R3 (evolve)

def H1 : Prop :=
  let R := fun n : ℕ => ∀ u v : ℤ, (4*n : ℕ) - u + v.natAbs < (2*n : ℕ) →
    cell 782 (4*n+n) (u+n) v = cell 782 (4*n) u v
  ∀ k : ℕ, R (8*2^k) → R (8*2^(k+1))

def H2 : Prop :=
  ∀ x y : ℕ, y ≤ x → x < 60*y+420 →
    ∃ p : ℕ, 0 < p ∧ p ≤ 2*y+4 ∧
      ∀ t : ℕ, x+6*y+65 ≤ t → t ≤ x+8*y+76 →
        ∀ u v : ℤ, (u-x).natAbs + (v-y).natAbs ≤ 1 →
          cell 782 (t+p) u v = cell 782 t u v

theorem negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
private lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

private lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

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


set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem seed :
    (∀ u v : ℤ, (32 : ℤ) - u + v.natAbs < 16 →
      cell 782 40 (u+8) v = cell 782 32 u v) ∧
    (∀ t : ℕ, 44 ≤ t → t < 145 →
      cell 782 t 17 6 = false ∧ cell 782 t 19 4 = false ∧
      cell 782 t 21 5 = false ∧ cell 782 t 20 6 = false ∧
      cell 782 t 19 7 = false ∧ cell 782 t 18 6 = false) := by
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

  have tri : ∀ i : Fin 33, ∀ j : Fin 17, 16+j.val < i.val →
      (grid 80 40).testBit (idx 80 (i.val+8) j.val) =
        (grid 80 32).testBit (idx 80 i.val j.val) := by decide +kernel
  have dark : ∀ k : Fin 145, 44 ≤ k.val →
      (grid 166 k.val).testBit (idx 166 17 6) = false ∧
      (grid 166 k.val).testBit (idx 166 19 4) = false ∧
      (grid 166 k.val).testBit (idx 166 21 5) = false ∧
      (grid 166 k.val).testBit (idx 166 20 6) = false ∧
      (grid 166 k.val).testBit (idx 166 19 7) = false ∧
      (grid 166 k.val).testBit (idx 166 18 6) = false := by decide +kernel
  constructor
  · intro u v h
    by_cases a : 32 < u.natAbs + v.natAbs
    · rw [cell_outside _ _ _ (by omega), cell_outside 32 _ _ a]
    have b := tri ⟨u.natAbs, by omega⟩ ⟨v.natAbs, by omega⟩ (by dsimp; omega)
    dsimp only at b
    rw [exact_grid _ _ _ _ (by omega) (by omega), exact_grid _ _ _ _ (by omega) (by omega)] at b
    rw [cell_natAbs, cell_natAbs 32, show ((u+8).natAbs : ℤ) = (u.natAbs : ℤ)+8 by omega]
    exact b
  · intro t ht hb
    have e := dark ⟨t,hb⟩ ht
    dsimp only at e
    simp only [exact_grid 166 t 17 6 (by omega) (by omega),
      exact_grid 166 t 19 4 (by omega) (by omega), exact_grid 166 t 21 5 (by omega) (by omega),
      exact_grid 166 t 20 6 (by omega) (by omega), exact_grid 166 t 19 7 (by omega) (by omega),
      exact_grid 166 t 18 6 (by omega) (by omega)] at e
    exact e

theorem advancing (h : H1) (k : ℕ) :
    let n := 8*2^k
    ∀ t : ℕ, 4*n ≤ t → ∀ u v : ℤ, (t : ℤ)-u+v.natAbs < (2*n : ℕ) →
      cell 782 (t+n) (u+n) v = cell 782 t u v := by
  have start (l : ℕ) : ∀ u v : ℤ, (4*(8*2^l) : ℕ)-u+v.natAbs < (2*(8*2^l) : ℕ) →
      cell 782 (4*(8*2^l)+8*2^l) (u+↑(8*2^l : ℕ)) v = cell 782 (4*(8*2^l)) u v := by
    induction l with
    | zero => exact seed.1
    | succ l ih => exact h l ih
  intro n t ht
  induction t, ht using Nat.le_induction with
  | base => exact start k
  | succ t ht ih =>
    intro u v d
    change cell 782 (t+1+n) (u+n) v = _
    rw [show t+1+n=t+n+1 by omega, evolve, evolve t,
      show u+n+1=u+1+n by omega, show u+n-1=u-1+n by omega]
    change ∀ a b : ℤ, (t : ℤ)-a+b.natAbs < (2*n : ℕ) →
      cell 782 (t+n) (a+n) b = cell 782 t a b at ih
    change ((t+1 : ℕ) : ℤ)-u+v.natAbs < (2*n : ℕ) at d
    rw [ih u v (by omega), ih (u+1) v (by omega), ih (u-1) v (by omega),
      ih u (v+1) (by omega), ih u (v-1) (by omega)]

theorem scale (m : ℕ) (hm : 8 ≤ m) : ∃ k : ℕ, m ≤ 8*2^k ∧ 8*2^k ≤ 2*m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨0,by decide,by decide⟩
  | succ m hm ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases a : m < 8*2^k
    · exact ⟨k,by omega,by omega⟩
    exact ⟨k+1, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega⟩

theorem sector (h : H1) (w : H2) (y x : ℕ) (le : y ≤ x) :
    ∃ p : ℕ, 0 < p ∧ p ≤ 2*y+4 ∧
      ∀ t : ℕ, x+6*y+65 ≤ t → t ≤ x+8*y+76 →
        ∀ u v : ℤ, (u-x).natAbs + (v-y).natAbs ≤ 1 →
          cell 782 (t+p) u v = cell 782 t u v := by
  obtain ⟨k,lo,hi⟩ := scale (6*y+42) (by omega)
  let n := 8*2^k
  change 6*y+42 ≤ n at lo
  change n ≤ 2*(6*y+42) at hi
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x < 60*y+420
    · exact w x y le small
    have far : 5*n ≤ x := by omega
    obtain ⟨p,hp,bp,per⟩ := ih (x-n) (by omega) (by omega)
    refine ⟨p,hp,bp,?_⟩
    intro t lt gt u v dist
    have move (s : ℕ) (hs : t ≤ s) (hs' : s ≤ t+p) :
        cell 782 s u v = cell 782 (s-n) (u-n) v := by
      have z := advancing h k (s-n) (by change 4*n ≤ s-n; omega)
        (u-n) v (by change ((s-n : ℕ) : ℤ)-(u-n)+v.natAbs < (2*n : ℕ); omega)
      change cell 782 (s-n+n) (u-n+n) v = _ at z
      rw [show s-n+n=s by omega, show u-n+n=u by omega] at z
      exact z
    rw [move (t+p) (by omega) (by omega), move t (by omega) (by omega),
      show t+p-n=t-n+p by omega]
    exact per (t-n) (by omega) (by omega) (u-n) v (by omega)

theorem windows (h : H1) (w : H2) (i j : ℤ) :
    let m := min i.natAbs j.natAbs
    let a := i.natAbs + j.natAbs + 5*m + 65
    ∃ p : ℕ, 0 < p ∧ p ≤ 2*m+4 ∧
      ∀ t : ℕ, a ≤ t → t ≤ a+2*m+11 → ∀ u v : ℤ,
        (u-i).natAbs + (v-j).natAbs ≤ 1 → cell 782 (t+p) u v = cell 782 t u v := by
  dsimp only
  by_cases e : j.natAbs ≤ i.natAbs
  · obtain ⟨p,hp,bp,per⟩ := sector h w _ _ e
    refine ⟨p,hp,by omega,?_⟩
    intro t lo hi u v d
    rw [cell_natAbs, cell_natAbs t]
    exact per t (by omega) (by omega) _ _ (by omega)
  obtain ⟨p,hp,bp,per⟩ := sector h w i.natAbs j.natAbs (by omega)
  refine ⟨p,hp,by omega,?_⟩
  intro t lo hi u v d
  rw [cell_natAbs, cell_natAbs t, cell_swap (t+p), cell_swap t]
  exact per t (by omega) (by omega) _ _ (by omega)

-- A neighbour of period q supplies its values past the checked window.
-- Rewind both ends by q until the two times have a recorded comparison.
lemma rewind (f : ℕ → Bool) (p q a b d s : ℕ) (hq : 0 < q)
    (ha : a ≤ s) (hab : a + q ≤ b+1) (hd : d+q ≤ b+1)
    (base : ∀ t, a ≤ t → t ≤ b → f (t+p) = f t)
    (past : ∀ t, d ≤ t → t+q ≤ s+p → f (t+q) = f t) :
    f (s+p) = f s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hb : s ≤ b
    · exact base s ha hb
    have left := past (s-q) (by omega) (by omega)
    have right := past (s-q+p) (by omega) (by omega)
    rw [show s-q+q=s by omega] at left
    rw [show s-q+p+q=s+p by omega] at right
    rw [right, left]
    exact ih (s-q) (by omega) (by omega) (fun t ht ht' => past t ht (by omega))

/-- Compare times in order of the later endpoint. Even when neighbouring
periods differ, both comparisons needed for a rewind are strictly earlier. -/
lemma propagate (p start : ℤ → ℤ → ℕ)
    (pos : ∀ i j, 0 < p i j)
    (size : ∀ i j, p i j ≤ 2 * min i.natAbs j.natAbs + 4)
    (slow : ∀ i j u v : ℤ, (u-i).natAbs + (v-j).natAbs ≤ 1 → start u v ≤ start i j + 6)
    (win : ∀ i j : ℤ, ∀ t : ℕ, start i j ≤ t →
      t ≤ start i j + 2 * min i.natAbs j.natAbs + 11 →
      ∀ u v : ℤ, (u-i).natAbs + (v-j).natAbs ≤ 1 →
        cell 782 (t+p i j) u v = cell 782 t u v)
    (n : ℕ) (i j : ℤ) (t : ℕ) (hn : t+p i j = n)
    (ht : start i j ≤ t) :
    cell 782 (t+p i j) i j = cell 782 t i j := by
  induction n using Nat.strong_induction_on generalizing i j t with
  | h n ih =>
    let a := start i j
    let b := a + 2 * min i.natAbs j.natAbs + 11
    by_cases hb : t ≤ b
    · exact win i j t ht hb i j (by simp)
    obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
    have near (u v : ℤ) (huv : (u-i).natAbs + (v-j).natAbs ≤ 1) :
        cell 782 (s+p i j) u v = cell 782 s u v := by
      have close := slow i j u v huv
      have height : min u.natAbs v.natAbs ≤ min i.natAbs j.natAbs + 1 := by omega
      have lim := size u v
      apply rewind (fun k => cell 782 k u v) (p i j) (p u v) a b
        (start u v) s (pos u v) (by omega) (by omega) (by omega)
      · exact fun k l r => win i j k l r u v huv
      · intro k hk hk'
        exact ih (k+p u v) (by omega) u v k rfl hk
    rw [show s+1+p i j = s+p i j+1 by omega, evolve, evolve s i j,
      near i j (by simp), near (i+1) j (by omega), near (i-1) j (by omega),
      near i (j+1) (by omega), near i (j-1) (by omega)]


theorem period (h : H1) (w : H2) (i j : ℤ) :
    let m := min i.natAbs j.natAbs
    ∃ q : ℕ, 0 < q ∧ q ≤ 2*m+4 ∧
      ∀ t : ℕ, i.natAbs+j.natAbs+5*m+65 ≤ t → cell 782 (t+q) i j = cell 782 t i j := by
  choose p pos size win using windows h w
  let start (u v : ℤ) := u.natAbs+v.natAbs+5*min u.natAbs v.natAbs+65
  have slow (a b u v : ℤ) (d : (u-a).natAbs+(v-b).natAbs ≤ 1) :
      start u v ≤ start a b + 6 := by
    have s : u.natAbs+v.natAbs ≤ a.natAbs+b.natAbs+1 := by omega
    have e : min u.natAbs v.natAbs ≤ min a.natAbs b.natAbs+1 := by omega
    unfold start
    omega
  refine ⟨p i j,pos i j,size i j,?_⟩
  intro t ht
  exact propagate p start pos size slow win (t+p i j) i j t rfl ht

theorem forever (h : H1) (w : H2) (i j : ℤ)
    (bd : i.natAbs+j.natAbs+7*min i.natAbs j.natAbs+69 ≤ 145)
    (base : ∀ t : ℕ, 44 ≤ t → t < 145 → cell 782 t i j = false)
    (t : ℕ) (ht : 44 ≤ t) : cell 782 t i j = false := by
  obtain ⟨q,pos,lim,per⟩ := period h w i j
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases b : t < 145
    · exact base t ht b
    have e := per (t-q) (by omega)
    rw [show t-q+q=t by omega] at e
    exact e.trans (ih (t-q) (by omega) (by omega))

theorem dark (h : H1) (w : H2) (t : ℕ) (ht : 44 ≤ t) :
    cell 782 t 17 6 = false ∧ cell 782 t 19 4 = false ∧
    cell 782 t 21 5 = false ∧ cell 782 t 20 6 = false ∧
    cell 782 t 19 7 = false ∧ cell 782 t 18 6 = false := by
  exact ⟨forever h w _ _ (by decide) (fun s l b => (seed.2 s l b).1) t ht,
    forever h w _ _ (by decide) (fun s l b => (seed.2 s l b).2.1) t ht,
    forever h w _ _ (by decide) (fun s l b => (seed.2 s l b).2.2.1) t ht,
    forever h w _ _ (by decide) (fun s l b => (seed.2 s l b).2.2.2.1) t ht,
    forever h w _ _ (by decide) (fun s l b => (seed.2 s l b).2.2.2.2.1) t ht,
    forever h w _ _ (by decide) (fun s l b => (seed.2 s l b).2.2.2.2.2) t ht⟩

theorem both (h : H1) (w : H2) :
    OMA.R_oeis_a284026_R3.H1 ∧ OMA.R_oeis_a284026_R3.H2 := by
  constructor
  · intro t ht _
    exact Or.inl (dark h w t (by omega)).2.2.1
  · intro t ht _
    obtain ⟨_,_,_,a,b,c⟩ := dark h w t (by omega)
    rw [a,b,c]
    decide

theorem recurrence_and_series (h : H1) (w : H2) :
    type_of% @OMA.S_oeis_a284026.main :=
  OMA.R_oeis_a284026_R3.main (both h w).1 (both h w).2

theorem main : H1 → H2 → OMA.R_oeis_a284026_R3.H1 := fun h w => (both h w).1

end OMA.R_oeis_a284026_R3_H1_R1
