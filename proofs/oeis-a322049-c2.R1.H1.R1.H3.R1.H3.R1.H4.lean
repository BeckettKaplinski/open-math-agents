import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A319018 and https://oeis.org/A322049
-- Uses birth_iff and x_bound from @Valdemar1703 and the calibration
-- statement by @Zihanbubu. The shift encoding is proved below.

namespace KnightBits
open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner

def moves : List (ℤ × ℤ) :=
  [(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]

def addr (z : ℤ × ℤ) : ℕ := (196864 + z.1 + 768*z.2).toNat

def shift (w : ℕ) (d : ℤ × ℤ) : ℕ :=
  let v := d.1+768*d.2
  if 0 ≤ v then w >>> v.toNat else w <<< (-v).toNat

/-- The first bit set records at least one live neighbor, the second
records at least two. Their exclusive or therefore records exactly one. -/
def tally : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | x::xs => let r := tally xs
             (x ||| r.1, r.2 ||| (x &&& r.1))

def step (w : ℕ) : ℕ :=
  let r := tally (moves.map (shift w))
  w ||| (r.1 ^^^ r.2)

def board : ℕ → ℕ
  | 0 => 2^196864
  | n+1 => step (board n)

def fresh (m : ℕ) : ℕ :=
  if m = 1 then board 0 else board (m-1) ^^^ board (m-2)

def rowbits (m : ℕ) (z : ℤ × ℤ) : ℕ := (fresh m >>> addr z) % 2^64

def test (m : ℕ) : Prop :=
  ∀ a : Fin 255, let y := (a.val : ℤ)
    (m:ℤ) ≤ y →
    let h := rowbits (2*m) (y,y)
    let l := rowbits m (y-2*(m:ℤ),y-(m:ℤ))
    ∀ b : Fin 64, b.val < m → h.testBit b.val = true →
      let x := y + b.val
      (0 ≤ x-2*(m:ℤ) ∧ l.testBit b.val = true) ∨
      (3*(m:ℤ)-x,3*(m:ℤ)-y) ∈ ({(4,5),(3,4),(2,3)} : Finset (ℤ × ℤ))

theorem tally_spec (i : ℕ) (l : List ℕ) :
    let c := l.countP (fun x => x.testBit i)
    ((tally l).1.testBit i = true ↔ 1 ≤ c) ∧
      ((tally l).2.testBit i = true ↔ 2 ≤ c) := by
  induction l with
  | nil => simp [tally]
  | cons x xs ih =>
    dsimp only at ih ⊢
    simp only [tally,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      ih.1,ih.2,List.countP_cons]
    generalize xs.countP (fun x => x.testBit i) = c at *
    cases x.testBit i <;> simp
    omega

theorem exact_one (i : ℕ) (l : List ℕ) :
    ((tally l).1 ^^^ (tally l).2).testBit i = true ↔
      l.countP (fun x => x.testBit i) = 1 := by
  have h := tally_spec i l
  dsimp only at h
  generalize l.countP (fun x => x.testBit i) = c at *
  rw [Nat.testBit_xor]
  cases e : (tally l).1.testBit i <;> cases f : (tally l).2.testBit i <;>
    simp only [e,f] at h <;> simp at h ⊢ <;> omega

theorem shifted (w : ℕ) (z d : ℤ × ℤ)
    (ok : 0 ≤ 196864 + z.1 + 768*z.2)
    (ok' : 0 ≤ 196864 + (z+d).1 + 768*(z+d).2) :
    (shift w d).testBit (addr z) = w.testBit (addr (z+d)) := by
  simp only [Prod.fst_add,Prod.snd_add] at ok'
  simp only [shift,addr,Prod.fst_add,Prod.snd_add]
  split
  · rw [Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
    congr 1
    omega

theorem neighbors (n : ℕ) (z : ℤ × ℤ) :
    moves.countP (fun d => decide (z+d ∈ gen n)) =
      ((nbrs z).filter fun c => c ∈ gen n).card := by
  let L := moves.map (fun d => z+d)
  have nod : L.Nodup := List.Nodup.map (fun _ _ h => add_left_cancel h)
    (show moves.Nodup by decide)
  have eq : L.toFinset = nbrs z := by
    have em : moves.toFinset = knight := by decide
    ext c
    simp only [L,List.mem_toFinset,List.mem_map,nbrs,← em,Finset.mem_image]
  have a : moves.countP (fun d => decide (z+d ∈ gen n)) =
      L.countP (fun c => decide (c ∈ gen n)) := by unfold L;rw [List.countP_map];rfl
  rw [a,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nod.filter _),
    List.toFinset_filter,eq]
  simp only [decide_eq_true_eq]

/-- The margin loses two units per generation. This prevents any
wraparound between rows from affecting a bit used in the proof. -/
def safe (n : ℕ) (z : ℤ × ℤ) : Prop :=
  -256 + 2*(n:ℤ) ≤ z.1 ∧ z.1 ≤ 510-2*(n:ℤ) ∧
  -256 + 2*(n:ℤ) ≤ z.2 ∧ z.2 ≤ 510-2*(n:ℤ)

theorem inward {n : ℕ} {z : ℤ × ℤ} (hz : safe (n+1) z) : safe n z := by
  unfold safe at *
  omega

theorem safe_move {n : ℕ} {z d : ℤ × ℤ} (hz : safe (n+1) z) (hd : d ∈ moves) :
    safe n (z+d) := by
  have bounds : ∀ v ∈ moves, -2 ≤ v.1 ∧ v.1 ≤ 2 ∧ -2 ≤ v.2 ∧ v.2 ≤ 2 := by decide
  have h := bounds d hd
  unfold safe at *
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem nonneg {n : ℕ} {z : ℤ × ℤ} (hz : safe n z) :
    0 ≤ 196864 + z.1 + 768*z.2 := by
  unfold safe at hz
  omega

theorem live (n : ℕ) (z : ℤ × ℤ) (hz : safe n z) :
    (board n).testBit (addr z) = true ↔ z ∈ gen n := by
  induction n generalizing z with
  | zero =>
    rw [board,Nat.testBit_two_pow,decide_eq_true_eq,gen,Finset.mem_singleton]
    unfold addr
    rw [Prod.ext_iff]
    unfold safe at hz
    simp only
    omega
  | succ n ih =>
    rw [board,step,Nat.testBit_or,Bool.or_eq_true,ih z (inward hz),
      exact_one,birth_iff,← neighbors,List.countP_map]
    have eq : moves.countP ((fun x : ℕ => x.testBit (addr z)) ∘ shift (board n)) =
        moves.countP (fun d => decide (z+d ∈ gen n)) := by
      apply List.countP_congr
      intro d hd
      have h := safe_move hz hd
      rw [Function.comp_apply,shifted _ _ _ (nonneg (inward hz)) (nonneg h),
        ih _ h,decide_eq_true_eq]
    rw [eq]

theorem fresh_spec (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : safe (m-1) z) :
    (fresh m).testBit (addr z) = true ↔
      z ∈ gen (m-1) ∧ (m = 1 ∨ z ∉ gen (m-2)) := by
  by_cases one : m = 1
  · subst m
    simpa [fresh] using live 0 z hz
  have hz' : safe (m-2) z := inward (by rw [show m-2+1 = m-1 by omega];exact hz)
  have inc : z ∈ gen (m-2) → z ∈ gen (m-1) := by
    intro h
    have h' := gen_mono (m-2) h
    rwa [show m-2+1 = m-1 by omega] at h'
  rw [fresh,if_neg one,Nat.testBit_xor,← live _ _ hz,← live _ _ hz']
  rw [← live _ _ hz',← live _ _ hz] at inc
  cases e : (board (m-1)).testBit (addr z) <;>
    cases f : (board (m-2)).testBit (addr z) <;> simp [e,f,one] at inc ⊢

theorem row_spec (m : ℕ) (hm : 1 ≤ m) (x y : ℤ) (r : ℕ) (lt : r < 64)
    (ok : 0 ≤ 196864 + x + 768*y) (hz : safe (m-1) (x+r,y)) :
    (rowbits m (x,y)).testBit r = true ↔
      (x+r,y) ∈ gen (m-1) ∧ (m = 1 ∨ (x+r,y) ∉ gen (m-2)) := by
  have eq : addr (x,y)+r = addr (x+r,y) := by unfold addr;simp only;omega
  rw [rowbits,Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,
    Nat.testBit_shiftRight,eq,fresh_spec m hm _ hz]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check1 : test 1 := by unfold test;decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check2 : test 2 := by unfold test;decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check4 : test 4 := by unfold test;decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check8 : test 8 := by unfold test;decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check16 : test 16 := by unfold test;decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check32 : test 32 := by unfold test;decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem check64 : test 64 := by unfold test;decide +kernel

theorem checks : ∀ k : Fin 7, test (2^k.val) := by
  intro k
  fin_cases k
  · exact check1
  · exact check2
  · exact check4
  · exact check8
  · exact check16
  · exact check32
  · exact check64

end KnightBits

open KnightBits OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner

theorem OMA.solution : OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro k m small x y h hy narrow
  have pos : 1 ≤ m := Nat.one_le_pow k 2 (by decide)
  have lk : k < 7 := by
    by_contra! ge
    have le : 128 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    omega
  have upper := x_bound h.2.2.1
  change x ≤ 2*((↑(2*m-1 : ℕ)) : ℤ) at upper
  have yx := h.2.1
  let d := (x-y).toNat
  have eq : y + (d:ℤ) = x := by unfold d;omega
  have dm : d < m := by omega
  have d64 : d < 64 := by omega
  have live_bit : (rowbits (2*m) (y,y)).testBit d = true := by
    apply (row_spec (2*m) (by omega) y y d d64 (by omega)
      (by unfold safe;simp only;omega)).mpr
    rw [eq]
    exact h.2.2
  have ok : test m := checks ⟨k,lk⟩
  have yen : (↑y.toNat : ℤ) = y := by omega
  have f := ok ⟨y.toNat,by omega⟩
  dsimp only at f
  rw [yen] at f
  have z := f hy ⟨d,d64⟩ dm live_bit
  dsimp only at z
  rw [eq] at z
  rcases z with ⟨lo,good⟩|except
  · refine Or.inl ⟨lo,by omega,?_⟩
    have e : y-2*(m:ℤ)+d = x-2*(m:ℤ) := by omega
    have hits := (row_spec m pos (y-2*(m:ℤ)) (y-(m:ℤ)) d d64
      (by omega) (by unfold safe;simp only;omega)).mp good
    rw [e] at hits
    refine ⟨(gen_sw _ _ _).mp hits.1,?_⟩
    exact hits.2.imp_right (fun no q => no ((gen_sw _ _ _).mpr q))
  · exact Or.inr except

