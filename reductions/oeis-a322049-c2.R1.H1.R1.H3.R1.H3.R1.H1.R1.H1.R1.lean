import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Sources: https://oeis.org/A322049 and https://oeis.org/A319018
-- Uses the Corner lemmas of @Valdemar1703, the triangular region and
-- avoids_marks of @Zihanbubu. The finite check adapts my #421734.

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner
open OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1 (avoids_marks)

/- Direct translation of the history fails at five points. Cut them
out of the comparison region and bound their possible last birth
by a local test at generation 3q+13. On the rest only two constant
width bands require input. Exchange symmetry folds the diagonal. -/

/-- Histories on eleven parallel lines, except the five defects. -/
def H1 : Prop :=
  ∀ k t : ℕ, let q := (2:ℕ)^k
    64 ≤ q → t < 2*q → ∀ a b : ℤ, b ≤ a →
    5*(q:ℤ)+4 < 2*a+b → 2*a+b ≤ 5*(q:ℤ)+15 → 2*a-b < 3*(q:ℤ) →
    (a-2*(q:ℤ),b-(q:ℤ)) ∉ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ)) →
    ((a+3*(q:ℤ),b+3*(q:ℤ)) ∈ gen (2*q+t) ↔ (a,b) ∈ gen t)

/-- Histories on the other five parallel lines past the corner. -/
def H2 : Prop :=
  ∀ k t : ℕ, let q := (2:ℕ)^k
    64 ≤ q → t < 2*q → ∀ a b : ℤ, b ≤ a →
    5*(q:ℤ)+15 < 2*a+b → 3*(q:ℤ)-5 ≤ 2*a-b → 2*a-b < 3*(q:ℤ) →
    ((a+3*(q:ℤ),b+3*(q:ℤ)) ∈ gen (2*q+t) ↔ (a,b) ∈ gen t)

/-- Only forty tests in an early snapshot. The five centers need
not themselves be occupied, or even adjacent to an occupied point. -/
def H3 : Prop :=
  ∀ k : ℕ, let q := (2:ℕ)^k
    64 ≤ q → ∀ u v : ℤ,
    (u,v) ∈ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ)) →
    ∀ p ∈ nbrs (5*(q:ℤ)+u,4*(q:ℤ)+v),
      p ∈ gen (3*q+13) ∨ ∃ z ∈ nbrs p, z ∈ gen (3*q+12)

lemma normal (q : ℕ) (x y : ℤ) (h : 5*(q:ℤ)+10 < 2*x+y) :
    (x-2*(q:ℤ),y-(q:ℤ)) ∉ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

lemma sealed (marks : H3) (k q : ℕ) (hq : q=2^k) (big : 64 ≤ q) (x y : ℤ)
    (ex : (x-2*(q:ℤ),y-(q:ℤ)) ∈ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ))) :
    (x+3*(q:ℤ),y+3*(q:ℤ)) ∉ gen (4*q-1) \ gen (4*q-2) := by
  have M := marks k
  dsimp only at M
  rw [← hq] at M
  specialize M big _ _ ex
  rw [show 5*(q:ℤ)+(x-2*q)=x+3*q by omega, show 4*(q:ℤ)+(y-q)=y+3*q by omega] at M
  intro hf
  rw [show 4*q-1=4*q-3+2 by omega,show 4*q-2=4*q-3+1 by omega] at hf
  obtain ⟨on,off⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨⟨p,hp,adj⟩,_⟩ := ((mem_gen_succ _ _).mp on).resolve_left off
  have fresh := parent_new hf hp adj
  have mark := M p (reverse_step adj)
  apply avoids_marks (t:=3*q+13) (n:=4*q-3+1) (p:=p) (by omega) (by omega) _ mark
  simpa only [Nat.add_sub_cancel] using fresh

set_option maxHeartbeats 1000000 in
lemma compare (lower : H1) (upper : H2) (k q : ℕ) (hq : q=2^k)
    (big : 64 ≤ q) (t : ℕ) (endtime : t < 2*q)
    (x y : ℤ) (hxy : y ≤ x) (lo : 5*(q:ℤ)+4 < 2*x+y) (hi : 2*x-y < 3*(q:ℤ))
    (ok : (x-2*(q:ℤ),y-(q:ℤ)) ∉ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ))) :
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+t) ↔ (x,y) ∈ gen t) := by
  induction t generalizing x y with
  | zero =>
    apply iff_of_false
    · intro h
      have z := sum_bound h
      dsimp only at z
      omega
    · intro h
      have z := sum_bound h
      dsimp only at z
      omega
  | succ t ih =>
    by_cases top : 2*x+y ≤ 5*(q:ℤ)+15
    · subst q
      exact lower k (t+1) big endtime x y hxy lo top hi ok
    by_cases side : 3*(q:ℤ)-5 ≤ 2*x-y
    · subst q
      exact upper k (t+1) big endtime x y hxy (by omega) side hi
    have prev := ih (by omega)
    apply local_congr (2*q+t) t _ _ (prev x y hxy lo hi ok)
    rintro ⟨a,b⟩ h
    rw [knight_mem] at h
    simp only [Prod.mk.injEq] at h
    have slopes : -5 ≤ 2*a+b ∧ 2*a-b ≤ 5 ∧ 2*b-a ≤ 5 := by omega
    clear h
    simp only [Prod.mk_add_mk]
    rw [show x+3*(q:ℤ)+a=x+a+3*q by omega,show y+3*(q:ℤ)+b=y+b+3*q by omega]
    rcases le_total (y+b) (x+a) with s|s
    · exact prev (x+a) (y+b) s (by omega) (by omega) (normal q _ _ (by omega))
    rw [gen_sw,gen_sw t]
    exact prev (y+b) (x+a) s (by omega) (by omega) (normal q _ _ (by omega))

/- Kernel computation on the smaller board. The two-bit neighbor
counter is exact on the shrinking rectangle. Each of the 64 rows is
then tested by a single remainder modulo the appropriate power of two. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma cutoff (m : ℕ) (hm : m = 128) (x y : ℤ) (hy : 64 < y) (hy' : y ≤ 128)
    (hxy : y ≤ x) (h : 2*x-y < 192) :
    (x,y) ∉ gen (m-1) \ gen (m-2) := by
  let moves : List (ℤ × ℤ) :=
    [(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]

  let addr (z : ℤ × ℤ) : ℕ := (196864 + z.1 + 768*z.2).toNat

  let shift (w : ℕ) (d : ℤ × ℤ) : ℕ :=
    let v := d.1+768*d.2
    if 0 ≤ v then w >>> v.toNat else w <<< (-v).toNat

  /- The first bit set records at least one live neighbor, the second
  records at least two. Their exclusive or therefore records exactly one. -/
  let tally (l : List ℕ) : ℕ × ℕ :=
    l.foldr (fun x r => (x ||| r.1, r.2 ||| (x &&& r.1))) (0,0)

  let step (w : ℕ) : ℕ :=
    let r := tally (moves.map (shift w))
    w ||| (r.1 ^^^ r.2)

  let board (n : ℕ) : ℕ := (step^[n]) (2^196864)

  let fresh (m : ℕ) : ℕ :=
    if m = 1 then board 0 else board (m-1) ^^^ board (m-2)

  let rowbits (m : ℕ) (z : ℤ × ℤ) : ℕ := (fresh m >>> addr z) % 2^64

  have tally_spec (i : ℕ) (l : List ℕ) :
      let c := l.countP (fun x => x.testBit i)
      ((tally l).1.testBit i = true ↔ 1 ≤ c) ∧
        ((tally l).2.testBit i = true ↔ 2 ≤ c) := by
    induction l with
    | nil => simp [tally]
    | cons x xs ih =>
      dsimp only at ih ⊢
      simp only [tally,List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
        ih.1,ih.2,List.countP_cons]
      generalize xs.countP (fun x => x.testBit i) = c at *
      cases x.testBit i <;> simp
      omega

  have exact_one (i : ℕ) (l : List ℕ) :
      ((tally l).1 ^^^ (tally l).2).testBit i = true ↔
        l.countP (fun x => x.testBit i) = 1 := by
    have h := tally_spec i l
    dsimp only at h
    generalize l.countP (fun x => x.testBit i) = c at *
    rw [Nat.testBit_xor]
    cases e : (tally l).1.testBit i <;> cases f : (tally l).2.testBit i <;>
      simp only [e,f] at h <;> simp at h ⊢ <;> omega

  have shifted (w : ℕ) (z d : ℤ × ℤ)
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

  have neighbors (n : ℕ) (z : ℤ × ℤ) :
      moves.countP (fun d => decide (z+d ∈ gen n)) =
        ((nbrs z).filter fun c => c ∈ gen n).card := by
    let L := moves.map (fun d => z+d)
    have nod : L.Nodup := List.Nodup.map (fun _ _ h => add_left_cancel h)
      (show moves.Nodup by unfold moves; decide)
    have eq : L.toFinset = nbrs z := by
      have em : moves.toFinset = knight := by unfold moves; decide
      ext c
      simp only [L,List.mem_toFinset,List.mem_map,nbrs,← em,Finset.mem_image]
    have a : moves.countP (fun d => decide (z+d ∈ gen n)) =
        L.countP (fun c => decide (c ∈ gen n)) := by unfold L;rw [List.countP_map];rfl
    rw [a,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nod.filter _),
      List.toFinset_filter,eq]
    simp only [decide_eq_true_eq]

  let safe (n : ℕ) (z : ℤ × ℤ) : Prop :=
    -256 + 2*(n:ℤ) ≤ z.1 ∧ z.1 ≤ 510-2*(n:ℤ) ∧
    -256 + 2*(n:ℤ) ≤ z.2 ∧ z.2 ≤ 510-2*(n:ℤ)

  have inward {n : ℕ} {z : ℤ × ℤ} (hz : safe (n+1) z) : safe n z := by
    unfold safe at *
    omega

  have safe_move {n : ℕ} {z d : ℤ × ℤ} (hz : safe (n+1) z) (hd : d ∈ moves) :
      safe n (z+d) := by
    have bounds : ∀ v ∈ moves, -2 ≤ v.1 ∧ v.1 ≤ 2 ∧ -2 ≤ v.2 ∧ v.2 ≤ 2 := by unfold moves; decide
    have h := bounds d hd
    unfold safe at *
    simp only [Prod.fst_add,Prod.snd_add]
    omega

  have nonneg {n : ℕ} {z : ℤ × ℤ} (hz : safe n z) :
      0 ≤ 196864 + z.1 + 768*z.2 := by
    unfold safe at hz
    omega

  have live (n : ℕ) (z : ℤ × ℤ) (hz : safe n z) :
      (board n).testBit (addr z) = true ↔ z ∈ gen n := by
    induction n generalizing z with
    | zero =>
      simp only [board,Function.iterate_zero,id_eq]
      rw [Nat.testBit_two_pow,decide_eq_true_eq,gen,Finset.mem_singleton]
      unfold addr
      rw [Prod.ext_iff]
      unfold safe at hz
      simp only
      omega
    | succ n ih =>
      have bstep : board (n+1) = step (board n) := by unfold board; rw [Function.iterate_succ_apply']
      rw [bstep]
      unfold step
      rw [Nat.testBit_or,Bool.or_eq_true,ih z (inward hz),
        exact_one,birth_iff,← neighbors,List.countP_map]
      have eq : moves.countP ((fun x : ℕ => x.testBit (addr z)) ∘ shift (board n)) =
          moves.countP (fun d => decide (z+d ∈ gen n)) := by
        apply List.countP_congr
        intro d hd
        have h := safe_move hz hd
        rw [Function.comp_apply,shifted _ _ _ (nonneg (inward hz)) (nonneg h),
          ih _ h,decide_eq_true_eq]
      rw [eq]

  have fresh_spec (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : safe (m-1) z) :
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
    unfold fresh
    rw [if_neg one,Nat.testBit_xor,← live _ _ hz,← live _ _ hz']
    rw [← live _ _ hz',← live _ _ hz] at inc
    cases e : (board (m-1)).testBit (addr z) <;>
      cases f : (board (m-2)).testBit (addr z) <;> simp [e,f,one] at inc ⊢

  have row_spec (m : ℕ) (hm : 1 ≤ m) (x y : ℤ) (r : ℕ) (lt : r < 64)
      (ok : 0 ≤ 196864 + x + 768*y) (hz : safe (m-1) (x+r,y)) :
      (rowbits m (x,y)).testBit r = true ↔
        (x+r,y) ∈ gen (m-1) ∧ (m = 1 ∨ (x+r,y) ∉ gen (m-2)) := by
    have eq : addr (x,y)+r = addr (x+r,y) := by unfold addr;simp only;omega
    unfold rowbits
    rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,
      Nat.testBit_shiftRight,eq,fresh_spec m hm _ hz]

  have zeros : ∀ i : Fin 64, let y' : ℕ := i.val+65
      rowbits m (y',y') % 2^((193-y')/2) = 0 := by
    rw [hm]
    unfold rowbits fresh board step tally moves shift addr
    decide +kernel
  let d := (x-y).toNat
  let i : Fin 64 := ⟨(y-65).toNat,by omega⟩
  have ey : ((i.val+65:ℕ):ℤ) = y := by unfold i;simp only;omega
  have ed : y + (d:ℤ) = x := by unfold d;omega
  have lt : d < (193-(i.val+65))/2 := by omega
  have no := zeros i
  dsimp only at no
  rw [ey] at no
  have bit := congrArg (fun z : ℕ => z.testBit d) no
  rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,Nat.zero_testBit] at bit
  intro hf
  have yes : (rowbits m (y,y)).testBit d = true := by
    apply (row_spec m (by omega) y y d (by omega) (by omega)
      (by unfold safe;simp only;omega)).mpr
    rw [ed]
    exact ⟨(Finset.mem_sdiff.mp hf).1,Or.inr (Finset.mem_sdiff.mp hf).2⟩
  simp [yes] at bit

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro lower upper marks k q big x y hxy hy lo hi hf
  by_cases ex : (x-2*(q:ℤ),y-(q:ℤ)) ∈ ({(0,7),(-1,8),(0,9),(-2,10),(-1,12)} : Finset (ℤ × ℤ))
  · exact (sealed marks k q rfl big x y ex hf).elim
  have a := compare lower upper k q rfl big (2*q-1) (by omega) x y hxy lo hi ex
  have b := compare lower upper k q rfl big (2*q-2) (by omega) x y hxy lo hi ex
  rw [show 2*q+(2*q-1)=4*q-1 by omega] at a
  rw [show 2*q+(2*q-2)=4*q-2 by omega] at b
  rw [Finset.mem_sdiff,a,b,← Finset.mem_sdiff] at hf
  refine ⟨?_,hf⟩
  by_contra! small
  have lim : k < 7 := by
    by_contra! ge
    have z : 128 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    omega
  have le : q ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 6 by omega)
  have eq : q = 64 := by omega
  exact cutoff (2*q) (by omega) x y (by omega) (by omega) hxy (by omega) hf

end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
