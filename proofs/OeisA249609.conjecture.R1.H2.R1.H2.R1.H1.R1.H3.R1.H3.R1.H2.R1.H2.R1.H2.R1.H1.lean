import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER
-- Credit: @Cameron-Lyons for the binary division verifier
-- Credit: @PanPapag for the periodic column lemma
-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5614
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387451
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/49df8eb1c4b192358aa92833082eeb77ca371da8/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean

/-!
# Even binary weights for residual Pascal rows

The residue filter leaves 34 representatives through n = 300.
All witnesses below are verified for full infinite progressions.
In particular suffices_tail reduces the unbounded sibling to indices
outside a finite set of congruence classes.

For a witness column k, its factorial bounds the sum
of absolute coefficients of each falling factorial. Thus 192 low bits
suffice after a borrow. The high runs are checked by division in blocks
of 2^22 bits and XOR folding. Runs are split into certificates
of at most 2^31 bits. Chaining uses the output remainder of one piece
as the input to the next and adds parities modulo two. Finally periodic_column
lifts the checks to all translates by a common period.
-/

-- Site note 664079 by @thehalvo gives the n = 10 progression and reports
-- the n = 121 witness. Both are recomputed and checked here, along with
-- all other representatives. See also notes 660972, 662592 and 2779590.
-- Source: https://lefttosolve.com/api/desk/board?problem=OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2
namespace PascalResidues

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def state (d n : ℕ) : ℕ × ℕ := (n % d, wt (n / d) % 2)
private def run (d a w : ℕ) : ℕ × ℕ := state d (a * 2 ^ w)

private theorem appendState {d n r p w c : ℕ} (hd : 0 < d) (hc : c < 2 ^ w)
    (hs : state d n = (r, p)) :
    state d (n * 2 ^ w + c) = ((r * 2 ^ w + c) % d, (p + wt ((r * 2 ^ w + c) / d)) % 2) := by
  have hr : n % d = r := congrArg Prod.fst hs
  have hp : wt (n / d) % 2 = p := congrArg Prod.snd hs
  subst r p
  have he : n * 2 ^ w + c = (n % d * 2 ^ w + c) + (n / d * 2 ^ w) * d := by
    calc
      _ = (n % d + d * (n / d)) * 2 ^ w + c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (n % d * 2 ^ w + c) / d < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h, hc]
  unfold state
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, Nat.add_comm _ (n / d * 2 ^ w)]
  have h := count_ones_append (n / d) w _ hv
  change wt _ = wt _ + wt _ at h
  rw [h, Nat.mod_add_mod]

private theorem chain {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : run d a w = (b, p)) (k : run d b u = (c, q)) :
    run d a (w + u) = (c, (p + q) % 2) := by
  have hr : (b * 2 ^ u) % d = c := congrArg Prod.fst k
  have hp : wt ((b * 2 ^ u) / d) % 2 = q := congrArg Prod.snd k
  have hh := appendState (w := u) (c := 0) hd (by positivity) h
  simpa only [run, pow_add, ← Nat.mul_assoc, Nat.add_zero, hr, ← hp, Nat.add_mod_mod] using hh

private theorem zeroRun (d w : ℕ) : run d 0 w = (0, 0) := by
  simp [run, state, wt]

private def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j + 1, n =>
    let k := 1 <<< j
    folded j ((n >>> k) ^^^ (n &&& ((1 <<< k) - 1)))

private theorem folded_spec (j n : ℕ) : folded j n = wt n % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [folded, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, xorParity]
    have h := count_ones_append (n / 2 ^ (2 ^ j)) (2 ^ j) (n % 2 ^ (2 ^ j)) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def blocks22 (d q m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, x => (a, folded 22 x)
  | j + 1, a, x =>
    let v := a * m
    blocks22 d q m j (v % d) (x ^^^ (a * q + v / d))

private theorem blocks22_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks22 d (2 ^ w / d) (2 ^ w % d) j a x =
      ((a * 2 ^ (j * w)) % d, (wt x + wt ((a * 2 ^ (j * w)) / d)) % 2) := by
  induction j generalizing a x with
  | zero => simp [blocks22, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a * (2 ^ w % d)
    have hv : a * 2 ^ w = v + a * (2 ^ w / d) * d := by
      dsimp [v]
      conv_lhs => rw [← Nat.mod_add_div (2 ^ w) d]
      ring
    have hr : (a * 2 ^ w) % d = v % d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a * 2 ^ w) / d = a * (2 ^ w / d) + v / d := by
      rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v % d, wt (a * (2 ^ w / d) + v / d) % 2) := by
      simp only [run, state, hr, hq]
    have hj := chain (c := (v % d * 2 ^ (j * w)) % d) (q := wt ((v % d * 2 ^ (j * w)) / d) % 2) hd h1 rfl
    rw [show w + j * w = (j + 1) * w by rw [Nat.succ_mul, Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj
    have he2 := congrArg Prod.snd hj
    change (a * 2 ^ ((j + 1) * w)) % d = _ at he1
    change wt ((a * 2 ^ ((j + 1) * w)) / d) % 2 = _ at he2
    simp only [blocks22, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]
    congr 1
    have hxor := xorParity x (a * (2 ^ w / d) + v / d)
    change (wt (x ^^^ (a * (2 ^ w / d) + v / d)) + wt ((v % d * 2 ^ (j * w)) / d)) % 2 = _
    omega

private def exp22 : ℕ := 4194304

private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < exp22 then
    let n := a <<< e
    (n % d, folded 22 (n / d))
  else
    let s := blocks22 d q m (e / exp22) a 0
    let n := s.1 <<< (e % exp22)
    (n % d, (s.2 + folded 22 (n / d)) % 2)

private def twoPow22 : ℕ := (1 : ℕ) <<< exp22

private lemma twoPow22_eq : twoPow22 = 2 ^ exp22 := by
  unfold twoPow22
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow22 / d) (twoPow22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow22_eq]
  unfold checkSegQM
  by_cases hlt : e < exp22
  · rw [if_pos hlt]
    simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d exp22 hd _ _ _ ha,
      folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e exp22]
    simpa only [Nat.add_mod_mod] using
      (chain (d := d) (a := a) (w := e / exp22 * exp22) (u := e % exp22) hd rfl rfl)

private def word (w : ℕ) (xs : List (Bool × ℕ)) : ℕ :=
  xs.foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 192 + s.2) 0

private theorem readWord {d w c r p z v s t : ℕ} {xs : List (Bool × ℕ)} {b : Bool}
    (hd : 0 < d) (hc : c < 2 ^ 192) (prev : state d (word w xs) = (r, p))
    (bits : run d (r + b.toNat) w = (z, v)) (hz : b.toNat ≤ z)
    (last : state d ((z - b.toNat) * 2 ^ 192 + c) = (s, t)) :
    state d (word w ((b, c) :: xs)) = (s, (p + v + t) % 2) := by
  let B := 2 ^ w
  let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by
    cases b <;> simp [pad, Nat.add_mul]
    omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : wt (N / d) % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by
    have h := Nat.div_add_mod' N d
    rw [hr] at h
    omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs * B + pad) = ((r * B + pad) % d, (p + wt ((r * B + pad) / d)) % 2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 192 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 192 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 192 + c) = _
  rw [h2, hs]
  congr 1
  omega


private abbrev Record := ℕ × ℕ × ℕ × ℕ × ℕ

private def Valid (o : Record) : Prop :=
  run o.1 o.2.1 o.2.2.1 = o.2.2.2

private def verify (o : Record) : Bool :=
  let d := o.1
  decide (0 < d) && decide (o.2.1 < d) &&
    decide (checkSegQM d (twoPow22 / d) (twoPow22 % d) o.2.1 o.2.2.1 = o.2.2.2)

private theorem verified {o : Record} (h : verify o = true) : Valid o := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  exact segmentQM h.1.1 h.1.2 h.2

private abbrev StepRef := ℕ

private def checkArc (orbs : List Record) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else if h : ref < orbs.length then
    let o := orbs[ref]
    if o.1 = d ∧ o.2.1 = a ∧ o.2.2.1 = w then some o.2.2.2 else none
  else none

private theorem checkArc_sound {orbs : List Record} (horbs : ∀ o ∈ orbs, Valid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) :
    run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha : a = 0
  · rw [if_pos ha] at h
    rw [ha, zeroRun]
    exact Option.some.inj h
  rw [if_neg ha] at h
  split at h
  · rename_i hr
    dsimp only at h
    split at h
    · rename_i he
      have ok := horbs orbs[ref] (List.getElem_mem hr)
      unfold Valid at ok
      rw [he.1, he.2.1, he.2.2, Option.some.inj h] at ok
      exact ok
    · cases h
  · cases h

private def checkStep (orbs : List Record) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) :
    Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 192) then
      let n := (z - b.toNat) * 2 ^ 192 + c
      some (n % d, (v + folded 8 (n / d)) % 2)
    else none

private theorem checkStep_sound {orbs : List Record} (horbs : ∀ o ∈ orbs, Valid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef}
    (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 192 ∧
      state d ((z - b.toNat) * 2 ^ 192 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩
    rw [harc] at h
    dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 192)) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 192 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 8 (((z - b.toNat) * 2 ^ 192 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 192 + c) / d) % 2,
        checkArc_sound horbs harc, hcond.1, hcond.2, Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 8]
      exact hs2
    · rw [if_neg hcond] at h; cases h

private def checkSteps (orbs : List Record) (d w : ℕ) :
    List (Bool × ℕ) → List StepRef → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | (b, c) :: xs, ref :: ws =>
    match checkSteps orbs d w xs ws with
    | none => none
    | some (r, p) =>
      match checkStep orbs d w r b c ref with
      | none => none
      | some (s, vt) => some (s, (p + vt) % 2)
  | _, _ => none

private theorem checkSteps_sound {orbs : List Record} (horbs : ∀ o ∈ orbs, Valid o)
    {d w : ℕ} (hd : 0 < d) :
    ∀ {xs : List (Bool × ℕ)} {ws : List StepRef} {s p : ℕ},
      checkSteps orbs d w xs ws = some (s, p) → state d (word w xs) = (s, p)
  | [], [], s, p, h => by
    simp only [checkSteps, Option.some.injEq] at h
    rw [← h]
    simp [word, state, wt]
  | (b, c) :: xs, ref :: ws, s, p, h => by
    unfold checkSteps at h
    cases hrec : checkSteps orbs d w xs ws with
    | none => rw [hrec] at h; cases h
    | some rp =>
      rcases rp with ⟨r, p0⟩
      rw [hrec] at h
      dsimp only at h
      cases hst : checkStep orbs d w r b c ref with
      | none => rw [hst] at h; cases h
      | some svt =>
        rcases svt with ⟨s1, vt⟩
        rw [hst] at h
        dsimp only at h
        injection h with hEq
        have hs : s1 = s := congrArg Prod.fst hEq
        have hp : (p0 + vt) % 2 = p := congrArg Prod.snd hEq
        subst hs
        have hprev := checkSteps_sound horbs hd hrec
        obtain ⟨z, v, t, hbits, hbz, hc, hlast, hvt⟩ := checkStep_sound horbs hst
        have hrw := readWord hd hc hprev hbits hbz hlast
        rw [hrw, ← hp, ← hvt]
        congr 1
        omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

private lemma valid_cons {o : Record} {os : List Record}
    (ho : Valid o) (hos : ∀ x ∈ os, Valid x) : ∀ x ∈ o :: os, Valid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private lemma valid_empty : ∀ x ∈ ([] : List Record), Valid x := fun _ h => nomatch h

private def twoPowMod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | j + 1, w =>
    let x := twoPowMod d j (w / 2)
    (x * x * (if w % 2 = 0 then 1 else 2)) % d

private theorem twoPowMod_eq (d j w : ℕ) (hw : w < 2 ^ j) :
    twoPowMod d j w = 2 ^ w % d := by
  induction j generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w; rfl
  | succ j ih =>
    have hhalf : w / 2 < 2 ^ j := by rw [pow_succ] at hw; omega
    have hexp : 2 ^ w = 2 ^ (w / 2) * 2 ^ (w / 2) * (if w % 2 = 0 then 1 else 2) := by
      conv_lhs => rw [show w = w / 2 + w / 2 + w % 2 by omega, pow_add, pow_add]
      rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega) with h | h <;> simp [h]
    change (twoPowMod d j (w / 2) * twoPowMod d j (w / 2) *
      (if w % 2 = 0 then 1 else 2)) % d = _
    rw [ih _ hhalf, hexp]
    exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)


private structure Piece (d a w z v : ℕ) : Prop where
  check : run d a w = (z, v)

private theorem certify (d a w z v : ℕ) (h : verify (d, a, w, z, v) = true) :
    Piece d a w z v :=
  ⟨verified h⟩

private theorem join {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : Piece d a w b p) (k : Piece d b u c q) :
    Piece d a (w + u) c ((p + q) % 2) :=
  ⟨chain hd h.check k.check⟩

private theorem finish {d a w z v : ℕ} (o : Record) (h : Piece d a w z v)
    (ho : o = (d, a, w, z, v)) : Valid o := by
  rw [ho]
  exact h.check


-- The coefficient lists start at the constant term. At each step the old
-- coefficient moves up one degree and also contributes at its old degree.
private def fallEval (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + X * fallEval X as

private def fallNext (j : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, a :: as => (c - j * a) :: fallNext j a as

private def fallCoeffs : ℕ → List ℤ
  | 0 => [1]
  | j + 1 => fallNext (j : ℤ) 0 (fallCoeffs j)

private lemma fallNext_eval (X j c : ℤ) (as : List ℤ) :
    fallEval X (fallNext j c as) = c + (X - j) * fallEval X as := by
  induction as generalizing c with
  | nil => simp [fallNext, fallEval]
  | cons a as ih =>
    simp only [fallNext, fallEval, ih]
    ring

private lemma fallCoeffs_eval (n k : ℕ) (hk : k ≤ n) :
    fallEval (n : ℤ) (fallCoeffs k) = (n.descFactorial k : ℤ) := by
  induction k with
  | zero =>
    change fallEval (n : ℤ) (fallCoeffs 0) = ((1 : ℕ) : ℤ)
    simp [fallCoeffs, fallEval]
  | succ k ih =>
    have hkn : k ≤ n := by omega
    change fallEval (n : ℤ) (fallCoeffs (k + 1)) =
      (((n - k) * n.descFactorial k : ℕ) : ℤ)
    rw [fallCoeffs, fallNext_eval, zero_add, ih hkn, Nat.cast_mul, Nat.cast_sub hkn]

-- A block that borrows from the next coefficient has a full run of ones.
-- Restore the incoming borrow and remove the outgoing one. A final borrow
-- contributes a leading 1 even if the last stored block is negative.
private def fallDecode : ℤ → List (Bool × ℕ) → List ℤ
  | p, [] => if p = 0 then [] else [p]
  | p, (b, c) :: xs =>
    ((c : ℤ) + p - (b.toNat : ℤ) * ((2 ^ 192 : ℕ) : ℤ)) ::
      fallDecode (b.toNat : ℤ) xs

private lemma fallDecode_eval (w : ℕ) (p : ℤ) (xs : List (Bool × ℕ)) :
    fallEval ((2 ^ w * 2 ^ 192 : ℕ) : ℤ) (fallDecode p xs) = (word w xs : ℤ) + p := by
  induction xs generalizing p with
  | nil => by_cases h : p = 0 <;> simp [h, fallDecode, fallEval, word]
  | cons s xs ih =>
    rcases s with ⟨b, c⟩
    have pad : ((if b then 2 ^ w - 1 else 0 : ℕ) : ℤ) =
        (b.toNat : ℤ) * (((2 ^ w : ℕ) : ℤ) - 1) := by
      cases b <;> simp [Nat.cast_sub (show 1 ≤ (2 : ℕ) ^ w from Nat.two_pow_pos w)]
    rw [fallDecode, fallEval, ih]
    change _ = ((((word w xs * 2 ^ w + (if b then 2 ^ w - 1 else 0)) * 2 ^ 192 + c : ℕ) : ℤ) + p)
    simp only [Nat.cast_add, Nat.cast_mul, pad]
    ring

private theorem expandCol (w k : ℕ) (xs : List (Bool × ℕ)) (hk : k ≤ 2 ^ 192)
    (h : fallDecode 0 xs = fallCoeffs k) :
    word w xs = (2 ^ (w + 192)).descFactorial k := by
  have hkn : k ≤ (2 : ℕ) ^ w * 2 ^ 192 :=
    hk.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w))
  have e := fallDecode_eval w 0 xs
  rw [h, fallCoeffs_eval _ _ hkn, add_zero] at e
  rw [pow_add]
  exact_mod_cast e.symm


/-- A fixed witness column is valid at every index in this progression. -/
def Covered (i k p : ℕ) : Prop :=
  25 ≤ k ∧ k ≤ 31 ∧ 0 < p ∧ 693 ∣ p ∧ p ∣ 638512875 ∧
    ∀ t : ℕ, OeisA249609.isEvil ((2 ^ (25990745 + 30618000 * (i + p*t))).choose k) = true

private def spec25 : List (Bool × ℕ) :=
  [(false, 0),
   (false, 620448401733239439360000),
   (true, 6277101735386680763835789423207664073315139045745468112896),
   (false, 3925495373278097719295999),
   (true, 6277101735386680763835789423207662479540946305800916381696),
   (false, 2677503356427960382362623),
   (true, 6277101735386680763835789423207665092388263865278176752896),
   (false, 496910165055549644836799),
   (true, 6277101735386680763835789423207666270200449916801385224896),
   (false, 34218695959407148992879),
   (true, 6277101735386680763835789423207666409593979264795887662896),
   (false, 1014945527825214637299),
   (true, 6277101735386680763835789423207666415971584515727278639396),
   (false, 13990945200239106864),
   (true, 6277101735386680763835789423207666416101109244394964297896),
   (false, 92446911376173549),
   (true, 6277101735386680763835789423207666416102349743877712648396),
   (false, 290886679867134),
   (true, 6277101735386680763835789423207666416102355432272809532896),
   (false, 414908513799),
   (true, 6277101735386680763835789423207666416102355444452757670396),
   (false, 238810494),
   (true, 6277101735386680763835789423207666416102355444464030717896),
   (false, 42549),
   (true, 6277101735386680763835789423207666416102355444464034512596),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand25 (w : ℕ) :
    word w spec25 = (2 ^ (w + 192)).descFactorial 25 :=
  expandCol w 25 spec25 (by decide) (by decide +kernel)

private theorem period25 : 2 ^ 265228425000 ≡ 1 [MOD 3698160658676859375] := by
  change 2 ^ 265228425000 % 3698160658676859375 = 1 % 3698160658676859375
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col25 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 3698160658676859375 (25990745 + 30618000*i - 192) spec25 refs = some (0, 0)) :
    Covered i 25 17325 := by
  have hs := checkSteps_sound ok (by decide : 0 < 3698160658676859375) hc
  have hp : wt (word (25990745 + 30618000*i - 192) spec25 / 3698160658676859375) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand25, Nat.sub_add_cancel (show 192 ≤ 25990745 + 30618000*i by omega)] at hp
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 265228425000) (d := 3698160658676859375) (z := 22)
    (ds := spec25) (by omega) (by decide) period25 (by decide +kernel) expand25 (by decide)).2
  rw [show (25990745 + 30618000 * (i + 17325 * t) - 192) % (265228425000 + 265228425000) + 192 =
      25990745 + 30618000 * i by omega]
  exact hp

private def spec26 : List (Bool × ℕ) :=
  [(false, 0),
   (true, 6277101735386680763835789423207650904892312113478050512896),
   (false, 59190128811701203599359999),
   (true, 6277101735386680763835789423207565935930807093302485712896),
   (false, 102339530601744675672575999),
   (true, 6277101735386680763835789423207595541957035606791357316096),
   (false, 35770355645907606826362623),
   (true, 6277101735386680763835789423207652669634137476537055832896),
   (false, 4144457803247115877036799),
   (true, 6277101735386680763835789423207665414733050931622660402896),
   (false, 196928100451110820242879),
   (true, 6277101735386680763835789423207666384220341069165521730396),
   (false, 4284218746244111474799),
   (true, 6277101735386680763835789423207666415621810885721300967771),
   (false, 45145946926994481864),
   (true, 6277101735386680763835789423207666416098798071610559959146),
   (false, 234961569422786049),
   (true, 6277101735386680763835789423207666416102342471710715970021),
   (false, 595667304367134),
   (true, 6277101735386680763835789423207666416102355421900096687896),
   (false, 696829576299),
   (true, 6277101735386680763835789423207666416102355444446787408021),
   (false, 333685494),
   (true, 6277101735386680763835789423207666416102355444464029654146),
   (false, 50049),
   (true, 6277101735386680763835789423207666416102355444464034512571),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand26 (w : ℕ) :
    word w spec26 = (2 ^ (w + 192)).descFactorial 26 :=
  expandCol w 26 spec26 (by decide) (by decide +kernel)

private theorem period26 : 2 ^ 3447969525000 ≡ 1 [MOD 48076088562799171875] := by
  change 2 ^ 3447969525000 % 48076088562799171875 = 1 % 48076088562799171875
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col26 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 48076088562799171875 (25990745 + 30618000*i - 192) spec26 refs = some (0, 0)) :
    Covered i 26 225225 := by
  have hs := checkSteps_sound ok (by decide : 0 < 48076088562799171875) hc
  have hp : wt (word (25990745 + 30618000*i - 192) spec26 / 48076088562799171875) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand26, Nat.sub_add_cancel (show 192 ≤ 25990745 + 30618000*i by omega)] at hp
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 3447969525000) (d := 48076088562799171875) (z := 23)
    (ds := spec26) (by omega) (by decide) period26 (by decide +kernel) expand26 (by decide)).2
  rw [show (25990745 + 30618000 * (i + 225225 * t) - 192) % (3447969525000 + 3447969525000) + 192 =
      25990745 + 30618000 * i by omega]
  exact hp

private def spec27 : List (Bool × ℕ) :=
  [(false, 0),
   (false, 403291461126605635584000000),
   (true, 6277101735386680763835789423206111961543207882184467152896),
   (false, 2671674589068831403868159999),
   (true, 6277101735386680763835789423204905108135161731734998736896),
   (false, 1945067308917524165279692799),
   (true, 6277101735386680763835789423206665512710242009013871887872),
   (false, 393178529313073708272042623),
   (true, 6277101735386680763835789423207544913731253051524252876096),
   (false, 30180059720580991603896799),
   (true, 6277101735386680763835789423207660294602439202741334088016),
   (false, 1025860474208872152587879),
   (true, 6277101735386680763835789423207666272830653666818623385596),
   (false, 16778377273555183648049),
   (true, 6277101735386680763835789423207666414448016265619444439281),
   (false, 137637641117332879364),
   (true, 6277101735386680763835789423207666416092689070805567521846),
   (false, 572253155704900799),
   (true, 6277101735386680763835789423207666416102326984360802424511),
   (false, 1182329687817134),
   (true, 6277101735386680763835789423207666416102355403782527704096),
   (false, 1145254303049),
   (true, 6277101735386680763835789423207666416102355444438111585151),
   (false, 460012994),
   (true, 6277101735386680763835789423207666416102355444464028352846),
   (false, 58499),
   (true, 6277101735386680763835789423207666416102355444464034512545),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand27 (w : ℕ) :
    word w spec27 = (2 ^ (w + 192)).descFactorial 27 :=
  expandCol w 27 spec27 (by decide) (by decide +kernel)

private theorem period27 : 2 ^ 93095177175000 ≡ 1 [MOD 1298054391195577640625] := by
  change 2 ^ 93095177175000 % 1298054391195577640625 = 1 % 1298054391195577640625
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col27 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 1298054391195577640625 (25990745 + 30618000*i - 192) spec27 refs = some (0, 0)) :
    Covered i 27 6081075 := by
  have hs := checkSteps_sound ok (by decide : 0 < 1298054391195577640625) hc
  have hp : wt (word (25990745 + 30618000*i - 192) spec27 / 1298054391195577640625) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand27, Nat.sub_add_cancel (show 192 ≤ 25990745 + 30618000*i by omega)] at hp
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 93095177175000) (d := 1298054391195577640625) (z := 23)
    (ds := spec27) (by omega) (by decide) period27 (by decide +kernel) expand27 (by decide)).2
  rw [show (25990745 + 30618000 * (i + 6081075 * t) - 192) % (93095177175000 + 93095177175000) + 192 =
      25990745 + 30618000 * i by omega]
  exact hp

private def spec28 : List (Bool × ℕ) :=
  [(false, 0),
   (true, 6277101735386680763835789423196777546651937092303266512896),
   (false, 42373564558110787183902719999),
   (true, 6277101735386680763835789423133976747638349434280026832896),
   (false, 77226989703299075087834111999),
   (true, 6277101735386680763835789423152388290794388579272447031296),
   (false, 28969458895980281319670568447),
   (true, 6277101735386680763835789423196049692418789018890526737024),
   (false, 3673742549077683082376236223),
   (true, 6277101735386680763835789423206730052118797364750947662496),
   (false, 195460557459107504515368559),
   (true, 6277101735386680763835789423207632596369635563193214215256),
   (false, 4894196422205298253024979),
   (true, 6277101735386680763835789423207665819814467280828664888246),
   (false, 61445535102359115635654),
   (true, 6277101735386680763835789423207666410731799955451456696426),
   (false, 398629729895941637714),
   (true, 6277101735386680763835789423207666416077238235601535200246),
   (false, 1340675942971287194),
   (true, 6277101735386680763835789423207666416102295061459231361866),
   (false, 2280730371654734),
   (true, 6277101735386680763835789423207666416102355372860661521746),
   (false, 1845173352164),
   (true, 6277101735386680763835789423207666416102355444425691234286),
   (false, 626334344),
   (true, 6277101735386680763835789423207666416102355444464026773346),
   (false, 67976),
   (true, 6277101735386680763835789423207666416102355444464034512518),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand28 (w : ℕ) :
    word w spec28 = (2 ^ (w + 192)).descFactorial 28 :=
  expandCol w 28 spec28 (by decide) (by decide +kernel)

private theorem period28 : 2 ^ 651666240225000 ≡ 1 [MOD 9086380738369043484375] := by
  change 2 ^ 651666240225000 % 9086380738369043484375 = 1 % 9086380738369043484375
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col28 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 9086380738369043484375 (25990745 + 30618000*i - 192) spec28 refs = some (0, 0)) :
    Covered i 28 42567525 := by
  have hs := checkSteps_sound ok (by decide : 0 < 9086380738369043484375) hc
  have hp : wt (word (25990745 + 30618000*i - 192) spec28 / 9086380738369043484375) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand28, Nat.sub_add_cancel (show 192 ≤ 25990745 + 30618000*i by omega)] at hp
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 651666240225000) (d := 9086380738369043484375) (z := 25)
    (ds := spec28) (by omega) (by decide) period28 (by decide +kernel) expand28 (by decide)).2
  rw [show (25990745 + 30618000 * (i + 42567525 * t) - 192) % (651666240225000 + 651666240225000) + 192 =
      25990745 + 30618000 * i by omega]
  exact hp

private def spec29 : List (Bool × ℕ) :=
  [(false, 0),
   (false, 304888344611713860501504000000),
   (true, 6277101735386680763835789422010317739024835051153990352896),
   (false, 2105684281550279072336117759999),
   (true, 6277101735386680763835789420971621035945975331820671696896),
   (false, 1625014498326371300452283596799),
   (true, 6277101735386680763835789422341243441706940702321671114752),
   (false, 354237722035840197377888292863),
   (true, 6277101735386680763835789423093184901044613892583992122752),
   (false, 29891934088703915048808047423),
   (true, 6277101735386680763835789423201257156509942354624517342816),
   (false, 1142413073615783087483702479),
   (true, 6277101735386680763835789423207495558869813814842129515816),
   (false, 21590257290787088602515179),
   (true, 6277101735386680763835789423207664099339484414773427089906),
   (false, 211821088794711294496814),
   (true, 6277101735386680763835789423207666399570167518365090840406),
   (false, 1101911578045922391914),
   (true, 6277101735386680763835789423207666416039699309198339158786),
   (false, 3031400077459516034),
   (true, 6277101735386680763835789423207666416102231201008825029286),
   (false, 4285624815406934),
   (true, 6277101735386680763835789423207666416102355321195807661126),
   (false, 2918785153244),
   (true, 6277101735386680763835789423207666416102355444408153872626),
   (false, 843041744),
   (true, 6277101735386680763835789423207666416102355444464024869990),
   (false, 78560),
   (true, 6277101735386680763835789423207666416102355444464034512490),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand29 (w : ℕ) :
    word w spec29 = (2 ^ (w + 192)).descFactorial 29 :=
  expandCol w 29 spec29 (by decide) (by decide +kernel)

private theorem period29 : 2 ^ 651666240225000 ≡ 1 [MOD 263505041412702261046875] := by
  change 2 ^ 651666240225000 % 263505041412702261046875 = 1 % 263505041412702261046875
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col29 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 263505041412702261046875 (25990745 + 30618000*i - 192) spec29 refs = some (0, 0)) :
    Covered i 29 42567525 := by
  have hs := checkSteps_sound ok (by decide : 0 < 263505041412702261046875) hc
  have hp : wt (word (25990745 + 30618000*i - 192) spec29 / 263505041412702261046875) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand29, Nat.sub_add_cancel (show 192 ≤ 25990745 + 30618000*i by omega)] at hp
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 651666240225000) (d := 263505041412702261046875) (z := 25)
    (ds := spec29) (by omega) (by decide) period29 (by decide +kernel) expand29 (by decide)).2
  rw [show (25990745 + 30618000 * (i + 42567525 * t) - 192) % (651666240225000 + 651666240225000) + 192 =
      25990745 + 30618000 * i by omega]
  exact hp

private def spec31 : List (Bool × ℕ) :=
  [(false, 0),
   (false, 265252859812191058636308480000000),
   (true, 6277101735386680763835788363525905026568495495136879312896),
   (false, 1902893785240928209998216560639999),
   (true, 6277101735386680763835787352415464391507671783597392592896),
   (false, 1547794975254719737111781253119999),
   (true, 6277101735386680763835788571307777910679242941279783100416),
   (false, 360930788158836812805614538878975),
   (true, 6277101735386680763835789301842299741357218921389382410496),
   (false, 33114629767614997850763390570239),
   (true, 6277101735386680763835789415753504944411694744324379355136),
   (false, 1401937624086807501691142239743),
   (true, 6277101735386680763835789422985208992855393381405631436896),
   (false, 30006513636556697864066736799),
   (true, 6277101735386680763835789423204206149991861545786123118896),
   (false, 342563613932937660652700639),
   (true, 6277101735386680763835789423207637218891749820726056711521),
   (false, 2145883249334501452139774),
   (true, 6277101735386680763835789423207666280046546732500711641721),
   (false, 7435941626111727234854),
   (true, 6277101735386680763835789423207666415752754898595976972021),
   (false, 14090257524223082474),
   (true, 6277101735386680763835789423207666416101871105787354980221),
   (false, 14097793282984514),
   (true, 6277101735386680763835789423207666416102355100371326584771),
   (false, 6949189247324),
   (true, 6277101735386680763835789423207666416102355444350025081451),
   (false, 1480321268),
   (true, 6277101735386680763835789423207666416102355444464019881671),
   (false, 103384),
   (true, 6277101735386680763835789423207666416102355444464034512431),
   (false, 0)]

set_option maxRecDepth 4096 in
private theorem expand31 (w : ℕ) :
    word w spec31 = (2 ^ (w + 192)).descFactorial 31 :=
  expandCol w 31 spec31 (by decide) (by decide +kernel)

private theorem period31 : 2 ^ 9774993603375000 ≡ 1 [MOD 122529844256906551386796875] := by
  change 2 ^ 9774993603375000 % 122529844256906551386796875 = 1 % 122529844256906551386796875
  rw [← twoPowMod_eq _ 92 _ (by decide)]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem col31 (i : ℕ) (hi : i ≤ 300) (runs : List Record) (refs : List StepRef)
    (ok : ∀ o ∈ runs, Valid o)
    (hc : checkSteps runs 122529844256906551386796875 (25990745 + 30618000*i - 192) spec31 refs = some (0, 0)) :
    Covered i 31 638512875 := by
  have hs := checkSteps_sound ok (by decide : 0 < 122529844256906551386796875) hc
  have hp : wt (word (25990745 + 30618000*i - 192) spec31 / 122529844256906551386796875) % 2 = 0 :=
    congrArg Prod.snd hs
  rw [expand31, Nat.sub_add_cancel (show 192 ≤ 25990745 + 30618000*i by omega)] at hp
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t
  apply (periodic_column (t := 192) (l := 9774993603375000) (d := 122529844256906551386796875) (z := 26)
    (ds := spec31) (by omega) (by decide) period31 (by decide +kernel) expand31 (by decide)).2
  rw [show (25990745 + 30618000 * (i + 638512875 * t) - 192) % (9774993603375000 + 9774993603375000) + 192 =
      25990745 + 30618000 * i by omega]
  exact hp

private def data10_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 332170553 548249326414716113492 v} :=
  ⟨0, certify 1298054391195577640625 1 332170553 548249326414716113492 0 (by decide +kernel)⟩

private def data10_0 : Record := (1298054391195577640625, 1, 332170553, 548249326414716113492, 0)

private def data10_0_cert : {o : Record // Valid o} :=
  ⟨data10_0, finish data10_0 data10_0_s0.property (by decide +kernel)⟩

private def data10_1_s0 : {v : ℕ // Piece 1298054391195577640625 579532077295995873731 332170553 931113666095726338027 v} :=
  ⟨1, certify 1298054391195577640625 579532077295995873731 332170553 931113666095726338027 1 (by decide +kernel)⟩

private def data10_1 : Record := (1298054391195577640625, 579532077295995873731, 332170553, 931113666095726338027, 1)

private def data10_1_cert : {o : Record // Valid o} :=
  ⟨data10_1, finish data10_1 data10_1_s0.property (by decide +kernel)⟩

private def data10_2_s0 : {v : ℕ // Piece 1298054391195577640625 626419889382374785942 332170553 69025278118792488839 v} :=
  ⟨0, certify 1298054391195577640625 626419889382374785942 332170553 69025278118792488839 0 (by decide +kernel)⟩

private def data10_2 : Record := (1298054391195577640625, 626419889382374785942, 332170553, 69025278118792488839, 0)

private def data10_2_cert : {o : Record // Valid o} :=
  ⟨data10_2, finish data10_2 data10_2_s0.property (by decide +kernel)⟩

private def data10_3_s0 : {v : ℕ // Piece 1298054391195577640625 622993458775321048319 332170553 467212140458418929323 v} :=
  ⟨1, certify 1298054391195577640625 622993458775321048319 332170553 467212140458418929323 1 (by decide +kernel)⟩

private def data10_3 : Record := (1298054391195577640625, 622993458775321048319, 332170553, 467212140458418929323, 1)

private def data10_3_cert : {o : Record // Valid o} :=
  ⟨data10_3, finish data10_3 data10_3_s0.property (by decide +kernel)⟩

private def data10_4_s0 : {v : ℕ // Piece 1298054391195577640625 1102327082282364218653 332170553 105137885747354835026 v} :=
  ⟨0, certify 1298054391195577640625 1102327082282364218653 332170553 105137885747354835026 0 (by decide +kernel)⟩

private def data10_4 : Record := (1298054391195577640625, 1102327082282364218653, 332170553, 105137885747354835026, 0)

private def data10_4_cert : {o : Record // Valid o} :=
  ⟨data10_4, finish data10_4 data10_4_s0.property (by decide +kernel)⟩

private def data10_5_s0 : {v : ℕ // Piece 1298054391195577640625 927149546337850551926 332170553 329884777549547451217 v} :=
  ⟨0, certify 1298054391195577640625 927149546337850551926 332170553 329884777549547451217 0 (by decide +kernel)⟩

private def data10_5 : Record := (1298054391195577640625, 927149546337850551926, 332170553, 329884777549547451217, 0)

private def data10_5_cert : {o : Record // Valid o} :=
  ⟨data10_5, finish data10_5 data10_5_s0.property (by decide +kernel)⟩

private def data10_6_s0 : {v : ℕ // Piece 1298054391195577640625 619745065946010666232 332170553 100664044833550736519 v} :=
  ⟨0, certify 1298054391195577640625 619745065946010666232 332170553 100664044833550736519 0 (by decide +kernel)⟩

private def data10_6 : Record := (1298054391195577640625, 619745065946010666232, 332170553, 100664044833550736519, 0)

private def data10_6_cert : {o : Record // Valid o} :=
  ⟨data10_6, finish data10_6 data10_6_s0.property (by decide +kernel)⟩

private def data10_7_s0 : {v : ℕ // Piece 1298054391195577640625 1157174182960464746474 332170553 782587735188295405333 v} :=
  ⟨0, certify 1298054391195577640625 1157174182960464746474 332170553 782587735188295405333 0 (by decide +kernel)⟩

private def data10_7 : Record := (1298054391195577640625, 1157174182960464746474, 332170553, 782587735188295405333, 0)

private def data10_7_cert : {o : Record // Valid o} :=
  ⟨data10_7, finish data10_7 data10_7_s0.property (by decide +kernel)⟩

private def data10_8_s0 : {v : ℕ // Piece 1298054391195577640625 94783617953686616503 332170553 505335996442331002226 v} :=
  ⟨1, certify 1298054391195577640625 94783617953686616503 332170553 505335996442331002226 1 (by decide +kernel)⟩

private def data10_8 : Record := (1298054391195577640625, 94783617953686616503, 332170553, 505335996442331002226, 1)

private def data10_8_cert : {o : Record // Valid o} :=
  ⟨data10_8, finish data10_8 data10_8_s0.property (by decide +kernel)⟩

private def data10_9_s0 : {v : ℕ // Piece 1298054391195577640625 933258189595385196236 332170553 791605498063974497362 v} :=
  ⟨1, certify 1298054391195577640625 933258189595385196236 332170553 791605498063974497362 1 (by decide +kernel)⟩

private def data10_9 : Record := (1298054391195577640625, 933258189595385196236, 332170553, 791605498063974497362, 1)

private def data10_9_cert : {o : Record // Valid o} :=
  ⟨data10_9, finish data10_9 data10_9_s0.property (by decide +kernel)⟩

private def data10_10_s0 : {v : ℕ // Piece 1298054391195577640625 1078858873563406396777 332170553 733667427930014077784 v} :=
  ⟨1, certify 1298054391195577640625 1078858873563406396777 332170553 733667427930014077784 1 (by decide +kernel)⟩

private def data10_10 : Record := (1298054391195577640625, 1078858873563406396777, 332170553, 733667427930014077784, 1)

private def data10_10_cert : {o : Record // Valid o} :=
  ⟨data10_10, finish data10_10 data10_10_s0.property (by decide +kernel)⟩

private def data10_11_s0 : {v : ℕ // Piece 1298054391195577640625 1062825167845530986414 332170553 1248846944902799097688 v} :=
  ⟨1, certify 1298054391195577640625 1062825167845530986414 332170553 1248846944902799097688 1 (by decide +kernel)⟩

private def data10_11 : Record := (1298054391195577640625, 1062825167845530986414, 332170553, 1248846944902799097688, 1)

private def data10_11_cert : {o : Record // Valid o} :=
  ⟨data10_11, finish data10_11 data10_11_s0.property (by decide +kernel)⟩

private def data10_12_s0 : {v : ℕ // Piece 1298054391195577640625 1072263136508785382563 332170553 128330360631617152496 v} :=
  ⟨0, certify 1298054391195577640625 1072263136508785382563 332170553 128330360631617152496 0 (by decide +kernel)⟩

private def data10_12 : Record := (1298054391195577640625, 1072263136508785382563, 332170553, 128330360631617152496, 0)

private def data10_12_cert : {o : Record // Valid o} :=
  ⟨data10_12, finish data10_12 data10_12_s0.property (by decide +kernel)⟩

private def data10_13_s0 : {v : ℕ // Piece 1298054391195577640625 1090081240608145514801 332170553 1286053635053828795092 v} :=
  ⟨1, certify 1298054391195577640625 1090081240608145514801 332170553 1286053635053828795092 1 (by decide +kernel)⟩

private def data10_13 : Record := (1298054391195577640625, 1090081240608145514801, 332170553, 1286053635053828795092, 1)

private def data10_13_cert : {o : Record // Valid o} :=
  ⟨data10_13, finish data10_13 data10_13_s0.property (by decide +kernel)⟩

private def data10_14_s0 : {v : ℕ // Piece 1298054391195577640625 518132677161418060732 332170553 774910790472896143019 v} :=
  ⟨1, certify 1298054391195577640625 518132677161418060732 332170553 774910790472896143019 1 (by decide +kernel)⟩

private def data10_14 : Record := (1298054391195577640625, 518132677161418060732, 332170553, 774910790472896143019, 1)

private def data10_14_cert : {o : Record // Valid o} :=
  ⟨data10_14, finish data10_14 data10_14_s0.property (by decide +kernel)⟩

private def data10_15_s0 : {v : ℕ // Piece 1298054391195577640625 1106013007814821167599 332170553 1250805513238379255083 v} :=
  ⟨1, certify 1298054391195577640625 1106013007814821167599 332170553 1250805513238379255083 1 (by decide +kernel)⟩

private def data10_15 : Record := (1298054391195577640625, 1106013007814821167599, 332170553, 1250805513238379255083, 1)

private def data10_15_cert : {o : Record // Valid o} :=
  ⟨data10_15, finish data10_15 data10_15_s0.property (by decide +kernel)⟩

private def data10_16_s0 : {v : ℕ // Piece 1298054391195577640625 328041027831749138248 332170553 1093239101407700682641 v} :=
  ⟨1, certify 1298054391195577640625 328041027831749138248 332170553 1093239101407700682641 1 (by decide +kernel)⟩

private def data10_16 : Record := (1298054391195577640625, 328041027831749138248, 332170553, 1093239101407700682641, 1)

private def data10_16_cert : {o : Record // Valid o} :=
  ⟨data10_16, finish data10_16 data10_16_s0.property (by decide +kernel)⟩

private def data10_17_s0 : {v : ℕ // Piece 1298054391195577640625 643518507032523788456 332170553 887954496352721635852 v} :=
  ⟨0, certify 1298054391195577640625 643518507032523788456 332170553 887954496352721635852 0 (by decide +kernel)⟩

private def data10_17 : Record := (1298054391195577640625, 643518507032523788456, 332170553, 887954496352721635852, 0)

private def data10_17_cert : {o : Record // Valid o} :=
  ⟨data10_17, finish data10_17 data10_17_s0.property (by decide +kernel)⟩

private def data10_18_s0 : {v : ℕ // Piece 1298054391195577640625 512215206802101547317 332170553 918396793353078913464 v} :=
  ⟨0, certify 1298054391195577640625 512215206802101547317 332170553 918396793353078913464 0 (by decide +kernel)⟩

private def data10_18 : Record := (1298054391195577640625, 512215206802101547317, 332170553, 918396793353078913464, 0)

private def data10_18_cert : {o : Record // Valid o} :=
  ⟨data10_18, finish data10_18 data10_18_s0.property (by decide +kernel)⟩

private def data10_19_s0 : {v : ℕ // Piece 1298054391195577640625 114860592610121269944 332170553 184047157910652734448 v} :=
  ⟨1, certify 1298054391195577640625 114860592610121269944 332170553 184047157910652734448 1 (by decide +kernel)⟩

private def data10_19 : Record := (1298054391195577640625, 114860592610121269944, 332170553, 184047157910652734448, 1)

private def data10_19_cert : {o : Record // Valid o} :=
  ⟨data10_19, finish data10_19 data10_19_s0.property (by decide +kernel)⟩

private def data10_20_s0 : {v : ℕ // Piece 1298054391195577640625 480859138689272452782 332170553 19744028433720900369 v} :=
  ⟨1, certify 1298054391195577640625 480859138689272452782 332170553 19744028433720900369 1 (by decide +kernel)⟩

private def data10_20 : Record := (1298054391195577640625, 480859138689272452782, 332170553, 19744028433720900369, 1)

private def data10_20_cert : {o : Record // Valid o} :=
  ⟨data10_20, finish data10_20 data10_20_s0.property (by decide +kernel)⟩

private def data10_21_s0 : {v : ℕ // Piece 1298054391195577640625 1240895918732496033600 332170553 127598583766359846825 v} :=
  ⟨1, certify 1298054391195577640625 1240895918732496033600 332170553 127598583766359846825 1 (by decide +kernel)⟩

private def data10_21 : Record := (1298054391195577640625, 1240895918732496033600, 332170553, 127598583766359846825, 1)

private def data10_21_cert : {o : Record // Valid o} :=
  ⟨data10_21, finish data10_21 data10_21_s0.property (by decide +kernel)⟩

private def data10_22_s0 : {v : ℕ // Piece 1298054391195577640625 944519517942130660500 332170553 415121302310837137875 v} :=
  ⟨0, certify 1298054391195577640625 944519517942130660500 332170553 415121302310837137875 0 (by decide +kernel)⟩

private def data10_22 : Record := (1298054391195577640625, 944519517942130660500, 332170553, 415121302310837137875, 0)

private def data10_22_cert : {o : Record // Valid o} :=
  ⟨data10_22, finish data10_22 data10_22_s0.property (by decide +kernel)⟩

private def data10_23_s0 : {v : ℕ // Piece 1298054391195577640625 521524531453571572500 332170553 1039051032602335357500 v} :=
  ⟨0, certify 1298054391195577640625 521524531453571572500 332170553 1039051032602335357500 0 (by decide +kernel)⟩

private def data10_23 : Record := (1298054391195577640625, 521524531453571572500, 332170553, 1039051032602335357500, 0)

private def data10_23_cert : {o : Record // Valid o} :=
  ⟨data10_23, finish data10_23 data10_23_s0.property (by decide +kernel)⟩

private def data10_24_s0 : {v : ℕ // Piece 1298054391195577640625 842845910175358464375 332170553 645764822816085472500 v} :=
  ⟨1, certify 1298054391195577640625 842845910175358464375 332170553 645764822816085472500 1 (by decide +kernel)⟩

private def data10_24 : Record := (1298054391195577640625, 842845910175358464375, 332170553, 645764822816085472500, 1)

private def data10_24_cert : {o : Record // Valid o} :=
  ⟨data10_24, finish data10_24 data10_24_s0.property (by decide +kernel)⟩

private def data10_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 332170553 192304354251196687500 v} :=
  ⟨0, certify 1298054391195577640625 1249978302632778468750 332170553 192304354251196687500 0 (by decide +kernel)⟩

private def data10_25 : Record := (1298054391195577640625, 1249978302632778468750, 332170553, 192304354251196687500, 0)

private def data10_25_cert : {o : Record // Valid o} :=
  ⟨data10_25, finish data10_25 data10_25_s0.property (by decide +kernel)⟩


private def runs10 : List Record := [data10_0, data10_1, data10_2, data10_3, data10_4, data10_5, data10_6, data10_7, data10_8, data10_9, data10_10, data10_11, data10_12, data10_13, data10_14, data10_15, data10_16, data10_17, data10_18, data10_19, data10_20, data10_21, data10_22, data10_23, data10_24, data10_25]

private lemma cert10 : ∀ o ∈ runs10, Valid o :=
  valid_cons (o := data10_0) data10_0_cert.property (
    valid_cons (o := data10_1) data10_1_cert.property (
    valid_cons (o := data10_2) data10_2_cert.property (
    valid_cons (o := data10_3) data10_3_cert.property (
    valid_cons (o := data10_4) data10_4_cert.property (
    valid_cons (o := data10_5) data10_5_cert.property (
    valid_cons (o := data10_6) data10_6_cert.property (
    valid_cons (o := data10_7) data10_7_cert.property (
    valid_cons (o := data10_8) data10_8_cert.property (
    valid_cons (o := data10_9) data10_9_cert.property (
    valid_cons (o := data10_10) data10_10_cert.property (
    valid_cons (o := data10_11) data10_11_cert.property (
    valid_cons (o := data10_12) data10_12_cert.property (
    valid_cons (o := data10_13) data10_13_cert.property (
    valid_cons (o := data10_14) data10_14_cert.property (
    valid_cons (o := data10_15) data10_15_cert.property (
    valid_cons (o := data10_16) data10_16_cert.property (
    valid_cons (o := data10_17) data10_17_cert.property (
    valid_cons (o := data10_18) data10_18_cert.property (
    valid_cons (o := data10_19) data10_19_cert.property (
    valid_cons (o := data10_20) data10_20_cert.property (
    valid_cons (o := data10_21) data10_21_cert.property (
    valid_cons (o := data10_22) data10_22_cert.property (
    valid_cons (o := data10_23) data10_23_cert.property (
    valid_cons (o := data10_24) data10_24_cert.property (
    valid_cons (o := data10_25) data10_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row10 : Covered 10 27 6081075 :=
  col27 10 (by decide) runs10 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert10 (by decide +kernel)

private def data18_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 577114553 588268236828434599742 v} :=
  ⟨0, certify 1298054391195577640625 1 577114553 588268236828434599742 0 (by decide +kernel)⟩

private def data18_0 : Record := (1298054391195577640625, 1, 577114553, 588268236828434599742, 0)

private def data18_0_cert : {o : Record // Valid o} :=
  ⟨data18_0, finish data18_0 data18_0_s0.property (by decide +kernel)⟩

private def data18_1_s0 : {v : ℕ // Piece 1298054391195577640625 917052664602672397481 577114553 582616806166955034277 v} :=
  ⟨0, certify 1298054391195577640625 917052664602672397481 577114553 582616806166955034277 0 (by decide +kernel)⟩

private def data18_1 : Record := (1298054391195577640625, 917052664602672397481, 577114553, 582616806166955034277, 0)

private def data18_1_cert : {o : Record // Valid o} :=
  ⟨data18_1, finish data18_1 data18_1_s0.property (by decide +kernel)⟩

private def data18_2_s0 : {v : ℕ // Piece 1298054391195577640625 961591612185772891567 577114553 239349430387578003839 v} :=
  ⟨1, certify 1298054391195577640625 961591612185772891567 577114553 239349430387578003839 1 (by decide +kernel)⟩

private def data18_2 : Record := (1298054391195577640625, 961591612185772891567, 577114553, 239349430387578003839, 1)

private def data18_2_cert : {o : Record // Valid o} :=
  ⟨data18_2, finish data18_2 data18_2_s0.property (by decide +kernel)⟩

private def data18_3_s0 : {v : ℕ // Piece 1298054391195577640625 350143485565212378944 577114553 715657585122945413698 v} :=
  ⟨0, certify 1298054391195577640625 350143485565212378944 577114553 715657585122945413698 0 (by decide +kernel)⟩

private def data18_3 : Record := (1298054391195577640625, 350143485565212378944, 577114553, 715657585122945413698, 0)

private def data18_3_cert : {o : Record // Valid o} :=
  ⟨data18_3, finish data18_3 data18_3_s0.property (by decide +kernel)⟩

private def data18_4_s0 : {v : ℕ // Piece 1298054391195577640625 709061257869527843653 577114553 1282153480913724543776 v} :=
  ⟨1, certify 1298054391195577640625 709061257869527843653 577114553 1282153480913724543776 1 (by decide +kernel)⟩

private def data18_4 : Record := (1298054391195577640625, 709061257869527843653, 577114553, 1282153480913724543776, 1)

private def data18_4_cert : {o : Record // Valid o} :=
  ⟨data18_4, finish data18_4 data18_4_s0.property (by decide +kernel)⟩

private def data18_5_s0 : {v : ℕ // Piece 1298054391195577640625 789540651800041482551 577114553 630039468819944539342 v} :=
  ⟨0, certify 1298054391195577640625 789540651800041482551 577114553 630039468819944539342 0 (by decide +kernel)⟩

private def data18_5 : Record := (1298054391195577640625, 789540651800041482551, 577114553, 630039468819944539342, 0)

private def data18_5_cert : {o : Record // Valid o} :=
  ⟨data18_5, finish data18_5 data18_5_s0.property (by decide +kernel)⟩

private def data18_6_s0 : {v : ℕ // Piece 1298054391195577640625 889913959685934594982 577114553 1000828210089160991519 v} :=
  ⟨1, certify 1298054391195577640625 889913959685934594982 577114553 1000828210089160991519 1 (by decide +kernel)⟩

private def data18_6 : Record := (1298054391195577640625, 889913959685934594982, 577114553, 1000828210089160991519, 1)

private def data18_6_cert : {o : Record // Valid o} :=
  ⟨data18_6, finish data18_6 data18_6_s0.property (by decide +kernel)⟩

private def data18_7_s0 : {v : ℕ // Piece 1298054391195577640625 18114092078434554599 577114553 1244752415651767641583 v} :=
  ⟨0, certify 1298054391195577640625 18114092078434554599 577114553 1244752415651767641583 0 (by decide +kernel)⟩

private def data18_7 : Record := (1298054391195577640625, 18114092078434554599, 577114553, 1244752415651767641583, 0)

private def data18_7_cert : {o : Record // Valid o} :=
  ⟨data18_7, finish data18_7 data18_7_s0.property (by decide +kernel)⟩

private def data18_8_s0 : {v : ℕ // Piece 1298054391195577640625 1153737878418451655878 577114553 480945676778029786601 v} :=
  ⟨1, certify 1298054391195577640625 1153737878418451655878 577114553 480945676778029786601 1 (by decide +kernel)⟩

private def data18_8 : Record := (1298054391195577640625, 1153737878418451655878, 577114553, 480945676778029786601, 1)

private def data18_8_cert : {o : Record // Valid o} :=
  ⟨data18_8, finish data18_8 data18_8_s0.property (by decide +kernel)⟩

private def data18_9_s0 : {v : ℕ // Piece 1298054391195577640625 303451197357652511861 577114553 1251635737272447555487 v} :=
  ⟨1, certify 1298054391195577640625 303451197357652511861 577114553 1251635737272447555487 1 (by decide +kernel)⟩

private def data18_9 : Record := (1298054391195577640625, 303451197357652511861, 577114553, 1251635737272447555487, 1)

private def data18_9_cert : {o : Record // Valid o} :=
  ⟨data18_9, finish data18_9 data18_9_s0.property (by decide +kernel)⟩

private def data18_10_s0 : {v : ℕ // Piece 1298054391195577640625 86079122661109539277 577114553 222499369306624410284 v} :=
  ⟨0, certify 1298054391195577640625 86079122661109539277 577114553 222499369306624410284 0 (by decide +kernel)⟩

private def data18_10 : Record := (1298054391195577640625, 86079122661109539277, 577114553, 222499369306624410284, 0)

private def data18_10_cert : {o : Record // Valid o} :=
  ⟨data18_10, finish data18_10 data18_10_s0.property (by decide +kernel)⟩

private def data18_11_s0 : {v : ℕ // Piece 1298054391195577640625 127029332532690609539 577114553 284149948079358592063 v} :=
  ⟨1, certify 1298054391195577640625 127029332532690609539 577114553 284149948079358592063 1 (by decide +kernel)⟩

private def data18_11 : Record := (1298054391195577640625, 127029332532690609539, 577114553, 284149948079358592063, 1)

private def data18_11_cert : {o : Record // Valid o} :=
  ⟨data18_11, finish data18_11 data18_11_s0.property (by decide +kernel)⟩

private def data18_12_s0 : {v : ℕ // Piece 1298054391195577640625 1195491919289051670688 577114553 635431792884627121871 v} :=
  ⟨0, certify 1298054391195577640625 1195491919289051670688 577114553 635431792884627121871 0 (by decide +kernel)⟩

private def data18_12 : Record := (1298054391195577640625, 1195491919289051670688, 577114553, 635431792884627121871, 0)

private def data18_12_cert : {o : Record // Valid o} :=
  ⟨data18_12, finish data18_12 data18_12_s0.property (by decide +kernel)⟩

private def data18_13_s0 : {v : ℕ // Piece 1298054391195577640625 1190189129446913324801 577114553 180612044986895926342 v} :=
  ⟨1, certify 1298054391195577640625 1190189129446913324801 577114553 180612044986895926342 1 (by decide +kernel)⟩

private def data18_13 : Record := (1298054391195577640625, 1190189129446913324801, 577114553, 180612044986895926342, 1)

private def data18_13_cert : {o : Record // Valid o} :=
  ⟨data18_13, finish data18_13 data18_13_s0.property (by decide +kernel)⟩

private def data18_14_s0 : {v : ℕ // Piece 1298054391195577640625 1252694112997980770107 577114553 175853506429985324894 v} :=
  ⟨0, certify 1298054391195577640625 1252694112997980770107 577114553 175853506429985324894 0 (by decide +kernel)⟩

private def data18_14 : Record := (1298054391195577640625, 1252694112997980770107, 577114553, 175853506429985324894, 0)

private def data18_14_cert : {o : Record // Valid o} :=
  ⟨data18_14, finish data18_14 data18_14_s0.property (by decide +kernel)⟩

private def data18_15_s0 : {v : ℕ // Piece 1298054391195577640625 483240720401802299474 577114553 279477934076507448208 v} :=
  ⟨1, certify 1298054391195577640625 483240720401802299474 577114553 279477934076507448208 1 (by decide +kernel)⟩

private def data18_15 : Record := (1298054391195577640625, 483240720401802299474, 577114553, 279477934076507448208, 1)

private def data18_15_cert : {o : Record // Valid o} :=
  ⟨data18_15, finish data18_15 data18_15_s0.property (by decide +kernel)⟩

private def data18_16_s0 : {v : ℕ // Piece 1298054391195577640625 87507999637517865748 577114553 1212323095049364983891 v} :=
  ⟨0, certify 1298054391195577640625 87507999637517865748 577114553 1212323095049364983891 0 (by decide +kernel)⟩

private def data18_16 : Record := (1298054391195577640625, 87507999637517865748, 577114553, 1212323095049364983891, 0)

private def data18_16_cert : {o : Record // Valid o} :=
  ⟨data18_16, finish data18_16 data18_16_s0.property (by decide +kernel)⟩

private def data18_17_s0 : {v : ℕ // Piece 1298054391195577640625 725623817534580505331 577114553 695495867618485396477 v} :=
  ⟨0, certify 1298054391195577640625 725623817534580505331 577114553 695495867618485396477 0 (by decide +kernel)⟩

private def data18_17 : Record := (1298054391195577640625, 725623817534580505331, 577114553, 695495867618485396477, 0)

private def data18_17_cert : {o : Record // Valid o} :=
  ⟨data18_17, finish data18_17 data18_17_s0.property (by decide +kernel)⟩

private def data18_18_s0 : {v : ℕ // Piece 1298054391195577640625 402873104302522848567 577114553 1238472911588042629089 v} :=
  ⟨0, certify 1298054391195577640625 402873104302522848567 577114553 1238472911588042629089 0 (by decide +kernel)⟩

private def data18_18 : Record := (1298054391195577640625, 402873104302522848567, 577114553, 1238472911588042629089, 0)

private def data18_18_cert : {o : Record // Valid o} :=
  ⟨data18_18, finish data18_18 data18_18_s0.property (by decide +kernel)⟩

private def data18_19_s0 : {v : ℕ // Piece 1298054391195577640625 563202955034371313694 577114553 465328547629589841948 v} :=
  ⟨0, certify 1298054391195577640625 563202955034371313694 577114553 465328547629589841948 0 (by decide +kernel)⟩

private def data18_19 : Record := (1298054391195577640625, 563202955034371313694, 577114553, 465328547629589841948, 0)

private def data18_19_cert : {o : Record // Valid o} :=
  ⟨data18_19, finish data18_19 data18_19_s0.property (by decide +kernel)⟩

private def data18_20_s0 : {v : ℕ // Piece 1298054391195577640625 557940667658865725907 577114553 247916991173959040994 v} :=
  ⟨1, certify 1298054391195577640625 557940667658865725907 577114553 247916991173959040994 1 (by decide +kernel)⟩

private def data18_20 : Record := (1298054391195577640625, 557940667658865725907, 577114553, 247916991173959040994, 1)

private def data18_20_cert : {o : Record // Valid o} :=
  ⟨data18_20, finish data18_20 data18_20_s0.property (by decide +kernel)⟩

private def data18_21_s0 : {v : ℕ // Piece 1298054391195577640625 448069577726015002350 577114553 100648577294940565575 v} :=
  ⟨0, certify 1298054391195577640625 448069577726015002350 577114553 100648577294940565575 0 (by decide +kernel)⟩

private def data18_21 : Record := (1298054391195577640625, 448069577726015002350, 577114553, 100648577294940565575, 0)

private def data18_21_cert : {o : Record // Valid o} :=
  ⟨data18_21, finish data18_21 data18_21_s0.property (by decide +kernel)⟩

private def data18_22_s0 : {v : ℕ // Piece 1298054391195577640625 948353410076140098000 577114553 565883472404090606625 v} :=
  ⟨0, certify 1298054391195577640625 948353410076140098000 577114553 565883472404090606625 0 (by decide +kernel)⟩

private def data18_22 : Record := (1298054391195577640625, 948353410076140098000, 577114553, 565883472404090606625, 0)

private def data18_22_cert : {o : Record // Valid o} :=
  ⟨data18_22, finish data18_22 data18_22_s0.property (by decide +kernel)⟩

private def data18_23_s0 : {v : ℕ // Piece 1298054391195577640625 1016040235974112400625 577114553 418242410726189529375 v} :=
  ⟨1, certify 1298054391195577640625 1016040235974112400625 577114553 418242410726189529375 1 (by decide +kernel)⟩

private def data18_23 : Record := (1298054391195577640625, 1016040235974112400625, 577114553, 418242410726189529375, 1)

private def data18_23_cert : {o : Record // Valid o} :=
  ⟨data18_23, finish data18_23 data18_23_s0.property (by decide +kernel)⟩

private def data18_24_s0 : {v : ℕ // Piece 1298054391195577640625 447785878072356573750 577114553 645764822816085472500 v} :=
  ⟨0, certify 1298054391195577640625 447785878072356573750 577114553 645764822816085472500 0 (by decide +kernel)⟩

private def data18_24 : Record := (1298054391195577640625, 447785878072356573750, 577114553, 645764822816085472500, 0)

private def data18_24_cert : {o : Record // Valid o} :=
  ⟨data18_24, finish data18_24 data18_24_s0.property (by decide +kernel)⟩

private def data18_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 577114553 192304354251196687500 v} :=
  ⟨0, certify 1298054391195577640625 1249978302632778468750 577114553 192304354251196687500 0 (by decide +kernel)⟩

private def data18_25 : Record := (1298054391195577640625, 1249978302632778468750, 577114553, 192304354251196687500, 0)

private def data18_25_cert : {o : Record // Valid o} :=
  ⟨data18_25, finish data18_25 data18_25_s0.property (by decide +kernel)⟩


private def runs18 : List Record := [data18_0, data18_1, data18_2, data18_3, data18_4, data18_5, data18_6, data18_7, data18_8, data18_9, data18_10, data18_11, data18_12, data18_13, data18_14, data18_15, data18_16, data18_17, data18_18, data18_19, data18_20, data18_21, data18_22, data18_23, data18_24, data18_25]

private lemma cert18 : ∀ o ∈ runs18, Valid o :=
  valid_cons (o := data18_0) data18_0_cert.property (
    valid_cons (o := data18_1) data18_1_cert.property (
    valid_cons (o := data18_2) data18_2_cert.property (
    valid_cons (o := data18_3) data18_3_cert.property (
    valid_cons (o := data18_4) data18_4_cert.property (
    valid_cons (o := data18_5) data18_5_cert.property (
    valid_cons (o := data18_6) data18_6_cert.property (
    valid_cons (o := data18_7) data18_7_cert.property (
    valid_cons (o := data18_8) data18_8_cert.property (
    valid_cons (o := data18_9) data18_9_cert.property (
    valid_cons (o := data18_10) data18_10_cert.property (
    valid_cons (o := data18_11) data18_11_cert.property (
    valid_cons (o := data18_12) data18_12_cert.property (
    valid_cons (o := data18_13) data18_13_cert.property (
    valid_cons (o := data18_14) data18_14_cert.property (
    valid_cons (o := data18_15) data18_15_cert.property (
    valid_cons (o := data18_16) data18_16_cert.property (
    valid_cons (o := data18_17) data18_17_cert.property (
    valid_cons (o := data18_18) data18_18_cert.property (
    valid_cons (o := data18_19) data18_19_cert.property (
    valid_cons (o := data18_20) data18_20_cert.property (
    valid_cons (o := data18_21) data18_21_cert.property (
    valid_cons (o := data18_22) data18_22_cert.property (
    valid_cons (o := data18_23) data18_23_cert.property (
    valid_cons (o := data18_24) data18_24_cert.property (
    valid_cons (o := data18_25) data18_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row18 : Covered 18 27 6081075 :=
  col27 18 (by decide) runs18 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert18 (by decide +kernel)

private def data30_0_s0 : {v : ℕ // Piece 48076088562799171875 1 944530553 33758774733231610367 v} :=
  ⟨1, certify 48076088562799171875 1 944530553 33758774733231610367 1 (by decide +kernel)⟩

private def data30_0 : Record := (48076088562799171875, 1, 944530553, 33758774733231610367, 1)

private def data30_0_cert : {o : Record // Valid o} :=
  ⟨data30_0, finish data30_0 data30_0_s0.property (by decide +kernel)⟩

private def data30_1_s0 : {v : ℕ // Piece 48076088562799171875 27036712521389495632 944530553 9522123603783760694 v} :=
  ⟨1, certify 48076088562799171875 27036712521389495632 944530553 9522123603783760694 1 (by decide +kernel)⟩

private def data30_1 : Record := (48076088562799171875, 27036712521389495632, 944530553, 9522123603783760694, 1)

private def data30_1_cert : {o : Record // Valid o} :=
  ⟨data30_1, finish data30_1 data30_1_s0.property (by decide +kernel)⟩

private def data30_2_s0 : {v : ℕ // Piece 48076088562799171875 40459369223164006749 944530553 44262455968485210633 v} :=
  ⟨1, certify 48076088562799171875 40459369223164006749 944530553 44262455968485210633 1 (by decide +kernel)⟩

private def data30_2 : Record := (48076088562799171875, 40459369223164006749, 944530553, 44262455968485210633, 1)

private def data30_2_cert : {o : Record // Valid o} :=
  ⟨data30_2, finish data30_2 data30_2_s0.property (by decide +kernel)⟩

private def data30_3_s0 : {v : ℕ // Piece 48076088562799171875 21884163055782448793 944530553 37055724652136374531 v} :=
  ⟨0, certify 48076088562799171875 21884163055782448793 944530553 37055724652136374531 0 (by decide +kernel)⟩

private def data30_3 : Record := (48076088562799171875, 21884163055782448793, 944530553, 37055724652136374531, 0)

private def data30_3_cert : {o : Record // Valid o} :=
  ⟨data30_3, finish data30_3 data30_3_s0.property (by decide +kernel)⟩

private def data30_4_s0 : {v : ℕ // Piece 48076088562799171875 27627109142158762271 944530553 41713011107710610332 v} :=
  ⟨1, certify 48076088562799171875 27627109142158762271 944530553 41713011107710610332 1 (by decide +kernel)⟩

private def data30_4 : Record := (48076088562799171875, 27627109142158762271, 944530553, 41713011107710610332, 1)

private def data30_4_cert : {o : Record // Valid o} :=
  ⟨data30_4, finish data30_4 data30_4_s0.property (by decide +kernel)⟩

private def data30_5_s0 : {v : ℕ // Piece 48076088562799171875 23235271335034236597 944530553 33784912361939704224 v} :=
  ⟨1, certify 48076088562799171875 23235271335034236597 944530553 33784912361939704224 1 (by decide +kernel)⟩

private def data30_5 : Record := (48076088562799171875, 23235271335034236597, 944530553, 33784912361939704224, 1)

private def data30_5_cert : {o : Record // Valid o} :=
  ⟨data30_5, finish data30_5 data30_5_s0.property (by decide +kernel)⟩

private def data30_6_s0 : {v : ℕ // Piece 48076088562799171875 3414253856325905254 944530553 37647951757168011968 v} :=
  ⟨0, certify 48076088562799171875 3414253856325905254 944530553 37647951757168011968 0 (by decide +kernel)⟩

private def data30_6 : Record := (48076088562799171875, 3414253856325905254, 944530553, 37647951757168011968, 0)

private def data30_6_cert : {o : Record // Valid o} :=
  ⟨data30_6, finish data30_6 data30_6_s0.property (by decide +kernel)⟩

private def data30_7_s0 : {v : ℕ // Piece 48076088562799171875 31836434794973795578 944530553 3017162183690150876 v} :=
  ⟨0, certify 48076088562799171875 31836434794973795578 944530553 3017162183690150876 0 (by decide +kernel)⟩

private def data30_7 : Record := (48076088562799171875, 31836434794973795578, 944530553, 3017162183690150876, 0)

private def data30_7_cert : {o : Record // Valid o} :=
  ⟨data30_7, finish data30_7 data30_7_s0.property (by decide +kernel)⟩

private def data30_8_s0 : {v : ℕ // Piece 48076088562799171875 13331152497840032781 944530553 38910131349347612502 v} :=
  ⟨0, certify 48076088562799171875 13331152497840032781 944530553 38910131349347612502 0 (by decide +kernel)⟩

private def data30_8 : Record := (48076088562799171875, 13331152497840032781, 944530553, 38910131349347612502, 0)

private def data30_8_cert : {o : Record // Valid o} :=
  ⟨data30_8, finish data30_8 data30_8_s0.property (by decide +kernel)⟩

private def data30_9_s0 : {v : ℕ // Piece 48076088562799171875 13664720162845548542 944530553 13387182317019622414 v} :=
  ⟨1, certify 48076088562799171875 13664720162845548542 944530553 13387182317019622414 1 (by decide +kernel)⟩

private def data30_9 : Record := (48076088562799171875, 13664720162845548542, 944530553, 13387182317019622414, 1)

private def data30_9_cert : {o : Record // Valid o} :=
  ⟨data30_9, finish data30_9 data30_9_s0.property (by decide +kernel)⟩

private def data30_10_s0 : {v : ℕ // Piece 48076088562799171875 16136963083595405744 944530553 46284729148167654298 v} :=
  ⟨1, certify 48076088562799171875 16136963083595405744 944530553 46284729148167654298 1 (by decide +kernel)⟩

private def data30_10 : Record := (48076088562799171875, 16136963083595405744, 944530553, 46284729148167654298, 1)

private def data30_10_cert : {o : Record // Valid o} :=
  ⟨data30_10, finish data30_10 data30_10_s0.property (by decide +kernel)⟩

private def data30_11_s0 : {v : ℕ // Piece 48076088562799171875 3040552066991429508 944530553 3927778094427040686 v} :=
  ⟨1, certify 48076088562799171875 3040552066991429508 944530553 3927778094427040686 1 (by decide +kernel)⟩

private def data30_11 : Record := (48076088562799171875, 3040552066991429508, 944530553, 3927778094427040686, 1)

private def data30_11_cert : {o : Record // Valid o} :=
  ⟨data30_11, finish data30_11 data30_11_s0.property (by decide +kernel)⟩

private def data30_12_s0 : {v : ℕ // Piece 48076088562799171875 24422716837679074771 944530553 15163352792896766582 v} :=
  ⟨1, certify 48076088562799171875 24422716837679074771 944530553 15163352792896766582 1 (by decide +kernel)⟩

private def data30_12 : Record := (48076088562799171875, 24422716837679074771, 944530553, 15163352792896766582, 1)

private def data30_12_cert : {o : Record // Valid o} :=
  ⟨data30_12, finish data30_12 data30_12_s0.property (by decide +kernel)⟩

private def data30_13_s0 : {v : ℕ // Piece 48076088562799171875 46027263812388999472 944530553 45439781367532241849 v} :=
  ⟨0, certify 48076088562799171875 46027263812388999472 944530553 45439781367532241849 0 (by decide +kernel)⟩

private def data30_13 : Record := (48076088562799171875, 46027263812388999472, 944530553, 45439781367532241849, 0)

private def data30_13_cert : {o : Record // Valid o} :=
  ⟨data30_13, finish data30_13 data30_13_s0.property (by decide +kernel)⟩

private def data30_14_s0 : {v : ℕ // Piece 48076088562799171875 32284469550051609504 944530553 35423290096812502968 v} :=
  ⟨0, certify 48076088562799171875 32284469550051609504 944530553 35423290096812502968 0 (by decide +kernel)⟩

private def data30_14 : Record := (48076088562799171875, 32284469550051609504, 944530553, 35423290096812502968, 0)

private def data30_14_cert : {o : Record // Valid o} :=
  ⟨data30_14, finish data30_14 data30_14_s0.property (by decide +kernel)⟩

private def data30_15_s0 : {v : ℕ // Piece 48076088562799171875 40449421683352274078 944530553 28813242147437291626 v} :=
  ⟨1, certify 48076088562799171875 40449421683352274078 944530553 28813242147437291626 1 (by decide +kernel)⟩

private def data30_15 : Record := (48076088562799171875, 40449421683352274078, 944530553, 28813242147437291626, 1)

private def data30_15_cert : {o : Record // Valid o} :=
  ⟨data30_15, finish data30_15 data30_15_s0.property (by decide +kernel)⟩

private def data30_16_s0 : {v : ℕ // Piece 48076088562799171875 4995474668299926776 944530553 33106543462554268042 v} :=
  ⟨1, certify 48076088562799171875 4995474668299926776 944530553 33106543462554268042 1 (by decide +kernel)⟩

private def data30_16 : Record := (48076088562799171875, 4995474668299926776, 944530553, 33106543462554268042, 1)

private def data30_16_cert : {o : Record // Valid o} :=
  ⟨data30_16, finish data30_16 data30_16_s0.property (by decide +kernel)⟩

private def data30_17_s0 : {v : ℕ // Piece 48076088562799171875 20277750487662794007 944530553 22825413711067795569 v} :=
  ⟨1, certify 48076088562799171875 20277750487662794007 944530553 22825413711067795569 1 (by decide +kernel)⟩

private def data30_17 : Record := (48076088562799171875, 20277750487662794007, 944530553, 22825413711067795569, 1)

private def data30_17_cert : {o : Record // Valid o} :=
  ⟨data30_17, finish data30_17 data30_17_s0.property (by decide +kernel)⟩

private def data30_18_s0 : {v : ℕ // Piece 48076088562799171875 19856958148939428999 944530553 47246021176385551383 v} :=
  ⟨0, certify 48076088562799171875 19856958148939428999 944530553 47246021176385551383 0 (by decide +kernel)⟩

private def data30_18 : Record := (48076088562799171875, 19856958148939428999, 944530553, 47246021176385551383, 0)

private def data30_18_cert : {o : Record // Valid o} :=
  ⟨data30_18, finish data30_18 data30_18_s0.property (by decide +kernel)⟩

private def data30_19_s0 : {v : ℕ // Piece 48076088562799171875 46341398923861783293 944530553 21201933232073307906 v} :=
  ⟨0, certify 48076088562799171875 46341398923861783293 944530553 21201933232073307906 0 (by decide +kernel)⟩

private def data30_19 : Record := (48076088562799171875, 46341398923861783293, 944530553, 21201933232073307906, 0)

private def data30_19_cert : {o : Record // Valid o} :=
  ⟨data30_19, finish data30_19 data30_19_s0.property (by decide +kernel)⟩

private def data30_20_s0 : {v : ℕ // Piece 48076088562799171875 23329394025650477775 944530553 28360735853415343425 v} :=
  ⟨0, certify 48076088562799171875 23329394025650477775 944530553 28360735853415343425 0 (by decide +kernel)⟩

private def data30_20 : Record := (48076088562799171875, 23329394025650477775, 944530553, 28360735853415343425, 0)

private def data30_20_cert : {o : Record // Valid o} :=
  ⟨data30_20, finish data30_20 data30_20_s0.property (by decide +kernel)⟩

private def data30_21_s0 : {v : ℕ // Piece 48076088562799171875 15893370731968502625 944530553 30475547491945525875 v} :=
  ⟨0, certify 48076088562799171875 15893370731968502625 944530553 30475547491945525875 0 (by decide +kernel)⟩

private def data30_21 : Record := (48076088562799171875, 15893370731968502625, 944530553, 30475547491945525875, 0)

private def data30_21_cert : {o : Record // Valid o} :=
  ⟨data30_21, finish data30_21 data30_21_s0.property (by decide +kernel)⟩

private def data30_22_s0 : {v : ℕ // Piece 48076088562799171875 40013790031053838125 944530553 22963216403642248125 v} :=
  ⟨0, certify 48076088562799171875 40013790031053838125 944530553 22963216403642248125 0 (by decide +kernel)⟩

private def data30_22 : Record := (48076088562799171875, 40013790031053838125, 944530553, 22963216403642248125, 0)

private def data30_22_cert : {o : Record // Valid o} :=
  ⟨data30_22, finish data30_22 data30_22_s0.property (by decide +kernel)⟩

private def data30_23_s0 : {v : ℕ // Piece 48076088562799171875 19165388160519129375 944530553 9868706842348777500 v} :=
  ⟨0, certify 48076088562799171875 19165388160519129375 944530553 9868706842348777500 0 (by decide +kernel)⟩

private def data30_23 : Record := (48076088562799171875, 19165388160519129375, 944530553, 9868706842348777500, 0)

private def data30_23_cert : {o : Record // Valid o} :=
  ⟨data30_23, finish data30_23 data30_23_s0.property (by decide +kernel)⟩

private def data30_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 944530553 36981606586768593750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 944530553 36981606586768593750 1 (by decide +kernel)⟩

private def data30_24 : Record := (48076088562799171875, 22188963952061156250, 944530553, 36981606586768593750, 1)

private def data30_24_cert : {o : Record // Valid o} :=
  ⟨data30_24, finish data30_24 data30_24_s0.property (by decide +kernel)⟩


private def runs30 : List Record := [data30_0, data30_1, data30_2, data30_3, data30_4, data30_5, data30_6, data30_7, data30_8, data30_9, data30_10, data30_11, data30_12, data30_13, data30_14, data30_15, data30_16, data30_17, data30_18, data30_19, data30_20, data30_21, data30_22, data30_23, data30_24]

private lemma cert30 : ∀ o ∈ runs30, Valid o :=
  valid_cons (o := data30_0) data30_0_cert.property (
    valid_cons (o := data30_1) data30_1_cert.property (
    valid_cons (o := data30_2) data30_2_cert.property (
    valid_cons (o := data30_3) data30_3_cert.property (
    valid_cons (o := data30_4) data30_4_cert.property (
    valid_cons (o := data30_5) data30_5_cert.property (
    valid_cons (o := data30_6) data30_6_cert.property (
    valid_cons (o := data30_7) data30_7_cert.property (
    valid_cons (o := data30_8) data30_8_cert.property (
    valid_cons (o := data30_9) data30_9_cert.property (
    valid_cons (o := data30_10) data30_10_cert.property (
    valid_cons (o := data30_11) data30_11_cert.property (
    valid_cons (o := data30_12) data30_12_cert.property (
    valid_cons (o := data30_13) data30_13_cert.property (
    valid_cons (o := data30_14) data30_14_cert.property (
    valid_cons (o := data30_15) data30_15_cert.property (
    valid_cons (o := data30_16) data30_16_cert.property (
    valid_cons (o := data30_17) data30_17_cert.property (
    valid_cons (o := data30_18) data30_18_cert.property (
    valid_cons (o := data30_19) data30_19_cert.property (
    valid_cons (o := data30_20) data30_20_cert.property (
    valid_cons (o := data30_21) data30_21_cert.property (
    valid_cons (o := data30_22) data30_22_cert.property (
    valid_cons (o := data30_23) data30_23_cert.property (
    valid_cons (o := data30_24) data30_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row30 : Covered 30 26 225225 :=
  col26 30 (by decide) runs30 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert30 (by decide +kernel)

private def data31_0_s0 : {v : ℕ // Piece 3698160658676859375 1 975148553 2864861706702557867 v} :=
  ⟨0, certify 3698160658676859375 1 975148553 2864861706702557867 0 (by decide +kernel)⟩

private def data31_0 : Record := (3698160658676859375, 1, 975148553, 2864861706702557867, 0)

private def data31_0_cert : {o : Record // Valid o} :=
  ⟨data31_0, finish data31_0 data31_0_s0.property (by decide +kernel)⟩

private def data31_1_s0 : {v : ℕ // Piece 3698160658676859375 3182460258571018157 975148553 3517039696818800494 v} :=
  ⟨0, certify 3698160658676859375 3182460258571018157 975148553 3517039696818800494 0 (by decide +kernel)⟩

private def data31_1 : Record := (3698160658676859375, 3182460258571018157, 975148553, 3517039696818800494, 0)

private def data31_1_cert : {o : Record // Valid o} :=
  ⟨data31_1, finish data31_1 data31_1_s0.property (by decide +kernel)⟩

private def data31_2_s0 : {v : ℕ // Piece 3698160658676859375 3152817870681713174 975148553 2275440335049271108 v} :=
  ⟨0, certify 3698160658676859375 3152817870681713174 975148553 2275440335049271108 0 (by decide +kernel)⟩

private def data31_2 : Record := (3698160658676859375, 3152817870681713174, 975148553, 2275440335049271108, 0)

private def data31_2_cert : {o : Record // Valid o} :=
  ⟨data31_2, finish data31_2 data31_2_s0.property (by decide +kernel)⟩

private def data31_3_s0 : {v : ℕ // Piece 3698160658676859375 1169141218967741893 975148553 1821472138602919106 v} :=
  ⟨1, certify 3698160658676859375 1169141218967741893 975148553 1821472138602919106 1 (by decide +kernel)⟩

private def data31_3 : Record := (3698160658676859375, 1169141218967741893, 975148553, 1821472138602919106, 1)

private def data31_3_cert : {o : Record // Valid o} :=
  ⟨data31_3, finish data31_3 data31_3_s0.property (by decide +kernel)⟩

private def data31_4_s0 : {v : ℕ // Piece 3698160658676859375 3181632341021367096 975148553 1267057214410712982 v} :=
  ⟨0, certify 3698160658676859375 3181632341021367096 975148553 1267057214410712982 0 (by decide +kernel)⟩

private def data31_4 : Record := (3698160658676859375, 3181632341021367096, 975148553, 1267057214410712982, 0)

private def data31_4_cert : {o : Record // Valid o} :=
  ⟨data31_4, finish data31_4 data31_4_s0.property (by decide +kernel)⟩

private def data31_5_s0 : {v : ℕ // Piece 3698160658676859375 2716924421935398372 975148553 1006404779845061274 v} :=
  ⟨0, certify 3698160658676859375 2716924421935398372 975148553 1006404779845061274 0 (by decide +kernel)⟩

private def data31_5 : Record := (3698160658676859375, 2716924421935398372, 975148553, 1006404779845061274, 0)

private def data31_5_cert : {o : Record // Valid o} :=
  ⟨data31_5, finish data31_5 data31_5_s0.property (by decide +kernel)⟩

private def data31_6_s0 : {v : ℕ // Piece 3698160658676859375 1637762255497578304 975148553 1435801613193123818 v} :=
  ⟨0, certify 3698160658676859375 1637762255497578304 975148553 1435801613193123818 0 (by decide +kernel)⟩

private def data31_6 : Record := (3698160658676859375, 1637762255497578304, 975148553, 1435801613193123818, 0)

private def data31_6_cert : {o : Record // Valid o} :=
  ⟨data31_6, finish data31_6 data31_6_s0.property (by decide +kernel)⟩

private def data31_7_s0 : {v : ℕ // Piece 3698160658676859375 3526607996230558178 975148553 3059965328578445701 v} :=
  ⟨1, certify 3698160658676859375 3526607996230558178 975148553 3059965328578445701 1 (by decide +kernel)⟩

private def data31_7 : Record := (3698160658676859375, 3526607996230558178, 975148553, 3059965328578445701, 1)

private def data31_7_cert : {o : Record // Valid o} :=
  ⟨data31_7, finish data31_7 data31_7_s0.property (by decide +kernel)⟩

private def data31_8_s0 : {v : ℕ // Piece 3698160658676859375 1626469286880892856 975148553 2339599879819616902 v} :=
  ⟨1, certify 3698160658676859375 1626469286880892856 975148553 2339599879819616902 1 (by decide +kernel)⟩

private def data31_8 : Record := (3698160658676859375, 1626469286880892856, 975148553, 2339599879819616902, 1)

private def data31_8_cert : {o : Record // Valid o} :=
  ⟨data31_8, finish data31_8 data31_8_s0.property (by decide +kernel)⟩

private def data31_9_s0 : {v : ℕ // Piece 3698160658676859375 1120215166867703692 975148553 2483128435937748089 v} :=
  ⟨1, certify 3698160658676859375 1120215166867703692 975148553 2483128435937748089 1 (by decide +kernel)⟩

private def data31_9 : Record := (3698160658676859375, 1120215166867703692, 975148553, 2483128435937748089, 1)

private def data31_9_cert : {o : Record // Valid o} :=
  ⟨data31_9, finish data31_9 data31_9_s0.property (by decide +kernel)⟩

private def data31_10_s0 : {v : ℕ // Piece 3698160658676859375 3003408189871310544 975148553 3038322162753484023 v} :=
  ⟨0, certify 3698160658676859375 3003408189871310544 975148553 3038322162753484023 0 (by decide +kernel)⟩

private def data31_10 : Record := (3698160658676859375, 3003408189871310544, 975148553, 3038322162753484023, 0)

private def data31_10_cert : {o : Record // Valid o} :=
  ⟨data31_10, finish data31_10 data31_10_s0.property (by decide +kernel)⟩

private def data31_11_s0 : {v : ℕ // Piece 3698160658676859375 1690643775010964358 975148553 3664242136670254386 v} :=
  ⟨0, certify 3698160658676859375 1690643775010964358 975148553 3664242136670254386 0 (by decide +kernel)⟩

private def data31_11 : Record := (3698160658676859375, 1690643775010964358, 975148553, 3664242136670254386, 0)

private def data31_11_cert : {o : Record // Valid o} :=
  ⟨data31_11, finish data31_11 data31_11_s0.property (by decide +kernel)⟩

private def data31_12_s0 : {v : ℕ // Piece 3698160658676859375 3412245215308809346 975148553 1961672345430987482 v} :=
  ⟨0, certify 3698160658676859375 3412245215308809346 975148553 1961672345430987482 0 (by decide +kernel)⟩

private def data31_12 : Record := (3698160658676859375, 3412245215308809346, 975148553, 1961672345430987482, 0)

private def data31_12_cert : {o : Record // Valid o} :=
  ⟨data31_12, finish data31_12 data31_12_s0.property (by decide +kernel)⟩

private def data31_13_s0 : {v : ℕ // Piece 3698160658676859375 2682025285694631872 975148553 1664815507235052649 v} :=
  ⟨0, certify 3698160658676859375 2682025285694631872 975148553 1664815507235052649 0 (by decide +kernel)⟩

private def data31_13 : Record := (3698160658676859375, 2682025285694631872, 975148553, 1664815507235052649, 0)

private def data31_13_cert : {o : Record // Valid o} :=
  ⟨data31_13, finish data31_13 data31_13_s0.property (by decide +kernel)⟩

private def data31_14_s0 : {v : ℕ // Piece 3698160658676859375 3343463579489348804 975148553 2156098454194381693 v} :=
  ⟨1, certify 3698160658676859375 3343463579489348804 975148553 2156098454194381693 1 (by decide +kernel)⟩

private def data31_14 : Record := (3698160658676859375, 3343463579489348804, 975148553, 2156098454194381693, 1)

private def data31_14_cert : {o : Record // Valid o} :=
  ⟨data31_14, finish data31_14 data31_14_s0.property (by decide +kernel)⟩

private def data31_15_s0 : {v : ℕ // Piece 3698160658676859375 2066315319035572303 975148553 1963949035787457701 v} :=
  ⟨0, certify 3698160658676859375 2066315319035572303 975148553 1963949035787457701 0 (by decide +kernel)⟩

private def data31_15 : Record := (3698160658676859375, 2066315319035572303, 975148553, 1963949035787457701, 0)

private def data31_15_cert : {o : Record // Valid o} :=
  ⟨data31_15, finish data31_15 data31_15_s0.property (by decide +kernel)⟩

private def data31_16_s0 : {v : ℕ // Piece 3698160658676859375 17118808846192476 975148553 300136099043711817 v} :=
  ⟨0, certify 3698160658676859375 17118808846192476 975148553 300136099043711817 0 (by decide +kernel)⟩

private def data31_16 : Record := (3698160658676859375, 17118808846192476, 975148553, 300136099043711817, 0)

private def data31_16_cert : {o : Record // Valid o} :=
  ⟨data31_16, finish data31_16 data31_16_s0.property (by decide +kernel)⟩

private def data31_17_s0 : {v : ℕ // Piece 3698160658676859375 1131404370501491532 975148553 426879826677529119 v} :=
  ⟨1, certify 3698160658676859375 1131404370501491532 975148553 426879826677529119 1 (by decide +kernel)⟩

private def data31_17 : Record := (3698160658676859375, 1131404370501491532, 975148553, 426879826677529119, 1)

private def data31_17_cert : {o : Record // Valid o} :=
  ⟨data31_17, finish data31_17 data31_17_s0.property (by decide +kernel)⟩

private def data31_18_s0 : {v : ℕ // Piece 3698160658676859375 474342653539683549 975148553 1079438341300336233 v} :=
  ⟨1, certify 3698160658676859375 474342653539683549 975148553 1079438341300336233 1 (by decide +kernel)⟩

private def data31_18 : Record := (3698160658676859375, 474342653539683549, 975148553, 1079438341300336233, 1)

private def data31_18_cert : {o : Record // Valid o} :=
  ⟨data31_18, finish data31_18 data31_18_s0.property (by decide +kernel)⟩

private def data31_19_s0 : {v : ℕ // Piece 3698160658676859375 2700325560072722643 975148553 3208569015908901231 v} :=
  ⟨0, certify 3698160658676859375 2700325560072722643 975148553 3208569015908901231 0 (by decide +kernel)⟩

private def data31_19 : Record := (3698160658676859375, 2700325560072722643, 975148553, 3208569015908901231, 0)

private def data31_19_cert : {o : Record // Valid o} :=
  ⟨data31_19, finish data31_19 data31_19_s0.property (by decide +kernel)⟩

private def data31_20_s0 : {v : ℕ // Piece 3698160658676859375 1904182213019778225 975148553 3581444640029749200 v} :=
  ⟨0, certify 3698160658676859375 1904182213019778225 975148553 3581444640029749200 0 (by decide +kernel)⟩

private def data31_20 : Record := (3698160658676859375, 1904182213019778225, 975148553, 3581444640029749200, 0)

private def data31_20_cert : {o : Record // Valid o} :=
  ⟨data31_20, finish data31_20 data31_20_s0.property (by decide +kernel)⟩

private def data31_21_s0 : {v : ℕ // Piece 3698160658676859375 3233151009798270750 975148553 1129684690243021500 v} :=
  ⟨0, certify 3698160658676859375 3233151009798270750 975148553 1129684690243021500 0 (by decide +kernel)⟩

private def data31_21 : Record := (3698160658676859375, 3233151009798270750, 975148553, 1129684690243021500, 0)

private def data31_21_cert : {o : Record // Valid o} :=
  ⟨data31_21, finish data31_21 data31_21_s0.property (by decide +kernel)⟩

private def data31_22_s0 : {v : ℕ // Piece 3698160658676859375 659652486915200625 975148553 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 659652486915200625 975148553 1682138752218973125 1 (by decide +kernel)⟩

private def data31_22 : Record := (3698160658676859375, 659652486915200625, 975148553, 1682138752218973125, 1)

private def data31_22_cert : {o : Record // Valid o} :=
  ⟨data31_22, finish data31_22 data31_22_s0.property (by decide +kernel)⟩

private def data31_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 975148553 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 975148553 147926426347074375 0 (by decide +kernel)⟩

private def data31_23 : Record := (3698160658676859375, 443779279041223125, 975148553, 147926426347074375, 0)

private def data31_23_cert : {o : Record // Valid o} :=
  ⟨data31_23, finish data31_23 data31_23_s0.property (by decide +kernel)⟩


private def runs31 : List Record := [data31_0, data31_1, data31_2, data31_3, data31_4, data31_5, data31_6, data31_7, data31_8, data31_9, data31_10, data31_11, data31_12, data31_13, data31_14, data31_15, data31_16, data31_17, data31_18, data31_19, data31_20, data31_21, data31_22, data31_23]

private lemma cert31 : ∀ o ∈ runs31, Valid o :=
  valid_cons (o := data31_0) data31_0_cert.property (
    valid_cons (o := data31_1) data31_1_cert.property (
    valid_cons (o := data31_2) data31_2_cert.property (
    valid_cons (o := data31_3) data31_3_cert.property (
    valid_cons (o := data31_4) data31_4_cert.property (
    valid_cons (o := data31_5) data31_5_cert.property (
    valid_cons (o := data31_6) data31_6_cert.property (
    valid_cons (o := data31_7) data31_7_cert.property (
    valid_cons (o := data31_8) data31_8_cert.property (
    valid_cons (o := data31_9) data31_9_cert.property (
    valid_cons (o := data31_10) data31_10_cert.property (
    valid_cons (o := data31_11) data31_11_cert.property (
    valid_cons (o := data31_12) data31_12_cert.property (
    valid_cons (o := data31_13) data31_13_cert.property (
    valid_cons (o := data31_14) data31_14_cert.property (
    valid_cons (o := data31_15) data31_15_cert.property (
    valid_cons (o := data31_16) data31_16_cert.property (
    valid_cons (o := data31_17) data31_17_cert.property (
    valid_cons (o := data31_18) data31_18_cert.property (
    valid_cons (o := data31_19) data31_19_cert.property (
    valid_cons (o := data31_20) data31_20_cert.property (
    valid_cons (o := data31_21) data31_21_cert.property (
    valid_cons (o := data31_22) data31_22_cert.property (
    valid_cons (o := data31_23) data31_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row31 : Covered 31 25 17325 :=
  col25 31 (by decide) runs31 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert31 (by decide +kernel)

private def data37_0_s0 : {v : ℕ // Piece 3698160658676859375 1 1158856553 1444678918238117867 v} :=
  ⟨1, certify 3698160658676859375 1 1158856553 1444678918238117867 1 (by decide +kernel)⟩

private def data37_0 : Record := (3698160658676859375, 1, 1158856553, 1444678918238117867, 1)

private def data37_0_cert : {o : Record // Valid o} :=
  ⟨data37_0, finish data37_0 data37_0_s0.property (by decide +kernel)⟩

private def data37_1_s0 : {v : ℕ // Piece 3698160658676859375 2998895619213543782 1158856553 1182820271699343619 v} :=
  ⟨1, certify 3698160658676859375 2998895619213543782 1158856553 1182820271699343619 1 (by decide +kernel)⟩

private def data37_1 : Record := (3698160658676859375, 2998895619213543782, 1158856553, 1182820271699343619, 1)

private def data37_1_cert : {o : Record // Valid o} :=
  ⟨data37_1, finish data37_1 data37_1_s0.property (by decide +kernel)⟩

private def data37_2_s0 : {v : ℕ // Piece 3698160658676859375 809828104079228174 1158856553 2316479964719059858 v} :=
  ⟨0, certify 3698160658676859375 809828104079228174 1158856553 2316479964719059858 0 (by decide +kernel)⟩

private def data37_2 : Record := (3698160658676859375, 809828104079228174, 1158856553, 2316479964719059858, 0)

private def data37_2_cert : {o : Record // Valid o} :=
  ⟨data37_2, finish data37_2 data37_2_s0.property (by decide +kernel)⟩

private def data37_3_s0 : {v : ℕ // Piece 3698160658676859375 277601204275540018 1158856553 1634204466174832856 v} :=
  ⟨1, certify 3698160658676859375 277601204275540018 1158856553 1634204466174832856 1 (by decide +kernel)⟩

private def data37_3 : Record := (3698160658676859375, 277601204275540018, 1158856553, 1634204466174832856, 1)

private def data37_3_cert : {o : Record // Valid o} :=
  ⟨data37_3, finish data37_3 data37_3_s0.property (by decide +kernel)⟩

private def data37_4_s0 : {v : ℕ // Piece 3698160658676859375 3421187954100649596 1158856553 521578188353322357 v} :=
  ⟨1, certify 3698160658676859375 3421187954100649596 1158856553 521578188353322357 1 (by decide +kernel)⟩

private def data37_4 : Record := (3698160658676859375, 3421187954100649596, 1158856553, 521578188353322357, 1)

private def data37_4_cert : {o : Record // Valid o} :=
  ⟨data37_4, finish data37_4 data37_4_s0.property (by decide +kernel)⟩

private def data37_5_s0 : {v : ℕ // Piece 3698160658676859375 378166693127898372 1158856553 668788396279350024 v} :=
  ⟨1, certify 3698160658676859375 378166693127898372 1158856553 668788396279350024 1 (by decide +kernel)⟩

private def data37_5 : Record := (3698160658676859375, 378166693127898372, 1158856553, 668788396279350024, 1)

private def data37_5_cert : {o : Record // Valid o} :=
  ⟨data37_5, finish data37_5 data37_5_s0.property (by decide +kernel)⟩

private def data37_6_s0 : {v : ℕ // Piece 3698160658676859375 908403952356610804 1158856553 2134950962336994443 v} :=
  ⟨0, certify 3698160658676859375 908403952356610804 1158856553 2134950962336994443 0 (by decide +kernel)⟩

private def data37_6 : Record := (3698160658676859375, 908403952356610804, 1158856553, 2134950962336994443, 0)

private def data37_6_cert : {o : Record // Valid o} :=
  ⟨data37_6, finish data37_6 data37_6_s0.property (by decide +kernel)⟩

private def data37_7_s0 : {v : ℕ // Piece 3698160658676859375 203094051825528803 1158856553 945422075843407576 v} :=
  ⟨0, certify 3698160658676859375 203094051825528803 1158856553 945422075843407576 0 (by decide +kernel)⟩

private def data37_7 : Record := (3698160658676859375, 203094051825528803, 1158856553, 945422075843407576, 0)

private def data37_7_cert : {o : Record // Valid o} :=
  ⟨data37_7, finish data37_7 data37_7_s0.property (by decide +kernel)⟩

private def data37_8_s0 : {v : ℕ // Piece 3698160658676859375 2835885456213514106 1158856553 721207373838741277 v} :=
  ⟨0, certify 3698160658676859375 2835885456213514106 1158856553 721207373838741277 0 (by decide +kernel)⟩

private def data37_8 : Record := (3698160658676859375, 2835885456213514106, 1158856553, 721207373838741277, 0)

private def data37_8_cert : {o : Record // Valid o} :=
  ⟨data37_8, finish data37_8 data37_8_s0.property (by decide +kernel)⟩

private def data37_9_s0 : {v : ℕ // Piece 3698160658676859375 3308150864521034317 1158856553 3426984233635060589 v} :=
  ⟨1, certify 3698160658676859375 3308150864521034317 1158856553 3426984233635060589 1 (by decide +kernel)⟩

private def data37_9 : Record := (3698160658676859375, 3308150864521034317, 1158856553, 3426984233635060589, 1)

private def data37_9_cert : {o : Record // Valid o} :=
  ⟨data37_9, finish data37_9 data37_9_s0.property (by decide +kernel)⟩

private def data37_10_s0 : {v : ℕ // Piece 3698160658676859375 3333340083756654294 1158856553 2471674575888124023 v} :=
  ⟨1, certify 3698160658676859375 3333340083756654294 1158856553 2471674575888124023 1 (by decide +kernel)⟩

private def data37_10 : Record := (3698160658676859375, 3333340083756654294, 1158856553, 2471674575888124023, 1)

private def data37_10_cert : {o : Record // Valid o} :=
  ⟨data37_10, finish data37_10 data37_10_s0.property (by decide +kernel)⟩

private def data37_11_s0 : {v : ℕ // Piece 3698160658676859375 2986232029708576233 1158856553 1674126363578558136 v} :=
  ⟨0, certify 3698160658676859375 2986232029708576233 1158856553 1674126363578558136 0 (by decide +kernel)⟩

private def data37_11 : Record := (3698160658676859375, 2986232029708576233, 1158856553, 1674126363578558136, 0)

private def data37_11_cert : {o : Record // Valid o} :=
  ⟨data37_11, finish data37_11 data37_11_s0.property (by decide +kernel)⟩

private def data37_12_s0 : {v : ℕ // Piece 3698160658676859375 2322551167808000596 1158856553 3502356841636842482 v} :=
  ⟨1, certify 3698160658676859375 2322551167808000596 1158856553 3502356841636842482 1 (by decide +kernel)⟩

private def data37_12 : Record := (3698160658676859375, 2322551167808000596, 1158856553, 3502356841636842482, 1)

private def data37_12_cert : {o : Record // Valid o} :=
  ⟨data37_12, finish data37_12 data37_12_s0.property (by decide +kernel)⟩

private def data37_13_s0 : {v : ℕ // Piece 3698160658676859375 3138110885166008747 1158856553 3114037870832185774 v} :=
  ⟨1, certify 3698160658676859375 3138110885166008747 1158856553 3114037870832185774 1 (by decide +kernel)⟩

private def data37_13 : Record := (3698160658676859375, 3138110885166008747, 1158856553, 3114037870832185774, 1)

private def data37_13_cert : {o : Record // Valid o} :=
  ⟨data37_13, finish data37_13 data37_13_s0.property (by decide +kernel)⟩

private def data37_14_s0 : {v : ℕ // Piece 3698160658676859375 1237774195299081929 1158856553 39383497854022318 v} :=
  ⟨0, certify 3698160658676859375 1237774195299081929 1158856553 39383497854022318 0 (by decide +kernel)⟩

private def data37_14 : Record := (3698160658676859375, 1237774195299081929, 1158856553, 39383497854022318, 0)

private def data37_14_cert : {o : Record // Valid o} :=
  ⟨data37_14, finish data37_14 data37_14_s0.property (by decide +kernel)⟩

private def data37_15_s0 : {v : ℕ // Piece 3698160658676859375 2259123619892619178 1158856553 2859108556488528326 v} :=
  ⟨0, certify 3698160658676859375 2259123619892619178 1158856553 2859108556488528326 0 (by decide +kernel)⟩

private def data37_15 : Record := (3698160658676859375, 2259123619892619178, 1158856553, 2859108556488528326, 0)

private def data37_15_cert : {o : Record // Valid o} :=
  ⟨data37_15, finish data37_15 data37_15_s0.property (by decide +kernel)⟩

private def data37_16_s0 : {v : ℕ // Piece 3698160658676859375 1874092445519347476 1158856553 2844203345615813067 v} :=
  ⟨0, certify 3698160658676859375 1874092445519347476 1158856553 2844203345615813067 0 (by decide +kernel)⟩

private def data37_16 : Record := (3698160658676859375, 1874092445519347476, 1158856553, 2844203345615813067, 0)

private def data37_16_cert : {o : Record // Valid o} :=
  ⟨data37_16, finish data37_16 data37_16_s0.property (by decide +kernel)⟩

private def data37_17_s0 : {v : ℕ // Piece 3698160658676859375 2947533273982258407 1158856553 3118873499596704744 v} :=
  ⟨0, certify 3698160658676859375 2947533273982258407 1158856553 3118873499596704744 0 (by decide +kernel)⟩

private def data37_17 : Record := (3698160658676859375, 2947533273982258407, 1158856553, 3118873499596704744, 0)

private def data37_17_cert : {o : Record // Valid o} :=
  ⟨data37_17, finish data37_17 data37_17_s0.property (by decide +kernel)⟩

private def data37_18_s0 : {v : ℕ // Piece 3698160658676859375 1698765851632152924 1158856553 529329112660114983 v} :=
  ⟨1, certify 3698160658676859375 1698765851632152924 1158856553 529329112660114983 1 (by decide +kernel)⟩

private def data37_18 : Record := (3698160658676859375, 1698765851632152924, 1158856553, 529329112660114983, 1)

private def data37_18_cert : {o : Record // Valid o} :=
  ⟨data37_18, finish data37_18 data37_18_s0.property (by decide +kernel)⟩

private def data37_19_s0 : {v : ℕ // Piece 3698160658676859375 2919082934777967018 1158856553 1765639024296416856 v} :=
  ⟨0, certify 3698160658676859375 2919082934777967018 1158856553 1765639024296416856 0 (by decide +kernel)⟩

private def data37_19 : Record := (3698160658676859375, 2919082934777967018, 1158856553, 1765639024296416856, 0)

private def data37_19_cert : {o : Record // Valid o} :=
  ⟨data37_19, finish data37_19 data37_19_s0.property (by decide +kernel)⟩

private def data37_20_s0 : {v : ℕ // Piece 3698160658676859375 1645248321616090725 1158856553 2412065775625999200 v} :=
  ⟨0, certify 3698160658676859375 1645248321616090725 1158856553 2412065775625999200 0 (by decide +kernel)⟩

private def data37_20 : Record := (3698160658676859375, 1645248321616090725, 1158856553, 2412065775625999200, 0)

private def data37_20_cert : {o : Record // Valid o} :=
  ⟨data37_20, finish data37_20 data37_20_s0.property (by decide +kernel)⟩

private def data37_21_s0 : {v : ℕ // Piece 3698160658676859375 1449848241582552000 1158856553 3219949410364724625 v} :=
  ⟨0, certify 3698160658676859375 1449848241582552000 1158856553 3219949410364724625 0 (by decide +kernel)⟩

private def data37_21 : Record := (3698160658676859375, 1449848241582552000, 1158856553, 3219949410364724625, 0)

private def data37_21_cert : {o : Record // Valid o} :=
  ⟨data37_21, finish data37_21 data37_21_s0.property (by decide +kernel)⟩

private def data37_22_s0 : {v : ℕ // Piece 3698160658676859375 981231674626231875 1158856553 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 981231674626231875 1158856553 1682138752218973125 0 (by decide +kernel)⟩

private def data37_22 : Record := (3698160658676859375, 981231674626231875, 1158856553, 1682138752218973125, 0)

private def data37_22_cert : {o : Record // Valid o} :=
  ⟨data37_22, finish data37_22 data37_22_s0.property (by decide +kernel)⟩

private def data37_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 1158856553 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 1158856553 147926426347074375 0 (by decide +kernel)⟩

private def data37_23 : Record := (3698160658676859375, 443779279041223125, 1158856553, 147926426347074375, 0)

private def data37_23_cert : {o : Record // Valid o} :=
  ⟨data37_23, finish data37_23 data37_23_s0.property (by decide +kernel)⟩


private def runs37 : List Record := [data37_0, data37_1, data37_2, data37_3, data37_4, data37_5, data37_6, data37_7, data37_8, data37_9, data37_10, data37_11, data37_12, data37_13, data37_14, data37_15, data37_16, data37_17, data37_18, data37_19, data37_20, data37_21, data37_22, data37_23]

private lemma cert37 : ∀ o ∈ runs37, Valid o :=
  valid_cons (o := data37_0) data37_0_cert.property (
    valid_cons (o := data37_1) data37_1_cert.property (
    valid_cons (o := data37_2) data37_2_cert.property (
    valid_cons (o := data37_3) data37_3_cert.property (
    valid_cons (o := data37_4) data37_4_cert.property (
    valid_cons (o := data37_5) data37_5_cert.property (
    valid_cons (o := data37_6) data37_6_cert.property (
    valid_cons (o := data37_7) data37_7_cert.property (
    valid_cons (o := data37_8) data37_8_cert.property (
    valid_cons (o := data37_9) data37_9_cert.property (
    valid_cons (o := data37_10) data37_10_cert.property (
    valid_cons (o := data37_11) data37_11_cert.property (
    valid_cons (o := data37_12) data37_12_cert.property (
    valid_cons (o := data37_13) data37_13_cert.property (
    valid_cons (o := data37_14) data37_14_cert.property (
    valid_cons (o := data37_15) data37_15_cert.property (
    valid_cons (o := data37_16) data37_16_cert.property (
    valid_cons (o := data37_17) data37_17_cert.property (
    valid_cons (o := data37_18) data37_18_cert.property (
    valid_cons (o := data37_19) data37_19_cert.property (
    valid_cons (o := data37_20) data37_20_cert.property (
    valid_cons (o := data37_21) data37_21_cert.property (
    valid_cons (o := data37_22) data37_22_cert.property (
    valid_cons (o := data37_23) data37_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row37 : Covered 37 25 17325 :=
  col25 37 (by decide) runs37 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert37 (by decide +kernel)

private def data43_0_s0 : {v : ℕ // Piece 3698160658676859375 1 1342564553 3401077600739505992 v} :=
  ⟨1, certify 3698160658676859375 1 1342564553 3401077600739505992 1 (by decide +kernel)⟩

private def data43_0 : Record := (3698160658676859375, 1, 1342564553, 3401077600739505992, 1)

private def data43_0_cert : {o : Record // Valid o} :=
  ⟨data43_0, finish data43_0 data43_0_s0.property (by decide +kernel)⟩

private def data43_1_s0 : {v : ℕ // Piece 3698160658676859375 3619278949133647532 1342564553 938865566701589869 v} :=
  ⟨1, certify 3698160658676859375 3619278949133647532 1342564553 938865566701589869 1 (by decide +kernel)⟩

private def data43_1 : Record := (3698160658676859375, 3619278949133647532, 1342564553, 938865566701589869, 1)

private def data43_1_cert : {o : Record // Valid o} :=
  ⟨data43_1, finish data43_1 data43_1_s0.property (by decide +kernel)⟩

private def data43_2_s0 : {v : ℕ // Piece 3698160658676859375 2486578183864633799 1342564553 3000677969810911108 v} :=
  ⟨0, certify 3698160658676859375 2486578183864633799 1342564553 3000677969810911108 0 (by decide +kernel)⟩

private def data43_2 : Record := (3698160658676859375, 2486578183864633799, 1342564553, 3000677969810911108, 0)

private def data43_2_cert : {o : Record // Valid o} :=
  ⟨data43_2, finish data43_2 data43_2_s0.property (by decide +kernel)⟩

private def data43_3_s0 : {v : ℕ // Piece 3698160658676859375 1476325909705041268 1342564553 2411674356879840356 v} :=
  ⟨1, certify 3698160658676859375 1476325909705041268 1342564553 2411674356879840356 1 (by decide +kernel)⟩

private def data43_3 : Record := (3698160658676859375, 1476325909705041268, 1342564553, 2411674356879840356, 1)

private def data43_3_cert : {o : Record // Valid o} :=
  ⟨data43_3, finish data43_3 data43_3_s0.property (by decide +kernel)⟩

private def data43_4_s0 : {v : ℕ // Piece 3698160658676859375 1248899659347197721 1342564553 901626319284541107 v} :=
  ⟨0, certify 3698160658676859375 1248899659347197721 1342564553 901626319284541107 0 (by decide +kernel)⟩

private def data43_4 : Record := (3698160658676859375, 1248899659347197721, 1342564553, 901626319284541107, 0)

private def data43_4_cert : {o : Record // Valid o} :=
  ⟨data43_4, finish data43_4 data43_4_s0.property (by decide +kernel)⟩

private def data43_5_s0 : {v : ℕ // Piece 3698160658676859375 772832059864163997 1342564553 2743015920546373149 v} :=
  ⟨1, certify 3698160658676859375 772832059864163997 1342564553 2743015920546373149 1 (by decide +kernel)⟩

private def data43_5 : Record := (3698160658676859375, 772832059864163997, 1342564553, 2743015920546373149, 1)

private def data43_5_cert : {o : Record // Valid o} :=
  ⟨data43_5, finish data43_5 data43_5_s0.property (by decide +kernel)⟩

private def data43_6_s0 : {v : ℕ // Piece 3698160658676859375 3394837526325955804 1342564553 1226204372925708818 v} :=
  ⟨1, certify 3698160658676859375 3394837526325955804 1342564553 1226204372925708818 1 (by decide +kernel)⟩

private def data43_6 : Record := (3698160658676859375, 3394837526325955804, 1342564553, 1226204372925708818, 1)

private def data43_6_cert : {o : Record // Valid o} :=
  ⟨data43_6, finish data43_6 data43_6_s0.property (by decide +kernel)⟩

private def data43_7_s0 : {v : ℕ // Piece 3698160658676859375 899319953808390053 1342564553 277985167808010076 v} :=
  ⟨0, certify 3698160658676859375 899319953808390053 1342564553 277985167808010076 0 (by decide +kernel)⟩

private def data43_7 : Record := (3698160658676859375, 899319953808390053, 1342564553, 277985167808010076, 0)

private def data43_7_cert : {o : Record // Valid o} :=
  ⟨data43_7, finish data43_7 data43_7_s0.property (by decide +kernel)⟩

private def data43_8_s0 : {v : ℕ // Piece 3698160658676859375 2276616093135463481 1342564553 2800975526534725027 v} :=
  ⟨0, certify 3698160658676859375 2276616093135463481 1342564553 2800975526534725027 0 (by decide +kernel)⟩

private def data43_8 : Record := (3698160658676859375, 2276616093135463481, 1342564553, 2800975526534725027, 0)

private def data43_8_cert : {o : Record // Valid o} :=
  ⟨data43_8, finish data43_8 data43_8_s0.property (by decide +kernel)⟩

private def data43_9_s0 : {v : ℕ // Piece 3698160658676859375 1797925903497505567 1342564553 833468966511029339 v} :=
  ⟨1, certify 3698160658676859375 1797925903497505567 1342564553 833468966511029339 1 (by decide +kernel)⟩

private def data43_9 : Record := (3698160658676859375, 1797925903497505567, 1342564553, 833468966511029339, 1)

private def data43_9_cert : {o : Record // Valid o} :=
  ⟨data43_9, finish data43_9 data43_9_s0.property (by decide +kernel)⟩

private def data43_10_s0 : {v : ℕ // Piece 3698160658676859375 1412217663664779294 1342564553 2387395770589310898 v} :=
  ⟨0, certify 3698160658676859375 1412217663664779294 1342564553 2387395770589310898 0 (by decide +kernel)⟩

private def data43_10 : Record := (3698160658676859375, 1412217663664779294, 1342564553, 2387395770589310898, 0)

private def data43_10_cert : {o : Record // Valid o} :=
  ⟨data43_10, finish data43_10 data43_10_s0.property (by decide +kernel)⟩

private def data43_11_s0 : {v : ℕ // Piece 3698160658676859375 1226818001151391233 1342564553 3060592061452690011 v} :=
  ⟨0, certify 3698160658676859375 1226818001151391233 1342564553 3060592061452690011 0 (by decide +kernel)⟩

private def data43_11 : Record := (3698160658676859375, 1226818001151391233, 1342564553, 3060592061452690011, 0)

private def data43_11_cert : {o : Record // Valid o} :=
  ⟨data43_11, finish data43_11 data43_11_s0.property (by decide +kernel)⟩

private def data43_12_s0 : {v : ℕ // Piece 3698160658676859375 2036805089584769971 1342564553 3435145399287541232 v} :=
  ⟨1, certify 3698160658676859375 2036805089584769971 1342564553 3435145399287541232 1 (by decide +kernel)⟩

private def data43_12 : Record := (3698160658676859375, 2036805089584769971, 1342564553, 3435145399287541232, 1)

private def data43_12_cert : {o : Record // Valid o} :=
  ⟨data43_12, finish data43_12 data43_12_s0.property (by decide +kernel)⟩

private def data43_13_s0 : {v : ℕ // Piece 3698160658676859375 217615013671557497 1342564553 1508257951174522024 v} :=
  ⟨1, certify 3698160658676859375 217615013671557497 1342564553 1508257951174522024 1 (by decide +kernel)⟩

private def data43_13 : Record := (3698160658676859375, 217615013671557497, 1342564553, 1508257951174522024, 1)

private def data43_13_cert : {o : Record // Valid o} :=
  ⟨data43_13, finish data43_13 data43_13_s0.property (by decide +kernel)⟩

private def data43_14_s0 : {v : ℕ // Piece 3698160658676859375 1222349531230518179 1342564553 2585566763323616068 v} :=
  ⟨1, certify 3698160658676859375 1222349531230518179 1342564553 2585566763323616068 1 (by decide +kernel)⟩

private def data43_14 : Record := (3698160658676859375, 1222349531230518179, 1342564553, 2585566763323616068, 1)

private def data43_14_cert : {o : Record // Valid o} :=
  ⟨data43_14, finish data43_14 data43_14_s0.property (by decide +kernel)⟩

private def data43_15_s0 : {v : ℕ // Piece 3698160658676859375 40088012916931678 1342564553 1181634575501348951 v} :=
  ⟨1, certify 3698160658676859375 40088012916931678 1342564553 1181634575501348951 1 (by decide +kernel)⟩

private def data43_15 : Record := (3698160658676859375, 40088012916931678, 1342564553, 1181634575501348951, 1)

private def data43_15_cert : {o : Record // Valid o} :=
  ⟨data43_15, finish data43_15 data43_15_s0.property (by decide +kernel)⟩

private def data43_16_s0 : {v : ℕ // Piece 3698160658676859375 2766328519059408726 1342564553 403793182666929942 v} :=
  ⟨1, certify 3698160658676859375 2766328519059408726 1342564553 403793182666929942 1 (by decide +kernel)⟩

private def data43_16 : Record := (3698160658676859375, 2766328519059408726, 1342564553, 403793182666929942, 1)

private def data43_16_cert : {o : Record // Valid o} :=
  ⟨data43_16, finish data43_16 data43_16_s0.property (by decide +kernel)⟩

private def data43_17_s0 : {v : ℕ // Piece 3698160658676859375 583132737219619032 1342564553 504810575283864744 v} :=
  ⟨1, certify 3698160658676859375 583132737219619032 1342564553 504810575283864744 1 (by decide +kernel)⟩

private def data43_17 : Record := (3698160658676859375, 583132737219619032, 1342564553, 504810575283864744, 1)

private def data43_17_cert : {o : Record // Valid o} :=
  ⟨data43_17, finish data43_17 data43_17_s0.property (by decide +kernel)⟩

private def data43_18_s0 : {v : ℕ // Piece 3698160658676859375 3244768237435653549 1342564553 1426326228719534358 v} :=
  ⟨1, certify 3698160658676859375 3244768237435653549 1342564553 1426326228719534358 1 (by decide +kernel)⟩

private def data43_18 : Record := (3698160658676859375, 3244768237435653549, 1342564553, 1426326228719534358, 1)

private def data43_18_cert : {o : Record // Valid o} :=
  ⟨data43_18, finish data43_18 data43_18_s0.property (by decide +kernel)⟩

private def data43_19_s0 : {v : ℕ // Piece 3698160658676859375 1369154777072539518 1342564553 322709032683932481 v} :=
  ⟨0, certify 3698160658676859375 1369154777072539518 1342564553 322709032683932481 0 (by decide +kernel)⟩

private def data43_19 : Record := (3698160658676859375, 1369154777072539518, 1342564553, 322709032683932481, 0)

private def data43_19_cert : {o : Record // Valid o} :=
  ⟨data43_19, finish data43_19 data43_19_s0.property (by decide +kernel)⟩

private def data43_20_s0 : {v : ℕ // Piece 3698160658676859375 1386314430212403225 1342564553 1403476505077764825 v} :=
  ⟨1, certify 3698160658676859375 1386314430212403225 1342564553 1403476505077764825 1 (by decide +kernel)⟩

private def data43_20 : Record := (3698160658676859375, 1386314430212403225, 1342564553, 1403476505077764825, 1)

private def data43_20_cert : {o : Record // Valid o} :=
  ⟨data43_20, finish data43_20 data43_20_s0.property (by decide +kernel)⟩

private def data43_21_s0 : {v : ℕ // Piece 3698160658676859375 1113651818066473875 1342564553 2094422253376115250 v} :=
  ⟨0, certify 3698160658676859375 1113651818066473875 1342564553 2094422253376115250 0 (by decide +kernel)⟩

private def data43_21 : Record := (3698160658676859375, 1113651818066473875, 1342564553, 2094422253376115250, 0)

private def data43_21_cert : {o : Record // Valid o} :=
  ⟨data43_21, finish data43_21 data43_21_s0.property (by decide +kernel)⟩

private def data43_22_s0 : {v : ℕ // Piece 3698160658676859375 1945969237759325625 1342564553 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 1945969237759325625 1342564553 1682138752218973125 0 (by decide +kernel)⟩

private def data43_22 : Record := (3698160658676859375, 1945969237759325625, 1342564553, 1682138752218973125, 0)

private def data43_22_cert : {o : Record // Valid o} :=
  ⟨data43_22, finish data43_22 data43_22_s0.property (by decide +kernel)⟩

private def data43_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 1342564553 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 1342564553 147926426347074375 0 (by decide +kernel)⟩

private def data43_23 : Record := (3698160658676859375, 443779279041223125, 1342564553, 147926426347074375, 0)

private def data43_23_cert : {o : Record // Valid o} :=
  ⟨data43_23, finish data43_23 data43_23_s0.property (by decide +kernel)⟩


private def runs43 : List Record := [data43_0, data43_1, data43_2, data43_3, data43_4, data43_5, data43_6, data43_7, data43_8, data43_9, data43_10, data43_11, data43_12, data43_13, data43_14, data43_15, data43_16, data43_17, data43_18, data43_19, data43_20, data43_21, data43_22, data43_23]

private lemma cert43 : ∀ o ∈ runs43, Valid o :=
  valid_cons (o := data43_0) data43_0_cert.property (
    valid_cons (o := data43_1) data43_1_cert.property (
    valid_cons (o := data43_2) data43_2_cert.property (
    valid_cons (o := data43_3) data43_3_cert.property (
    valid_cons (o := data43_4) data43_4_cert.property (
    valid_cons (o := data43_5) data43_5_cert.property (
    valid_cons (o := data43_6) data43_6_cert.property (
    valid_cons (o := data43_7) data43_7_cert.property (
    valid_cons (o := data43_8) data43_8_cert.property (
    valid_cons (o := data43_9) data43_9_cert.property (
    valid_cons (o := data43_10) data43_10_cert.property (
    valid_cons (o := data43_11) data43_11_cert.property (
    valid_cons (o := data43_12) data43_12_cert.property (
    valid_cons (o := data43_13) data43_13_cert.property (
    valid_cons (o := data43_14) data43_14_cert.property (
    valid_cons (o := data43_15) data43_15_cert.property (
    valid_cons (o := data43_16) data43_16_cert.property (
    valid_cons (o := data43_17) data43_17_cert.property (
    valid_cons (o := data43_18) data43_18_cert.property (
    valid_cons (o := data43_19) data43_19_cert.property (
    valid_cons (o := data43_20) data43_20_cert.property (
    valid_cons (o := data43_21) data43_21_cert.property (
    valid_cons (o := data43_22) data43_22_cert.property (
    valid_cons (o := data43_23) data43_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row43 : Covered 43 25 17325 :=
  col25 43 (by decide) runs43 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert43 (by decide +kernel)

private def data64_0_s0 : {v : ℕ // Piece 3698160658676859375 1 1985542553 1646229718224278492 v} :=
  ⟨0, certify 3698160658676859375 1 1985542553 1646229718224278492 0 (by decide +kernel)⟩

private def data64_0 : Record := (3698160658676859375, 1, 1985542553, 1646229718224278492, 0)

private def data64_0_cert : {o : Record // Valid o} :=
  ⟨data64_0, finish data64_0 data64_0_s0.property (by decide +kernel)⟩

private def data64_1_s0 : {v : ℕ // Piece 3698160658676859375 484564006621995032 1985542553 2657657600897701744 v} :=
  ⟨0, certify 3698160658676859375 484564006621995032 1985542553 2657657600897701744 0 (by decide +kernel)⟩

private def data64_1 : Record := (3698160658676859375, 484564006621995032, 1985542553, 2657657600897701744, 0)

private def data64_1_cert : {o : Record // Valid o} :=
  ⟨data64_1, finish data64_1 data64_1_s0.property (by decide +kernel)⟩

private def data64_2_s0 : {v : ℕ // Piece 3698160658676859375 74539379554498799 1985542553 3465895861366202983 v} :=
  ⟨1, certify 3698160658676859375 74539379554498799 1985542553 3465895861366202983 1 (by decide +kernel)⟩

private def data64_2 : Record := (3698160658676859375, 74539379554498799, 1985542553, 3465895861366202983, 1)

private def data64_2_cert : {o : Record // Valid o} :=
  ⟨data64_2, finish data64_2 data64_2_s0.property (by decide +kernel)⟩

private def data64_3_s0 : {v : ℕ // Piece 3698160658676859375 3099228877020045643 1985542553 3364133441936694731 v} :=
  ⟨0, certify 3698160658676859375 3099228877020045643 1985542553 3364133441936694731 0 (by decide +kernel)⟩

private def data64_3 : Record := (3698160658676859375, 3099228877020045643, 1985542553, 3364133441936694731, 0)

private def data64_3_cert : {o : Record // Valid o} :=
  ⟨data64_3, finish data64_3 data64_3_s0.property (by decide +kernel)⟩

private def data64_4_s0 : {v : ℕ // Piece 3698160658676859375 1765765117413655221 1985542553 1267057214410712982 v} :=
  ⟨0, certify 3698160658676859375 1765765117413655221 1985542553 1267057214410712982 0 (by decide +kernel)⟩

private def data64_4 : Record := (3698160658676859375, 1765765117413655221, 1985542553, 1267057214410712982, 0)

private def data64_4_cert : {o : Record // Valid o} :=
  ⟨data64_4, finish data64_4 data64_4_s0.property (by decide +kernel)⟩

private def data64_5_s0 : {v : ℕ // Piece 3698160658676859375 2716924421935398372 1985542553 435831421077774399 v} :=
  ⟨1, certify 3698160658676859375 2716924421935398372 1985542553 435831421077774399 1 (by decide +kernel)⟩

private def data64_5 : Record := (3698160658676859375, 2716924421935398372, 1985542553, 435831421077774399, 1)

private def data64_5_cert : {o : Record // Valid o} :=
  ⟨data64_5, finish data64_5 data64_5_s0.property (by decide +kernel)⟩

private def data64_6_s0 : {v : ℕ // Piece 3698160658676859375 1806821028465663304 1985542553 1020198796313248193 v} :=
  ⟨0, certify 3698160658676859375 1806821028465663304 1985542553 1020198796313248193 0 (by decide +kernel)⟩

private def data64_6 : Record := (3698160658676859375, 1806821028465663304, 1985542553, 1020198796313248193, 0)

private def data64_6_cert : {o : Record // Valid o} :=
  ⟨data64_6, finish data64_6 data64_6_s0.property (by decide +kernel)⟩

private def data64_7_s0 : {v : ℕ // Piece 3698160658676859375 2371373047615310678 1985542553 193010303661337576 v} :=
  ⟨0, certify 3698160658676859375 2371373047615310678 1985542553 193010303661337576 0 (by decide +kernel)⟩

private def data64_7 : Record := (3698160658676859375, 2371373047615310678, 1985542553, 193010303661337576, 0)

private def data64_7_cert : {o : Record // Valid o} :=
  ⟨data64_7, finish data64_7 data64_7_s0.property (by decide +kernel)⟩

private def data64_8_s0 : {v : ℕ // Piece 3698160658676859375 238778525434528481 1985542553 3487790712894527527 v} :=
  ⟨1, certify 3698160658676859375 238778525434528481 1985542553 3487790712894527527 1 (by decide +kernel)⟩

private def data64_8 : Record := (3698160658676859375, 238778525434528481, 1985542553, 3487790712894527527, 1)

private def data64_8_cert : {o : Record // Valid o} :=
  ⟨data64_8, finish data64_8 data64_8_s0.property (by decide +kernel)⟩

private def data64_9_s0 : {v : ℕ // Piece 3698160658676859375 49509604736498692 1985542553 3011437101463013714 v} :=
  ⟨0, certify 3698160658676859375 49509604736498692 1985542553 3011437101463013714 0 (by decide +kernel)⟩

private def data64_9 : Record := (3698160658676859375, 49509604736498692, 1985542553, 3011437101463013714, 0)

private def data64_9_cert : {o : Record // Valid o} :=
  ⟨data64_9, finish data64_9 data64_9_s0.property (by decide +kernel)⟩

private def data64_10_s0 : {v : ℕ // Piece 3698160658676859375 3531716855396576169 1985542553 1368866779693644648 v} :=
  ⟨1, certify 3698160658676859375 3531716855396576169 1985542553 1368866779693644648 1 (by decide +kernel)⟩

private def data64_10 : Record := (3698160658676859375, 3531716855396576169, 1985542553, 1368866779693644648, 1)

private def data64_10_cert : {o : Record // Valid o} :=
  ⟨data64_10, finish data64_10 data64_10_s0.property (by decide +kernel)⟩

private def data64_11_s0 : {v : ℕ // Piece 3698160658676859375 1500452655421868733 1985542553 3009139391418925011 v} :=
  ⟨0, certify 3698160658676859375 1500452655421868733 1985542553 3009139391418925011 0 (by decide +kernel)⟩

private def data64_11 : Record := (3698160658676859375, 1500452655421868733, 1985542553, 3009139391418925011, 0)

private def data64_11_cert : {o : Record // Valid o} :=
  ⟨data64_11, finish data64_11 data64_11_s0.property (by decide +kernel)⟩

private def data64_12_s0 : {v : ℕ // Piece 3698160658676859375 1277878206586736221 1985542553 2074378194076377482 v} :=
  ⟨1, certify 3698160658676859375 1277878206586736221 1985542553 2074378194076377482 1 (by decide +kernel)⟩

private def data64_12 : Record := (3698160658676859375, 1277878206586736221, 1985542553, 2074378194076377482, 1)

private def data64_12_cert : {o : Record // Valid o} :=
  ⟨data64_12, finish data64_12 data64_12_s0.property (by decide +kernel)⟩

private def data64_13_s0 : {v : ℕ // Piece 3698160658676859375 2055099002604649997 1985542553 1354874423460230149 v} :=
  ⟨0, certify 3698160658676859375 2055099002604649997 1985542553 1354874423460230149 0 (by decide +kernel)⟩

private def data64_13 : Record := (3698160658676859375, 2055099002604649997, 1985542553, 1354874423460230149, 0)

private def data64_13_cert : {o : Record // Valid o} :=
  ⟨data64_13, finish data64_13 data64_13_s0.property (by decide +kernel)⟩

private def data64_14_s0 : {v : ℕ // Piece 3698160658676859375 2293890363979154429 1985542553 2332201342702803568 v} :=
  ⟨1, certify 3698160658676859375 2293890363979154429 1985542553 2332201342702803568 1 (by decide +kernel)⟩

private def data64_14 : Record := (3698160658676859375, 2293890363979154429, 1985542553, 2332201342702803568, 1)

private def data64_14_cert : {o : Record // Valid o} :=
  ⟨data64_14, finish data64_14 data64_14_s0.property (by decide +kernel)⟩

private def data64_15_s0 : {v : ℕ // Piece 3698160658676859375 2242418207543994178 1985542553 3591139725605275826 v} :=
  ⟨0, certify 3698160658676859375 2242418207543994178 1985542553 3591139725605275826 0 (by decide +kernel)⟩

private def data64_15 : Record := (3698160658676859375, 2242418207543994178, 1985542553, 3591139725605275826, 0)

private def data64_15_cert : {o : Record // Valid o} :=
  ⟨data64_15, finish data64_15 data64_15_s0.property (by decide +kernel)⟩

private def data64_16_s0 : {v : ℕ // Piece 3698160658676859375 904677366928638726 1985542553 786180071326956192 v} :=
  ⟨1, certify 3698160658676859375 904677366928638726 1985542553 786180071326956192 1 (by decide +kernel)⟩

private def data64_16 : Record := (3698160658676859375, 904677366928638726, 1985542553, 786180071326956192, 1)

private def data64_16_cert : {o : Record // Valid o} :=
  ⟨data64_16, finish data64_16 data64_16_s0.property (by decide +kernel)⟩

private def data64_17_s0 : {v : ℕ // Piece 3698160658676859375 2357080474520107782 1985542553 3575599473208112244 v} :=
  ⟨0, certify 3698160658676859375 2357080474520107782 1985542553 3575599473208112244 0 (by decide +kernel)⟩

private def data64_17 : Record := (3698160658676859375, 2357080474520107782, 1985542553, 3575599473208112244, 0)

private def data64_17_cert : {o : Record // Valid o} :=
  ⟨data64_17, finish data64_17 data64_17_s0.property (by decide +kernel)⟩

private def data64_18_s0 : {v : ℕ // Piece 3698160658676859375 2143798036599522924 1985542553 1269629460889431858 v} :=
  ⟨0, certify 3698160658676859375 2143798036599522924 1985542553 1269629460889431858 0 (by decide +kernel)⟩

private def data64_18 : Record := (3698160658676859375, 2143798036599522924, 1985542553, 1269629460889431858, 0)

private def data64_18_cert : {o : Record // Valid o} :=
  ⟨data64_18, finish data64_18 data64_18_s0.property (by decide +kernel)⟩

private def data64_19_s0 : {v : ℕ // Piece 3698160658676859375 1411252416191074518 1985542553 1623643019333104356 v} :=
  ⟨0, certify 3698160658676859375 1411252416191074518 1985542553 1623643019333104356 0 (by decide +kernel)⟩

private def data64_19 : Record := (3698160658676859375, 1411252416191074518, 1985542553, 1623643019333104356, 0)

private def data64_19_cert : {o : Record // Valid o} :=
  ⟨data64_19, finish data64_19 data64_19_s0.property (by decide +kernel)⟩

private def data64_20_s0 : {v : ℕ // Piece 3698160658676859375 319256216443981350 1985542553 3581444640029749200 v} :=
  ⟨1, certify 3698160658676859375 319256216443981350 1985542553 3581444640029749200 1 (by decide +kernel)⟩

private def data64_20 : Record := (3698160658676859375, 319256216443981350, 1985542553, 3581444640029749200, 1)

private def data64_20_cert : {o : Record // Valid o} :=
  ⟨data64_20, finish data64_20 data64_20_s0.property (by decide +kernel)⟩

private def data64_21_s0 : {v : ℕ // Piece 3698160658676859375 3233151009798270750 1985542553 1129684690243021500 v} :=
  ⟨0, certify 3698160658676859375 3233151009798270750 1985542553 1129684690243021500 0 (by decide +kernel)⟩

private def data64_21 : Record := (3698160658676859375, 3233151009798270750, 1985542553, 1129684690243021500, 0)

private def data64_21_cert : {o : Record // Valid o} :=
  ⟨data64_21, finish data64_21 data64_21_s0.property (by decide +kernel)⟩

private def data64_22_s0 : {v : ℕ // Piece 3698160658676859375 659652486915200625 1985542553 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 659652486915200625 1985542553 1682138752218973125 1 (by decide +kernel)⟩

private def data64_22 : Record := (3698160658676859375, 659652486915200625, 1985542553, 1682138752218973125, 1)

private def data64_22_cert : {o : Record // Valid o} :=
  ⟨data64_22, finish data64_22 data64_22_s0.property (by decide +kernel)⟩

private def data64_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 1985542553 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 1985542553 147926426347074375 0 (by decide +kernel)⟩

private def data64_23 : Record := (3698160658676859375, 443779279041223125, 1985542553, 147926426347074375, 0)

private def data64_23_cert : {o : Record // Valid o} :=
  ⟨data64_23, finish data64_23 data64_23_s0.property (by decide +kernel)⟩


private def runs64 : List Record := [data64_0, data64_1, data64_2, data64_3, data64_4, data64_5, data64_6, data64_7, data64_8, data64_9, data64_10, data64_11, data64_12, data64_13, data64_14, data64_15, data64_16, data64_17, data64_18, data64_19, data64_20, data64_21, data64_22, data64_23]

private lemma cert64 : ∀ o ∈ runs64, Valid o :=
  valid_cons (o := data64_0) data64_0_cert.property (
    valid_cons (o := data64_1) data64_1_cert.property (
    valid_cons (o := data64_2) data64_2_cert.property (
    valid_cons (o := data64_3) data64_3_cert.property (
    valid_cons (o := data64_4) data64_4_cert.property (
    valid_cons (o := data64_5) data64_5_cert.property (
    valid_cons (o := data64_6) data64_6_cert.property (
    valid_cons (o := data64_7) data64_7_cert.property (
    valid_cons (o := data64_8) data64_8_cert.property (
    valid_cons (o := data64_9) data64_9_cert.property (
    valid_cons (o := data64_10) data64_10_cert.property (
    valid_cons (o := data64_11) data64_11_cert.property (
    valid_cons (o := data64_12) data64_12_cert.property (
    valid_cons (o := data64_13) data64_13_cert.property (
    valid_cons (o := data64_14) data64_14_cert.property (
    valid_cons (o := data64_15) data64_15_cert.property (
    valid_cons (o := data64_16) data64_16_cert.property (
    valid_cons (o := data64_17) data64_17_cert.property (
    valid_cons (o := data64_18) data64_18_cert.property (
    valid_cons (o := data64_19) data64_19_cert.property (
    valid_cons (o := data64_20) data64_20_cert.property (
    valid_cons (o := data64_21) data64_21_cert.property (
    valid_cons (o := data64_22) data64_22_cert.property (
    valid_cons (o := data64_23) data64_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row64 : Covered 64 25 17325 :=
  col25 64 (by decide) runs64 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert64 (by decide +kernel)

private def data93_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data93_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 725980905 1160000130248271617 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 725980905 1160000130248271617 0 (by decide +kernel)⟩

private def data93_0 : Record := (3698160658676859375, 1, 2873464553, 1160000130248271617, 1)

private def data93_0_cert : {o : Record // Valid o} :=
  ⟨data93_0, finish data93_0 (join (d := 3698160658676859375) (by decide) data93_0_s0.property data93_0_s1.property) (by decide +kernel)⟩

private def data93_1_s0 : {v : ℕ // Piece 3698160658676859375 910449932880913157 2147483648 2087355429330702992 v} :=
  ⟨1, certify 3698160658676859375 910449932880913157 2147483648 2087355429330702992 1 (by decide +kernel)⟩

private def data93_1_s1 : {v : ℕ // Piece 3698160658676859375 2087355429330702992 725980905 674595224130980494 v} :=
  ⟨1, certify 3698160658676859375 2087355429330702992 725980905 674595224130980494 1 (by decide +kernel)⟩

private def data93_1 : Record := (3698160658676859375, 910449932880913157, 2873464553, 674595224130980494, 0)

private def data93_1_cert : {o : Record // Valid o} :=
  ⟨data93_1, finish data93_1 (join (d := 3698160658676859375) (by decide) data93_1_s0.property data93_1_s1.property) (by decide +kernel)⟩

private def data93_2_s0 : {v : ℕ // Piece 3698160658676859375 2792380037690852549 2147483648 59914182015176144 v} :=
  ⟨0, certify 3698160658676859375 2792380037690852549 2147483648 59914182015176144 0 (by decide +kernel)⟩

private def data93_2_s1 : {v : ℕ // Piece 3698160658676859375 59914182015176144 725980905 1466796288744801733 v} :=
  ⟨1, certify 3698160658676859375 59914182015176144 725980905 1466796288744801733 1 (by decide +kernel)⟩

private def data93_2 : Record := (3698160658676859375, 2792380037690852549, 2873464553, 1466796288744801733, 1)

private def data93_2_cert : {o : Record // Valid o} :=
  ⟨data93_2, finish data93_2 (join (d := 3698160658676859375) (by decide) data93_2_s0.property data93_2_s1.property) (by decide +kernel)⟩

private def data93_3_s0 : {v : ℕ // Piece 3698160658676859375 585602604060994393 2147483648 3190646933135949808 v} :=
  ⟨1, certify 3698160658676859375 585602604060994393 2147483648 3190646933135949808 1 (by decide +kernel)⟩

private def data93_3_s1 : {v : ℕ // Piece 3698160658676859375 3190646933135949808 725980905 2459006358534277856 v} :=
  ⟨0, certify 3698160658676859375 3190646933135949808 725980905 2459006358534277856 0 (by decide +kernel)⟩

private def data93_3 : Record := (3698160658676859375, 585602604060994393, 2873464553, 2459006358534277856, 1)

private def data93_3_cert : {o : Record // Valid o} :=
  ⟨data93_3, finish data93_3 (join (d := 3698160658676859375) (by decide) data93_3_s0.property data93_3_s1.property) (by decide +kernel)⟩

private def data93_4_s0 : {v : ℕ // Piece 3698160658676859375 1690897027737900846 2147483648 482034706329939726 v} :=
  ⟨1, certify 3698160658676859375 1690897027737900846 2147483648 482034706329939726 1 (by decide +kernel)⟩

private def data93_4_s1 : {v : ℕ // Piece 3698160658676859375 482034706329939726 725980905 2460798138489541107 v} :=
  ⟨1, certify 3698160658676859375 482034706329939726 725980905 2460798138489541107 1 (by decide +kernel)⟩

private def data93_4 : Record := (3698160658676859375, 1690897027737900846, 2873464553, 2460798138489541107, 0)

private def data93_4_cert : {o : Record // Valid o} :=
  ⟨data93_4, finish data93_4 (join (d := 3698160658676859375) (by decide) data93_4_s0.property data93_4_s1.property) (by decide +kernel)⟩

private def data93_5_s0 : {v : ℕ // Piece 3698160658676859375 3150569084151788997 2147483648 883245235337737782 v} :=
  ⟨1, certify 3698160658676859375 3150569084151788997 2147483648 883245235337737782 1 (by decide +kernel)⟩

private def data93_5_s1 : {v : ℕ // Piece 3698160658676859375 883245235337737782 725980905 3413320591034951274 v} :=
  ⟨1, certify 3698160658676859375 883245235337737782 725980905 3413320591034951274 1 (by decide +kernel)⟩

private def data93_5 : Record := (3698160658676859375, 3150569084151788997, 2873464553, 3413320591034951274, 0)

private def data93_5_cert : {o : Record // Valid o} :=
  ⟨data93_5, finish data93_5 (join (d := 3698160658676859375) (by decide) data93_5_s0.property data93_5_s1.property) (by decide +kernel)⟩

private def data93_6_s0 : {v : ℕ // Piece 3698160658676859375 1550977638346471429 2147483648 1932334064793516424 v} :=
  ⟨0, certify 3698160658676859375 1550977638346471429 2147483648 1932334064793516424 0 (by decide +kernel)⟩

private def data93_6_s1 : {v : ℕ // Piece 3698160658676859375 1932334064793516424 725980905 674461726189177568 v} :=
  ⟨1, certify 3698160658676859375 1932334064793516424 725980905 674461726189177568 1 (by decide +kernel)⟩

private def data93_6 : Record := (3698160658676859375, 1550977638346471429, 2873464553, 674461726189177568, 1)

private def data93_6_cert : {o : Record // Valid o} :=
  ⟨data93_6, finish data93_6 (join (d := 3698160658676859375) (by decide) data93_6_s0.property data93_6_s1.property) (by decide +kernel)⟩

private def data93_7_s0 : {v : ℕ // Piece 3698160658676859375 859180560248499428 2147483648 2148597517639065893 v} :=
  ⟨0, certify 3698160658676859375 859180560248499428 2147483648 2148597517639065893 0 (by decide +kernel)⟩

private def data93_7_s1 : {v : ℕ // Piece 3698160658676859375 2148597517639065893 725980905 2273121845388931951 v} :=
  ⟨1, certify 3698160658676859375 2148597517639065893 725980905 2273121845388931951 1 (by decide +kernel)⟩

private def data93_7 : Record := (3698160658676859375, 859180560248499428, 2873464553, 2273121845388931951, 1)

private def data93_7_cert : {o : Record // Valid o} :=
  ⟨data93_7, finish data93_7 (join (d := 3698160658676859375) (by decide) data93_7_s0.property data93_7_s1.property) (by decide +kernel)⟩

private def data93_8_s0 : {v : ℕ // Piece 3698160658676859375 295864631743635356 2147483648 3289832859246285161 v} :=
  ⟨0, certify 3698160658676859375 295864631743635356 2147483648 3289832859246285161 0 (by decide +kernel)⟩

private def data93_8_s1 : {v : ℕ // Piece 3698160658676859375 3289832859246285161 725980905 3195872912886943777 v} :=
  ⟨0, certify 3698160658676859375 3289832859246285161 725980905 3195872912886943777 0 (by decide +kernel)⟩

private def data93_8 : Record := (3698160658676859375, 295864631743635356, 2873464553, 3195872912886943777, 0)

private def data93_8_cert : {o : Record // Valid o} :=
  ⟨data93_8, finish data93_8 (join (d := 3698160658676859375) (by decide) data93_8_s0.property data93_8_s1.property) (by decide +kernel)⟩

private def data93_9_s0 : {v : ℕ // Piece 3698160658676859375 3201412560397958692 2147483648 1504267770252183952 v} :=
  ⟨1, certify 3698160658676859375 3201412560397958692 2147483648 1504267770252183952 1 (by decide +kernel)⟩

private def data93_9_s1 : {v : ℕ // Piece 3698160658676859375 1504267770252183952 725980905 3285684287519607464 v} :=
  ⟨1, certify 3698160658676859375 1504267770252183952 725980905 3285684287519607464 1 (by decide +kernel)⟩

private def data93_9 : Record := (3698160658676859375, 3201412560397958692, 2873464553, 3285684287519607464, 0)

private def data93_9_cert : {o : Record // Valid o} :=
  ⟨data93_9, finish data93_9 (join (d := 3698160658676859375) (by decide) data93_9_s0.property data93_9_s1.property) (by decide +kernel)⟩

private def data93_10_s0 : {v : ℕ // Piece 3698160658676859375 2285771517728294919 2147483648 490781446334312739 v} :=
  ⟨0, certify 3698160658676859375 2285771517728294919 2147483648 490781446334312739 0 (by decide +kernel)⟩

private def data93_10_s1 : {v : ℕ // Piece 3698160658676859375 490781446334312739 725980905 291562579684732773 v} :=
  ⟨1, certify 3698160658676859375 490781446334312739 725980905 291562579684732773 1 (by decide +kernel)⟩

private def data93_10 : Record := (3698160658676859375, 2285771517728294919, 2873464553, 291562579684732773, 1)

private def data93_10_cert : {o : Record // Valid o} :=
  ⟨data93_10, finish data93_10 (join (d := 3698160658676859375) (by decide) data93_10_s0.property data93_10_s1.property) (by decide +kernel)⟩

private def data93_11_s0 : {v : ℕ // Piece 3698160658676859375 2376011158967219358 2147483648 3353659492659588723 v} :=
  ⟨1, certify 3698160658676859375 2376011158967219358 2147483648 3353659492659588723 1 (by decide +kernel)⟩

private def data93_11_s1 : {v : ℕ // Piece 3698160658676859375 3353659492659588723 725980905 2233674150195752511 v} :=
  ⟨1, certify 3698160658676859375 3353659492659588723 725980905 2233674150195752511 1 (by decide +kernel)⟩

private def data93_11 : Record := (3698160658676859375, 2376011158967219358, 2873464553, 2233674150195752511, 0)

private def data93_11_cert : {o : Record // Valid o} :=
  ⟨data93_11, finish data93_11 (join (d := 3698160658676859375) (by decide) data93_11_s0.property data93_11_s1.property) (by decide +kernel)⟩

private def data93_12_s0 : {v : ℕ // Piece 3698160658676859375 405939209050254346 2147483648 2253235898659163851 v} :=
  ⟨0, certify 3698160658676859375 405939209050254346 2147483648 2253235898659163851 0 (by decide +kernel)⟩

private def data93_12_s1 : {v : ℕ // Piece 3698160658676859375 2253235898659163851 725980905 3411015359228416232 v} :=
  ⟨1, certify 3698160658676859375 2253235898659163851 725980905 3411015359228416232 1 (by decide +kernel)⟩

private def data93_12 : Record := (3698160658676859375, 405939209050254346, 2873464553, 3411015359228416232, 1)

private def data93_12_cert : {o : Record // Valid o} :=
  ⟨data93_12, finish data93_12 (join (d := 3698160658676859375) (by decide) data93_12_s0.property data93_12_s1.property) (by decide +kernel)⟩

private def data93_13_s0 : {v : ℕ // Piece 3698160658676859375 427360746493182497 2147483648 3620416172060748782 v} :=
  ⟨1, certify 3698160658676859375 427360746493182497 2147483648 3620416172060748782 1 (by decide +kernel)⟩

private def data93_13_s1 : {v : ℕ // Piece 3698160658676859375 3620416172060748782 725980905 614750410139037649 v} :=
  ⟨1, certify 3698160658676859375 3620416172060748782 725980905 614750410139037649 1 (by decide +kernel)⟩

private def data93_13 : Record := (3698160658676859375, 427360746493182497, 2873464553, 614750410139037649, 0)

private def data93_13_cert : {o : Record // Valid o} :=
  ⟨data93_13, finish data93_13 (join (d := 3698160658676859375) (by decide) data93_13_s0.property data93_13_s1.property) (by decide +kernel)⟩

private def data93_14_s0 : {v : ℕ // Piece 3698160658676859375 1308196789133174429 2147483648 2367618064052481299 v} :=
  ⟨0, certify 3698160658676859375 1308196789133174429 2147483648 2367618064052481299 0 (by decide +kernel)⟩

private def data93_14_s1 : {v : ℕ // Piece 3698160658676859375 2367618064052481299 725980905 114093814190928568 v} :=
  ⟨0, certify 3698160658676859375 2367618064052481299 725980905 114093814190928568 0 (by decide +kernel)⟩

private def data93_14 : Record := (3698160658676859375, 1308196789133174429, 2873464553, 114093814190928568, 0)

private def data93_14_cert : {o : Record // Valid o} :=
  ⟨data93_14, finish data93_14 (join (d := 3698160658676859375) (by decide) data93_14_s0.property data93_14_s1.property) (by decide +kernel)⟩

private def data93_15_s0 : {v : ℕ // Piece 3698160658676859375 1325244665681291053 2147483648 2818230010902934393 v} :=
  ⟨1, certify 3698160658676859375 1325244665681291053 2147483648 2818230010902934393 1 (by decide +kernel)⟩

private def data93_15_s1 : {v : ℕ // Piece 3698160658676859375 2818230010902934393 725980905 1620151649652755201 v} :=
  ⟨0, certify 3698160658676859375 2818230010902934393 725980905 1620151649652755201 0 (by decide +kernel)⟩

private def data93_15 : Record := (3698160658676859375, 1325244665681291053, 2873464553, 1620151649652755201, 1)

private def data93_15_cert : {o : Record // Valid o} :=
  ⟨data93_15, finish data93_15 (join (d := 3698160658676859375) (by decide) data93_15_s0.property data93_15_s1.property) (by decide +kernel)⟩

private def data93_16_s0 : {v : ℕ // Piece 3698160658676859375 661446563132658726 2147483648 628482935421292131 v} :=
  ⟨0, certify 3698160658676859375 661446563132658726 2147483648 628482935421292131 0 (by decide +kernel)⟩

private def data93_16_s1 : {v : ℕ // Piece 3698160658676859375 628482935421292131 725980905 2899164152242789317 v} :=
  ⟨1, certify 3698160658676859375 628482935421292131 725980905 2899164152242789317 1 (by decide +kernel)⟩

private def data93_16 : Record := (3698160658676859375, 661446563132658726, 2873464553, 2899164152242789317, 1)

private def data93_16_cert : {o : Record // Valid o} :=
  ⟨data93_16, finish data93_16 (join (d := 3698160658676859375) (by decide) data93_16_s0.property data93_16_s1.property) (by decide +kernel)⟩

private def data93_17_s0 : {v : ℕ // Piece 3698160658676859375 228142724811337782 2147483648 407569588675053867 v} :=
  ⟨0, certify 3698160658676859375 228142724811337782 2147483648 407569588675053867 0 (by decide +kernel)⟩

private def data93_17_s1 : {v : ℕ // Piece 3698160658676859375 407569588675053867 725980905 3000181544859724119 v} :=
  ⟨0, certify 3698160658676859375 407569588675053867 725980905 3000181544859724119 0 (by decide +kernel)⟩

private def data93_17 : Record := (3698160658676859375, 228142724811337782, 2873464553, 3000181544859724119, 0)

private def data93_17_cert : {o : Record // Valid o} :=
  ⟨data93_17, finish data93_17 (join (d := 3698160658676859375) (by decide) data93_17_s0.property data93_17_s1.property) (by decide +kernel)⟩

private def data93_18_s0 : {v : ℕ // Piece 3698160658676859375 2889778225027372299 2147483648 1236912096928960269 v} :=
  ⟨0, certify 3698160658676859375 2889778225027372299 2147483648 1236912096928960269 0 (by decide +kernel)⟩

private def data93_18_s1 : {v : ℕ // Piece 3698160658676859375 1236912096928960269 725980905 2898490691942112483 v} :=
  ⟨0, certify 3698160658676859375 1236912096928960269 725980905 2898490691942112483 0 (by decide +kernel)⟩

private def data93_18 : Record := (3698160658676859375, 2889778225027372299, 2873464553, 2898490691942112483, 0)

private def data93_18_cert : {o : Record // Valid o} :=
  ⟨data93_18, finish data93_18 (join (d := 3698160658676859375) (by decide) data93_18_s0.property data93_18_s1.property) (by decide +kernel)⟩

private def data93_19_s0 : {v : ℕ // Piece 3698160658676859375 2227395336483148893 2147483648 3308565685706989308 v} :=
  ⟨0, certify 3698160658676859375 2227395336483148893 2147483648 3308565685706989308 0 (by decide +kernel)⟩

private def data93_19_s1 : {v : ℕ // Piece 3698160658676859375 3308565685706989308 725980905 947073819213791856 v} :=
  ⟨0, certify 3698160658676859375 3308565685706989308 725980905 947073819213791856 0 (by decide +kernel)⟩

private def data93_19 : Record := (3698160658676859375, 2227395336483148893, 2873464553, 947073819213791856, 0)

private def data93_19_cert : {o : Record // Valid o} :=
  ⟨data93_19, finish data93_19 (join (d := 3698160658676859375) (by decide) data93_19_s0.property data93_19_s1.property) (by decide +kernel)⟩

private def data93_20_s0 : {v : ℕ // Piece 3698160658676859375 3355464910806575100 2147483648 487921278724787475 v} :=
  ⟨1, certify 3698160658676859375 3355464910806575100 2147483648 487921278724787475 1 (by decide +kernel)⟩

private def data93_20_s1 : {v : ℕ // Piece 3698160658676859375 487921278724787475 725980905 1038045609951592950 v} :=
  ⟨1, certify 3698160658676859375 487921278724787475 725980905 1038045609951592950 1 (by decide +kernel)⟩

private def data93_20 : Record := (3698160658676859375, 3355464910806575100, 2873464553, 1038045609951592950, 0)

private def data93_20_cert : {o : Record // Valid o} :=
  ⟨data93_20, finish data93_20 (join (d := 3698160658676859375) (by decide) data93_20_s0.property data93_20_s1.property) (by decide +kernel)⟩

private def data93_21_s0 : {v : ℕ // Piece 3698160658676859375 2867720114672098875 2147483648 2703531963423705750 v} :=
  ⟨1, certify 3698160658676859375 2867720114672098875 2147483648 2703531963423705750 1 (by decide +kernel)⟩

private def data93_21_s1 : {v : ℕ // Piece 3698160658676859375 2703531963423705750 725980905 2416001441087146500 v} :=
  ⟨1, certify 3698160658676859375 2703531963423705750 725980905 2416001441087146500 1 (by decide +kernel)⟩

private def data93_21 : Record := (3698160658676859375, 2867720114672098875, 2873464553, 2416001441087146500, 0)

private def data93_21_cert : {o : Record // Valid o} :=
  ⟨data93_21, finish data93_21 (join (d := 3698160658676859375) (by decide) data93_21_s0.property data93_21_s1.property) (by decide +kernel)⟩

private def data93_22_s0 : {v : ℕ // Piece 3698160658676859375 1142021268481747500 2147483648 456631001943125625 v} :=
  ⟨0, certify 3698160658676859375 1142021268481747500 2147483648 456631001943125625 0 (by decide +kernel)⟩

private def data93_22_s1 : {v : ℕ // Piece 3698160658676859375 456631001943125625 725980905 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 456631001943125625 725980905 1682138752218973125 0 (by decide +kernel)⟩

private def data93_22 : Record := (3698160658676859375, 1142021268481747500, 2873464553, 1682138752218973125, 0)

private def data93_22_cert : {o : Record // Valid o} :=
  ⟨data93_22, finish data93_22 (join (d := 3698160658676859375) (by decide) data93_22_s0.property data93_22_s1.property) (by decide +kernel)⟩

private def data93_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data93_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 725980905 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 725980905 147926426347074375 0 (by decide +kernel)⟩

private def data93_23 : Record := (3698160658676859375, 443779279041223125, 2873464553, 147926426347074375, 0)

private def data93_23_cert : {o : Record // Valid o} :=
  ⟨data93_23, finish data93_23 (join (d := 3698160658676859375) (by decide) data93_23_s0.property data93_23_s1.property) (by decide +kernel)⟩


private def runs93 : List Record := [data93_0, data93_1, data93_2, data93_3, data93_4, data93_5, data93_6, data93_7, data93_8, data93_9, data93_10, data93_11, data93_12, data93_13, data93_14, data93_15, data93_16, data93_17, data93_18, data93_19, data93_20, data93_21, data93_22, data93_23]

private lemma cert93 : ∀ o ∈ runs93, Valid o :=
  valid_cons (o := data93_0) data93_0_cert.property (
    valid_cons (o := data93_1) data93_1_cert.property (
    valid_cons (o := data93_2) data93_2_cert.property (
    valid_cons (o := data93_3) data93_3_cert.property (
    valid_cons (o := data93_4) data93_4_cert.property (
    valid_cons (o := data93_5) data93_5_cert.property (
    valid_cons (o := data93_6) data93_6_cert.property (
    valid_cons (o := data93_7) data93_7_cert.property (
    valid_cons (o := data93_8) data93_8_cert.property (
    valid_cons (o := data93_9) data93_9_cert.property (
    valid_cons (o := data93_10) data93_10_cert.property (
    valid_cons (o := data93_11) data93_11_cert.property (
    valid_cons (o := data93_12) data93_12_cert.property (
    valid_cons (o := data93_13) data93_13_cert.property (
    valid_cons (o := data93_14) data93_14_cert.property (
    valid_cons (o := data93_15) data93_15_cert.property (
    valid_cons (o := data93_16) data93_16_cert.property (
    valid_cons (o := data93_17) data93_17_cert.property (
    valid_cons (o := data93_18) data93_18_cert.property (
    valid_cons (o := data93_19) data93_19_cert.property (
    valid_cons (o := data93_20) data93_20_cert.property (
    valid_cons (o := data93_21) data93_21_cert.property (
    valid_cons (o := data93_22) data93_22_cert.property (
    valid_cons (o := data93_23) data93_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row93 : Covered 93 25 17325 :=
  col25 93 (by decide) runs93 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert93 (by decide +kernel)

private def data97_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data97_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 848452905 7823919047099717867 v} :=
  ⟨0, certify 48076088562799171875 9399789213654990406 848452905 7823919047099717867 0 (by decide +kernel)⟩

private def data97_0 : Record := (48076088562799171875, 1, 2995936553, 7823919047099717867, 1)

private def data97_0_cert : {o : Record // Valid o} :=
  ⟨data97_0, finish data97_0 (join (d := 48076088562799171875) (by decide) data97_0_s0.property data97_0_s1.property) (by decide +kernel)⟩

private def data97_1_s0 : {v : ℕ // Piece 48076088562799171875 12579310389380409382 2147483648 37298344981323951592 v} :=
  ⟨1, certify 48076088562799171875 12579310389380409382 2147483648 37298344981323951592 1 (by decide +kernel)⟩

private def data97_1_s1 : {v : ℕ // Piece 48076088562799171875 37298344981323951592 848452905 20693617530741500069 v} :=
  ⟨1, certify 48076088562799171875 37298344981323951592 848452905 20693617530741500069 1 (by decide +kernel)⟩

private def data97_1 : Record := (48076088562799171875, 12579310389380409382, 2995936553, 20693617530741500069, 0)

private def data97_1_cert : {o : Record // Valid o} :=
  ⟨data97_1, finish data97_1 (join (d := 48076088562799171875) (by decide) data97_1_s0.property data97_1_s1.property) (by decide +kernel)⟩

private def data97_2_s0 : {v : ℕ // Piece 48076088562799171875 11649799776157533624 2147483648 34450909147817489469 v} :=
  ⟨0, certify 48076088562799171875 11649799776157533624 2147483648 34450909147817489469 0 (by decide +kernel)⟩

private def data97_2_s1 : {v : ℕ // Piece 48076088562799171875 34450909147817489469 848452905 26266355619451528758 v} :=
  ⟨1, certify 48076088562799171875 34450909147817489469 848452905 26266355619451528758 1 (by decide +kernel)⟩

private def data97_2 : Record := (48076088562799171875, 11649799776157533624, 2995936553, 26266355619451528758, 1)

private def data97_2_cert : {o : Record // Valid o} :=
  ⟨data97_2, finish data97_2 (join (d := 48076088562799171875) (by decide) data97_2_s0.property data97_2_s1.property) (by decide +kernel)⟩

private def data97_3_s0 : {v : ℕ // Piece 48076088562799171875 20952223785560488793 2147483648 8167281204359223083 v} :=
  ⟨1, certify 48076088562799171875 20952223785560488793 2147483648 8167281204359223083 1 (by decide +kernel)⟩

private def data97_3_s1 : {v : ℕ // Piece 48076088562799171875 8167281204359223083 848452905 40122597058943333281 v} :=
  ⟨1, certify 48076088562799171875 8167281204359223083 848452905 40122597058943333281 1 (by decide +kernel)⟩

private def data97_3 : Record := (48076088562799171875, 20952223785560488793, 2995936553, 40122597058943333281, 0)

private def data97_3_cert : {o : Record // Valid o} :=
  ⟨data97_3, finish data97_3 (join (d := 48076088562799171875) (by decide) data97_3_s0.property data97_3_s1.property) (by decide +kernel)⟩

private def data97_4_s0 : {v : ℕ // Piece 48076088562799171875 4052607570687286646 2147483648 9351976502774730776 v} :=
  ⟨1, certify 48076088562799171875 4052607570687286646 2147483648 9351976502774730776 1 (by decide +kernel)⟩

private def data97_4_s1 : {v : ℕ // Piece 48076088562799171875 9351976502774730776 848452905 41316257564430766582 v} :=
  ⟨0, certify 48076088562799171875 9351976502774730776 848452905 41316257564430766582 0 (by decide +kernel)⟩

private def data97_4 : Record := (48076088562799171875, 4052607570687286646, 2995936553, 41316257564430766582, 1)

private def data97_4_cert : {o : Record // Valid o} :=
  ⟨data97_4, finish data97_4 (join (d := 48076088562799171875) (by decide) data97_4_s0.property data97_4_s1.property) (by decide +kernel)⟩

private def data97_5_s0 : {v : ℕ // Piece 48076088562799171875 1365798394140533472 2147483648 46898302724366166507 v} :=
  ⟨1, certify 48076088562799171875 1365798394140533472 2147483648 46898302724366166507 1 (by decide +kernel)⟩

private def data97_5_s1 : {v : ℕ // Piece 48076088562799171875 46898302724366166507 848452905 5170434288811256724 v} :=
  ⟨0, certify 48076088562799171875 46898302724366166507 848452905 5170434288811256724 0 (by decide +kernel)⟩

private def data97_5 : Record := (48076088562799171875, 1365798394140533472, 2995936553, 5170434288811256724, 1)

private def data97_5_cert : {o : Record // Valid o} :=
  ⟨data97_5, finish data97_5 (join (d := 48076088562799171875) (by decide) data97_5_s0.property data97_5_s1.property) (by decide +kernel)⟩

private def data97_6_s0 : {v : ℕ // Piece 48076088562799171875 8015982426585976504 2147483648 10579862556612670624 v} :=
  ⟨1, certify 48076088562799171875 8015982426585976504 2147483648 10579862556612670624 1 (by decide +kernel)⟩

private def data97_6_s1 : {v : ℕ // Piece 48076088562799171875 10579862556612670624 848452905 22463947715055481343 v} :=
  ⟨0, certify 48076088562799171875 10579862556612670624 848452905 22463947715055481343 0 (by decide +kernel)⟩

private def data97_6 : Record := (48076088562799171875, 8015982426585976504, 2995936553, 22463947715055481343, 1)

private def data97_6_cert : {o : Record // Valid o} :=
  ⟨data97_6, finish data97_6 (join (d := 48076088562799171875) (by decide) data97_6_s0.property data97_6_s1.property) (by decide +kernel)⟩

private def data97_7_s0 : {v : ℕ // Piece 48076088562799171875 10989713601986105578 2147483648 16339806043972428418 v} :=
  ⟨1, certify 48076088562799171875 10989713601986105578 2147483648 16339806043972428418 1 (by decide +kernel)⟩

private def data97_7_s1 : {v : ℕ // Piece 48076088562799171875 16339806043972428418 848452905 45079886990416524626 v} :=
  ⟨0, certify 48076088562799171875 16339806043972428418 848452905 45079886990416524626 0 (by decide +kernel)⟩

private def data97_7 : Record := (48076088562799171875, 10989713601986105578, 2995936553, 45079886990416524626, 1)

private def data97_7_cert : {o : Record // Valid o} :=
  ⟨data97_7, finish data97_7 (join (d := 48076088562799171875) (by decide) data97_7_s0.property data97_7_s1.property) (by decide +kernel)⟩

private def data97_8_s0 : {v : ℕ // Piece 48076088562799171875 1731081217078319031 2147483648 32465814559158997836 v} :=
  ⟨0, certify 48076088562799171875 1731081217078319031 2147483648 32465814559158997836 0 (by decide +kernel)⟩

private def data97_8_s1 : {v : ℕ // Piece 48076088562799171875 32465814559158997836 848452905 27106671673241389377 v} :=
  ⟨0, certify 48076088562799171875 32465814559158997836 848452905 27106671673241389377 0 (by decide +kernel)⟩

private def data97_8 : Record := (48076088562799171875, 1731081217078319031, 2995936553, 27106671673241389377, 0)

private def data97_8_cert : {o : Record // Valid o} :=
  ⟨data97_8, finish data97_8 (join (d := 48076088562799171875) (by decide) data97_8_s0.property data97_8_s1.property) (by decide +kernel)⟩

private def data97_9_s0 : {v : ℕ // Piece 48076088562799171875 16607127966870612917 2147483648 33303707054243893052 v} :=
  ⟨0, certify 48076088562799171875 16607127966870612917 2147483648 33303707054243893052 0 (by decide +kernel)⟩

private def data97_9_s1 : {v : ℕ // Piece 48076088562799171875 33303707054243893052 848452905 13377669512765544289 v} :=
  ⟨1, certify 48076088562799171875 33303707054243893052 848452905 13377669512765544289 1 (by decide +kernel)⟩

private def data97_9 : Record := (48076088562799171875, 16607127966870612917, 2995936553, 13377669512765544289, 1)

private def data97_9_cert : {o : Record // Valid o} :=
  ⟨data97_9, finish data97_9 (join (d := 48076088562799171875) (by decide) data97_9_s0.property data97_9_s1.property) (by decide +kernel)⟩

private def data97_10_s0 : {v : ℕ // Piece 48076088562799171875 14797281821082061994 2147483648 38899513866672292064 v} :=
  ⟨1, certify 48076088562799171875 14797281821082061994 2147483648 38899513866672292064 1 (by decide +kernel)⟩

private def data97_10_s1 : {v : ℕ // Piece 48076088562799171875 38899513866672292064 848452905 40641390275616899923 v} :=
  ⟨1, certify 48076088562799171875 38899513866672292064 848452905 40641390275616899923 1 (by decide +kernel)⟩

private def data97_10 : Record := (48076088562799171875, 14797281821082061994, 2995936553, 40641390275616899923, 0)

private def data97_10_cert : {o : Record // Valid o} :=
  ⟨data97_10, finish data97_10 (join (d := 48076088562799171875) (by decide) data97_10_s0.property data97_10_s1.property) (by decide +kernel)⟩

private def data97_11_s0 : {v : ℕ // Piece 48076088562799171875 29245246566476806383 2147483648 38923746785306155248 v} :=
  ⟨1, certify 48076088562799171875 29245246566476806383 2147483648 38923746785306155248 1 (by decide +kernel)⟩

private def data97_11_s1 : {v : ℕ // Piece 48076088562799171875 38923746785306155248 848452905 32057715682383620061 v} :=
  ⟨0, certify 48076088562799171875 38923746785306155248 848452905 32057715682383620061 0 (by decide +kernel)⟩

private def data97_11 : Record := (48076088562799171875, 29245246566476806383, 2995936553, 32057715682383620061, 1)

private def data97_11_cert : {o : Record // Valid o} :=
  ⟨data97_11, finish data97_11 (join (d := 48076088562799171875) (by decide) data97_11_s0.property data97_11_s1.property) (by decide +kernel)⟩

private def data97_12_s0 : {v : ℕ // Piece 48076088562799171875 29255703999551944771 2147483648 38790894281653367026 v} :=
  ⟨0, certify 48076088562799171875 29255703999551944771 2147483648 38790894281653367026 0 (by decide +kernel)⟩

private def data97_12_s1 : {v : ℕ // Piece 48076088562799171875 38790894281653367026 848452905 24695702379422782832 v} :=
  ⟨0, certify 48076088562799171875 38790894281653367026 848452905 24695702379422782832 0 (by decide +kernel)⟩

private def data97_12 : Record := (48076088562799171875, 29255703999551944771, 2995936553, 24695702379422782832, 0)

private def data97_12_cert : {o : Record // Valid o} :=
  ⟨data97_12, finish data97_12 (join (d := 48076088562799171875) (by decide) data97_12_s0.property data97_12_s1.property) (by decide +kernel)⟩

private def data97_13_s0 : {v : ℕ // Piece 48076088562799171875 33934874748928668847 2147483648 45946551762656019382 v} :=
  ⟨1, certify 48076088562799171875 33934874748928668847 2147483648 45946551762656019382 1 (by decide +kernel)⟩

private def data97_13_s1 : {v : ℕ // Piece 48076088562799171875 45946551762656019382 848452905 9236563469147829974 v} :=
  ⟨0, certify 48076088562799171875 45946551762656019382 848452905 9236563469147829974 0 (by decide +kernel)⟩

private def data97_13 : Record := (48076088562799171875, 33934874748928668847, 2995936553, 9236563469147829974, 1)

private def data97_13_cert : {o : Record // Valid o} :=
  ⟨data97_13, finish data97_13 (join (d := 48076088562799171875) (by decide) data97_13_s0.property data97_13_s1.property) (by decide +kernel)⟩

private def data97_14_s0 : {v : ℕ // Piece 48076088562799171875 21012409040755147629 2147483648 11772535600845116124 v} :=
  ⟨0, certify 48076088562799171875 21012409040755147629 2147483648 11772535600845116124 0 (by decide +kernel)⟩

private def data97_14_s1 : {v : ℕ // Piece 48076088562799171875 11772535600845116124 848452905 39253701936582643593 v} :=
  ⟨0, certify 48076088562799171875 11772535600845116124 848452905 39253701936582643593 0 (by decide +kernel)⟩

private def data97_14 : Record := (48076088562799171875, 21012409040755147629, 2995936553, 39253701936582643593, 0)

private def data97_14_cert : {o : Record // Valid o} :=
  ⟨data97_14, finish data97_14 (join (d := 48076088562799171875) (by decide) data97_14_s0.property data97_14_s1.property) (by decide +kernel)⟩

private def data97_15_s0 : {v : ℕ // Piece 48076088562799171875 19386680947127586578 2147483648 3809722454360323793 v} :=
  ⟨1, certify 48076088562799171875 19386680947127586578 2147483648 3809722454360323793 1 (by decide +kernel)⟩

private def data97_15_s1 : {v : ℕ // Piece 48076088562799171875 3809722454360323793 848452905 42361062419417661001 v} :=
  ⟨0, certify 48076088562799171875 3809722454360323793 848452905 42361062419417661001 0 (by decide +kernel)⟩

private def data97_15 : Record := (48076088562799171875, 19386680947127586578, 2995936553, 42361062419417661001, 1)

private def data97_15_cert : {o : Record // Valid o} :=
  ⟨data97_15, finish data97_15 (join (d := 48076088562799171875) (by decide) data97_15_s0.property data97_15_s1.property) (by decide +kernel)⟩

private def data97_16_s0 : {v : ℕ // Piece 48076088562799171875 33783224990622168026 2147483648 8810463600562005431 v} :=
  ⟨1, certify 48076088562799171875 33783224990622168026 2147483648 8810463600562005431 1 (by decide +kernel)⟩

private def data97_16_s1 : {v : ℕ // Piece 48076088562799171875 8810463600562005431 848452905 22438550663784086167 v} :=
  ⟨0, certify 48076088562799171875 8810463600562005431 848452905 22438550663784086167 0 (by decide +kernel)⟩

private def data97_16 : Record := (48076088562799171875, 33783224990622168026, 2995936553, 22438550663784086167, 1)

private def data97_16_cert : {o : Record // Valid o} :=
  ⟨data97_16, finish data97_16 (join (d := 48076088562799171875) (by decide) data97_16_s0.property data97_16_s1.property) (by decide +kernel)⟩

private def data97_17_s0 : {v : ℕ // Piece 48076088562799171875 25343750309445068382 2147483648 20643204819654943092 v} :=
  ⟨1, certify 48076088562799171875 25343750309445068382 2147483648 20643204819654943092 1 (by decide +kernel)⟩

private def data97_17_s1 : {v : ℕ // Piece 48076088562799171875 20643204819654943092 848452905 19296645933605993694 v} :=
  ⟨0, certify 48076088562799171875 20643204819654943092 848452905 19296645933605993694 0 (by decide +kernel)⟩

private def data97_17 : Record := (48076088562799171875, 25343750309445068382, 2995936553, 19296645933605993694, 1)

private def data97_17_cert : {o : Record // Valid o} :=
  ⟨data97_17, finish data97_17 (join (d := 48076088562799171875) (by decide) data97_17_s0.property data97_17_s1.property) (by decide +kernel)⟩

private def data97_18_s0 : {v : ℕ // Piece 48076088562799171875 47378122668558198999 2147483648 42772724162161944219 v} :=
  ⟨1, certify 48076088562799171875 47378122668558198999 2147483648 42772724162161944219 1 (by decide +kernel)⟩

private def data97_18_s1 : {v : ℕ // Piece 48076088562799171875 42772724162161944219 848452905 25656196838207830758 v} :=
  ⟨0, certify 48076088562799171875 42772724162161944219 848452905 25656196838207830758 0 (by decide +kernel)⟩

private def data97_18 : Record := (48076088562799171875, 47378122668558198999, 2995936553, 25656196838207830758, 1)

private def data97_18_cert : {o : Record // Valid o} :=
  ⟨data97_18, finish data97_18 (join (d := 48076088562799171875) (by decide) data97_18_s0.property data97_18_s1.property) (by decide +kernel)⟩

private def data97_19_s0 : {v : ℕ // Piece 48076088562799171875 30528306175838587668 2147483648 14124319542584288208 v} :=
  ⟨1, certify 48076088562799171875 30528306175838587668 2147483648 14124319542584288208 1 (by decide +kernel)⟩

private def data97_19_s1 : {v : ℕ // Piece 48076088562799171875 14124319542584288208 848452905 19015612390947011031 v} :=
  ⟨1, certify 48076088562799171875 14124319542584288208 848452905 19015612390947011031 1 (by decide +kernel)⟩

private def data97_19 : Record := (48076088562799171875, 30528306175838587668, 2995936553, 19015612390947011031, 0)

private def data97_19_cert : {o : Record // Valid o} :=
  ⟨data97_19, finish data97_19 (join (d := 48076088562799171875) (by decide) data97_19_s0.property data97_19_s1.property) (by decide +kernel)⟩

private def data97_20_s0 : {v : ℕ // Piece 48076088562799171875 43755936974931696525 2147483648 10969098275941773525 v} :=
  ⟨1, certify 48076088562799171875 43755936974931696525 2147483648 10969098275941773525 1 (by decide +kernel)⟩

private def data97_20_s1 : {v : ℕ // Piece 48076088562799171875 10969098275941773525 848452905 43293286316542515300 v} :=
  ⟨1, certify 48076088562799171875 10969098275941773525 848452905 43293286316542515300 1 (by decide +kernel)⟩

private def data97_20 : Record := (48076088562799171875, 43755936974931696525, 2995936553, 43293286316542515300, 0)

private def data97_20_cert : {o : Record // Valid o} :=
  ⟨data97_20, finish data97_20 (join (d := 48076088562799171875) (by decide) data97_20_s0.property data97_20_s1.property) (by decide +kernel)⟩

private def data97_21_s0 : {v : ℕ // Piece 48076088562799171875 16384092219709362000 2147483648 37533323933226972000 v} :=
  ⟨1, certify 48076088562799171875 16384092219709362000 2147483648 37533323933226972000 1 (by decide +kernel)⟩

private def data97_21_s1 : {v : ℕ // Piece 48076088562799171875 37533323933226972000 848452905 33632870425835650875 v} :=
  ⟨1, certify 48076088562799171875 37533323933226972000 848452905 33632870425835650875 1 (by decide +kernel)⟩

private def data97_21 : Record := (48076088562799171875, 16384092219709362000, 2995936553, 33632870425835650875, 0)

private def data97_21_cert : {o : Record // Valid o} :=
  ⟨data97_21, finish data97_21 (join (d := 48076088562799171875) (by decide) data97_21_s0.property data97_21_s1.property) (by decide +kernel)⟩

private def data97_22_s0 : {v : ℕ // Piece 48076088562799171875 8586733050203056875 2147483648 34253479460155606875 v} :=
  ⟨0, certify 48076088562799171875 8586733050203056875 2147483648 34253479460155606875 0 (by decide +kernel)⟩

private def data97_22_s1 : {v : ℕ // Piece 48076088562799171875 34253479460155606875 848452905 25214270717619466875 v} :=
  ⟨1, certify 48076088562799171875 34253479460155606875 848452905 25214270717619466875 1 (by decide +kernel)⟩

private def data97_22 : Record := (48076088562799171875, 8586733050203056875, 2995936553, 25214270717619466875, 1)

private def data97_22_cert : {o : Record // Valid o} :=
  ⟨data97_22, finish data97_22 (join (d := 48076088562799171875) (by decide) data97_22_s0.property data97_22_s1.property) (by decide +kernel)⟩

private def data97_23_s0 : {v : ℕ // Piece 48076088562799171875 17235913034252941875 2147483648 32087457464970166875 v} :=
  ⟨1, certify 48076088562799171875 17235913034252941875 2147483648 32087457464970166875 1 (by decide +kernel)⟩

private def data97_23_s1 : {v : ℕ // Piece 48076088562799171875 32087457464970166875 848452905 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 32087457464970166875 848452905 9868706842348777500 1 (by decide +kernel)⟩

private def data97_23 : Record := (48076088562799171875, 17235913034252941875, 2995936553, 9868706842348777500, 0)

private def data97_23_cert : {o : Record // Valid o} :=
  ⟨data97_23, finish data97_23 (join (d := 48076088562799171875) (by decide) data97_23_s0.property data97_23_s1.property) (by decide +kernel)⟩

private def data97_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data97_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 848452905 36981606586768593750 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 848452905 36981606586768593750 0 (by decide +kernel)⟩

private def data97_24 : Record := (48076088562799171875, 22188963952061156250, 2995936553, 36981606586768593750, 1)

private def data97_24_cert : {o : Record // Valid o} :=
  ⟨data97_24, finish data97_24 (join (d := 48076088562799171875) (by decide) data97_24_s0.property data97_24_s1.property) (by decide +kernel)⟩


private def runs97 : List Record := [data97_0, data97_1, data97_2, data97_3, data97_4, data97_5, data97_6, data97_7, data97_8, data97_9, data97_10, data97_11, data97_12, data97_13, data97_14, data97_15, data97_16, data97_17, data97_18, data97_19, data97_20, data97_21, data97_22, data97_23, data97_24]

private lemma cert97 : ∀ o ∈ runs97, Valid o :=
  valid_cons (o := data97_0) data97_0_cert.property (
    valid_cons (o := data97_1) data97_1_cert.property (
    valid_cons (o := data97_2) data97_2_cert.property (
    valid_cons (o := data97_3) data97_3_cert.property (
    valid_cons (o := data97_4) data97_4_cert.property (
    valid_cons (o := data97_5) data97_5_cert.property (
    valid_cons (o := data97_6) data97_6_cert.property (
    valid_cons (o := data97_7) data97_7_cert.property (
    valid_cons (o := data97_8) data97_8_cert.property (
    valid_cons (o := data97_9) data97_9_cert.property (
    valid_cons (o := data97_10) data97_10_cert.property (
    valid_cons (o := data97_11) data97_11_cert.property (
    valid_cons (o := data97_12) data97_12_cert.property (
    valid_cons (o := data97_13) data97_13_cert.property (
    valid_cons (o := data97_14) data97_14_cert.property (
    valid_cons (o := data97_15) data97_15_cert.property (
    valid_cons (o := data97_16) data97_16_cert.property (
    valid_cons (o := data97_17) data97_17_cert.property (
    valid_cons (o := data97_18) data97_18_cert.property (
    valid_cons (o := data97_19) data97_19_cert.property (
    valid_cons (o := data97_20) data97_20_cert.property (
    valid_cons (o := data97_21) data97_21_cert.property (
    valid_cons (o := data97_22) data97_22_cert.property (
    valid_cons (o := data97_23) data97_23_cert.property (
    valid_cons (o := data97_24) data97_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row97 : Covered 97 26 225225 :=
  col26 97 (by decide) runs97 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert97 (by decide +kernel)

private def data109_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data109_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 1215868905 963813623782947242 v} :=
  ⟨1, certify 48076088562799171875 9399789213654990406 1215868905 963813623782947242 1 (by decide +kernel)⟩

private def data109_0 : Record := (48076088562799171875, 1, 3363352553, 963813623782947242, 0)

private def data109_0_cert : {o : Record // Valid o} :=
  ⟨data109_0, finish data109_0 (join (d := 48076088562799171875) (by decide) data109_0_s0.property data109_0_s1.property) (by decide +kernel)⟩

private def data109_1_s0 : {v : ℕ // Piece 48076088562799171875 13016129079943038757 2147483648 6985928797081259092 v} :=
  ⟨1, certify 48076088562799171875 13016129079943038757 2147483648 6985928797081259092 1 (by decide +kernel)⟩

private def data109_1_s1 : {v : ℕ // Piece 48076088562799171875 6985928797081259092 1215868905 1011885391023726944 v} :=
  ⟨0, certify 48076088562799171875 6985928797081259092 1215868905 1011885391023726944 0 (by decide +kernel)⟩

private def data109_1 : Record := (48076088562799171875, 13016129079943038757, 3363352553, 1011885391023726944, 1)

private def data109_1_cert : {o : Record // Valid o} :=
  ⟨data109_1, finish data109_1 (join (d := 48076088562799171875) (by decide) data109_1_s0.property data109_1_s1.property) (by decide +kernel)⟩

private def data109_2_s0 : {v : ℕ // Piece 48076088562799171875 63092825274719874 2147483648 38520097014757310094 v} :=
  ⟨0, certify 48076088562799171875 63092825274719874 2147483648 38520097014757310094 0 (by decide +kernel)⟩

private def data109_2_s1 : {v : ℕ // Piece 48076088562799171875 38520097014757310094 1215868905 39671697285667403133 v} :=
  ⟨1, certify 48076088562799171875 38520097014757310094 1215868905 39671697285667403133 1 (by decide +kernel)⟩

private def data109_2 : Record := (48076088562799171875, 63092825274719874, 3363352553, 39671697285667403133, 1)

private def data109_2_cert : {o : Record // Valid o} :=
  ⟨data109_2, finish data109_2 (join (d := 48076088562799171875) (by decide) data109_2_s0.property data109_2_s1.property) (by decide +kernel)⟩

private def data109_3_s0 : {v : ℕ // Piece 48076088562799171875 30519079329371053793 2147483648 45116813399418456833 v} :=
  ⟨1, certify 48076088562799171875 30519079329371053793 2147483648 45116813399418456833 1 (by decide +kernel)⟩

private def data109_3_s1 : {v : ℕ // Piece 48076088562799171875 45116813399418456833 1215868905 7789215773471817031 v} :=
  ⟨0, certify 48076088562799171875 45116813399418456833 1215868905 7789215773471817031 0 (by decide +kernel)⟩

private def data109_3 : Record := (48076088562799171875, 30519079329371053793, 3363352553, 7789215773471817031, 1)

private def data109_3_cert : {o : Record // Valid o} :=
  ⟨data109_3, finish data109_3 (join (d := 48076088562799171875) (by decide) data109_3_s0.property data109_3_s1.property) (by decide +kernel)⟩

private def data109_4_s0 : {v : ℕ // Piece 48076088562799171875 20327382231318648521 2147483648 32789614343187777026 v} :=
  ⟨1, certify 48076088562799171875 20327382231318648521 2147483648 32789614343187777026 1 (by decide +kernel)⟩

private def data109_4_s1 : {v : ℕ // Piece 48076088562799171875 32789614343187777026 1215868905 15101289236350985332 v} :=
  ⟨0, certify 48076088562799171875 32789614343187777026 1215868905 15101289236350985332 0 (by decide +kernel)⟩

private def data109_4 : Record := (48076088562799171875, 20327382231318648521, 3363352553, 15101289236350985332, 1)

private def data109_4_cert : {o : Record // Valid o} :=
  ⟨data109_4, finish data109_4 (join (d := 48076088562799171875) (by decide) data109_4_s0.property data109_4_s1.property) (by decide +kernel)⟩

private def data109_5_s0 : {v : ℕ // Piece 48076088562799171875 47740023073923533472 2147483648 2100651334984650882 v} :=
  ⟨1, certify 48076088562799171875 47740023073923533472 2147483648 2100651334984650882 1 (by decide +kernel)⟩

private def data109_5_s1 : {v : ℕ // Piece 48076088562799171875 2100651334984650882 1215868905 38231781759728021724 v} :=
  ⟨0, certify 48076088562799171875 2100651334984650882 1215868905 38231781759728021724 0 (by decide +kernel)⟩

private def data109_5 : Record := (48076088562799171875, 47740023073923533472, 3363352553, 38231781759728021724, 1)

private def data109_5_cert : {o : Record // Valid o} :=
  ⟨data109_5, finish data109_5 (join (d := 48076088562799171875) (by decide) data109_5_s0.property data109_5_s1.property) (by decide +kernel)⟩

private def data109_6_s0 : {v : ℕ // Piece 48076088562799171875 32488242138457197754 2147483648 2593923710414232499 v} :=
  ⟨1, certify 48076088562799171875 32488242138457197754 2147483648 2593923710414232499 1 (by decide +kernel)⟩

private def data109_6_s1 : {v : ℕ // Piece 48076088562799171875 2593923710414232499 1215868905 41707803154761878843 v} :=
  ⟨0, certify 48076088562799171875 2593923710414232499 1215868905 41707803154761878843 0 (by decide +kernel)⟩

private def data109_6 : Record := (48076088562799171875, 32488242138457197754, 3363352553, 41707803154761878843, 1)

private def data109_6_cert : {o : Record // Valid o} :=
  ⟨data109_6, finish data109_6 (join (d := 48076088562799171875) (by decide) data109_6_s0.property data109_6_s1.property) (by decide +kernel)⟩

private def data109_7_s0 : {v : ℕ // Piece 48076088562799171875 16209793010330531203 2147483648 278860661403466543 v} :=
  ⟨1, certify 48076088562799171875 16209793010330531203 2147483648 278860661403466543 1 (by decide +kernel)⟩

private def data109_7_s1 : {v : ℕ // Piece 48076088562799171875 278860661403466543 1215868905 17952552566916589001 v} :=
  ⟨1, certify 48076088562799171875 278860661403466543 1215868905 17952552566916589001 1 (by decide +kernel)⟩

private def data109_7 : Record := (48076088562799171875, 16209793010330531203, 3363352553, 17952552566916589001, 0)

private def data109_7_cert : {o : Record // Valid o} :=
  ⟨data109_7, finish data109_7 (join (d := 48076088562799171875) (by decide) data109_7_s0.property data109_7_s1.property) (by decide +kernel)⟩

private def data109_8_s0 : {v : ℕ // Piece 48076088562799171875 42176304473149077156 2147483648 45903397671207718461 v} :=
  ⟨0, certify 48076088562799171875 42176304473149077156 2147483648 45903397671207718461 0 (by decide +kernel)⟩

private def data109_8_s1 : {v : ℕ // Piece 48076088562799171875 45903397671207718461 1215868905 15758016848326481877 v} :=
  ⟨1, certify 48076088562799171875 45903397671207718461 1215868905 15758016848326481877 1 (by decide +kernel)⟩

private def data109_8 : Record := (48076088562799171875, 42176304473149077156, 3363352553, 15758016848326481877, 1)

private def data109_8_cert : {o : Record // Valid o} :=
  ⟨data109_8, finish data109_8 (join (d := 48076088562799171875) (by decide) data109_8_s0.property data109_8_s1.property) (by decide +kernel)⟩

private def data109_9_s0 : {v : ℕ // Piece 48076088562799171875 15823811181843586667 2147483648 37620552659252079302 v} :=
  ⟨1, certify 48076088562799171875 15823811181843586667 2147483648 37620552659252079302 1 (by decide +kernel)⟩

private def data109_9_s1 : {v : ℕ // Piece 48076088562799171875 37620552659252079302 1215868905 3891779534137981789 v} :=
  ⟨0, certify 48076088562799171875 37620552659252079302 1215868905 3891779534137981789 0 (by decide +kernel)⟩

private def data109_9 : Record := (48076088562799171875, 15823811181843586667, 3363352553, 3891779534137981789, 1)

private def data109_9_cert : {o : Record // Valid o} :=
  ⟨data109_9, finish data109_9 (join (d := 48076088562799171875) (by decide) data109_9_s0.property data109_9_s1.property) (by decide +kernel)⟩

private def data109_10_s0 : {v : ℕ // Piece 48076088562799171875 33244929465899077619 2147483648 43769837625144338939 v} :=
  ⟨1, certify 48076088562799171875 33244929465899077619 2147483648 43769837625144338939 1 (by decide +kernel)⟩

private def data109_10_s1 : {v : ℕ // Piece 48076088562799171875 43769837625144338939 1215868905 36854022714998383048 v} :=
  ⟨0, certify 48076088562799171875 43769837625144338939 1215868905 36854022714998383048 0 (by decide +kernel)⟩

private def data109_10 : Record := (48076088562799171875, 33244929465899077619, 3363352553, 36854022714998383048, 1)

private def data109_10_cert : {o : Record // Valid o} :=
  ⟨data109_10, finish data109_10 (join (d := 48076088562799171875) (by decide) data109_10_s0.property data109_10_s1.property) (by decide +kernel)⟩

private def data109_11_s0 : {v : ℕ // Piece 48076088562799171875 42674059337042498883 2147483648 19401968968826466498 v} :=
  ⟨1, certify 48076088562799171875 42674059337042498883 2147483648 19401968968826466498 1 (by decide +kernel)⟩

private def data109_11_s1 : {v : ℕ // Piece 48076088562799171875 19401968968826466498 1215868905 21840100800532368186 v} :=
  ⟨1, certify 48076088562799171875 19401968968826466498 1215868905 21840100800532368186 1 (by decide +kernel)⟩

private def data109_11 : Record := (48076088562799171875, 42674059337042498883, 3363352553, 21840100800532368186, 0)

private def data109_11_cert : {o : Record // Valid o} :=
  ⟨data109_11, finish data109_11 (join (d := 48076088562799171875) (by decide) data109_11_s0.property data109_11_s1.property) (by decide +kernel)⟩

private def data109_12_s0 : {v : ℕ // Piece 48076088562799171875 6192462292225499146 2147483648 43779380990138021401 v} :=
  ⟨0, certify 48076088562799171875 6192462292225499146 2147483648 43779380990138021401 0 (by decide +kernel)⟩

private def data109_12_s1 : {v : ℕ // Piece 48076088562799171875 43779380990138021401 1215868905 19071463361657289707 v} :=
  ⟨1, certify 48076088562799171875 43779380990138021401 1215868905 19071463361657289707 1 (by decide +kernel)⟩

private def data109_12 : Record := (48076088562799171875, 6192462292225499146, 3363352553, 19071463361657289707, 1)

private def data109_12_cert : {o : Record // Valid o} :=
  ⟨data109_12, finish data109_12 (join (d := 48076088562799171875) (by decide) data109_12_s0.property data109_12_s1.property) (by decide +kernel)⟩

private def data109_13_s0 : {v : ℕ // Piece 48076088562799171875 6685897081176828847 2147483648 30789786823456385632 v} :=
  ⟨0, certify 48076088562799171875 6685897081176828847 2147483648 30789786823456385632 0 (by decide +kernel)⟩

private def data109_13_s1 : {v : ℕ // Piece 48076088562799171875 30789786823456385632 1215868905 12922946812118908724 v} :=
  ⟨0, certify 48076088562799171875 30789786823456385632 1215868905 12922946812118908724 0 (by decide +kernel)⟩

private def data109_13 : Record := (48076088562799171875, 6685897081176828847, 3363352553, 12922946812118908724, 0)

private def data109_13_cert : {o : Record // Valid o} :=
  ⟨data109_13, finish data109_13 (join (d := 48076088562799171875) (by decide) data109_13_s0.property data109_13_s1.property) (by decide +kernel)⟩

private def data109_14_s0 : {v : ℕ // Piece 48076088562799171875 28727302571597145129 2147483648 7304589541143616749 v} :=
  ⟨0, certify 48076088562799171875 28727302571597145129 2147483648 7304589541143616749 0 (by decide +kernel)⟩

private def data109_14_s1 : {v : ℕ // Piece 48076088562799171875 7304589541143616749 1215868905 21408145195163987343 v} :=
  ⟨0, certify 48076088562799171875 7304589541143616749 1215868905 21408145195163987343 0 (by decide +kernel)⟩

private def data109_14 : Record := (48076088562799171875, 28727302571597145129, 3363352553, 21408145195163987343, 0)

private def data109_14_cert : {o : Record // Valid o} :=
  ⟨data109_14, finish data109_14 (join (d := 48076088562799171875) (by decide) data109_14_s0.property data109_14_s1.property) (by decide +kernel)⟩

private def data109_15_s0 : {v : ℕ // Piece 48076088562799171875 3821412991296242828 2147483648 1055417593380776918 v} :=
  ⟨1, certify 48076088562799171875 3821412991296242828 2147483648 1055417593380776918 1 (by decide +kernel)⟩

private def data109_15_s1 : {v : ℕ // Piece 48076088562799171875 1055417593380776918 1215868905 30842040230900692876 v} :=
  ⟨0, certify 48076088562799171875 1055417593380776918 1215868905 30842040230900692876 0 (by decide +kernel)⟩

private def data109_15 : Record := (48076088562799171875, 3821412991296242828, 3363352553, 30842040230900692876, 1)

private def data109_15_cert : {o : Record // Valid o} :=
  ⟨data109_15, finish data109_15 (join (d := 48076088562799171875) (by decide) data109_15_s0.property data109_15_s1.property) (by decide +kernel)⟩

private def data109_16_s0 : {v : ℕ // Piece 48076088562799171875 35413868132325368651 2147483648 47917193534553099806 v} :=
  ⟨0, certify 48076088562799171875 35413868132325368651 2147483648 47917193534553099806 0 (by decide +kernel)⟩

private def data109_16_s1 : {v : ℕ // Piece 48076088562799171875 47917193534553099806 1215868905 45798229913236882417 v} :=
  ⟨1, certify 48076088562799171875 47917193534553099806 1215868905 45798229913236882417 1 (by decide +kernel)⟩

private def data109_16 : Record := (48076088562799171875, 35413868132325368651, 3363352553, 45798229913236882417, 1)

private def data109_16_cert : {o : Record // Valid o} :=
  ⟨data109_16, finish data109_16 (join (d := 48076088562799171875) (by decide) data109_16_s0.property data109_16_s1.property) (by decide +kernel)⟩

private def data109_17_s0 : {v : ℕ // Piece 48076088562799171875 22632127777016258382 2147483648 24616253038528426842 v} :=
  ⟨0, certify 48076088562799171875 22632127777016258382 2147483648 24616253038528426842 0 (by decide +kernel)⟩

private def data109_17_s1 : {v : ℕ // Piece 48076088562799171875 24616253038528426842 1215868905 46368434861046751194 v} :=
  ⟨0, certify 48076088562799171875 24616253038528426842 1215868905 46368434861046751194 0 (by decide +kernel)⟩

private def data109_17 : Record := (48076088562799171875, 22632127777016258382, 3363352553, 46368434861046751194, 0)

private def data109_17_cert : {o : Record // Valid o} :=
  ⟨data109_17, finish data109_17 (join (d := 48076088562799171875) (by decide) data109_17_s0.property data109_17_s1.property) (by decide +kernel)⟩

private def data109_18_s0 : {v : ℕ // Piece 48076088562799171875 986607886994372124 2147483648 35068020932852607969 v} :=
  ⟨0, certify 48076088562799171875 986607886994372124 2147483648 35068020932852607969 0 (by decide +kernel)⟩

private def data109_18_s1 : {v : ℕ // Piece 48076088562799171875 35068020932852607969 1215868905 12960334034438060133 v} :=
  ⟨1, certify 48076088562799171875 35068020932852607969 1215868905 12960334034438060133 1 (by decide +kernel)⟩

private def data109_18 : Record := (48076088562799171875, 986607886994372124, 3363352553, 12960334034438060133, 1)

private def data109_18_cert : {o : Record // Valid o} :=
  ⟨data109_18, finish data109_18 (join (d := 48076088562799171875) (by decide) data109_18_s0.property data109_18_s1.property) (by decide +kernel)⟩

private def data109_19_s0 : {v : ℕ // Piece 48076088562799171875 616263040884607668 2147483648 44634917601989501958 v} :=
  ⟨1, certify 48076088562799171875 616263040884607668 2147483648 44634917601989501958 1 (by decide +kernel)⟩

private def data109_19_s1 : {v : ℕ // Piece 48076088562799171875 44634917601989501958 1215868905 61233904888370406 v} :=
  ⟨0, certify 48076088562799171875 44634917601989501958 1215868905 61233904888370406 0 (by decide +kernel)⟩

private def data109_19 : Record := (48076088562799171875, 616263040884607668, 3363352553, 61233904888370406, 1)

private def data109_19_cert : {o : Record // Valid o} :=
  ⟨data109_19, finish data109_19 (join (d := 48076088562799171875) (by decide) data109_19_s0.property data109_19_s1.property) (by decide +kernel)⟩

private def data109_20_s0 : {v : ℕ // Piece 48076088562799171875 43233892839037165275 2147483648 34095653496069507900 v} :=
  ⟨0, certify 48076088562799171875 43233892839037165275 2147483648 34095653496069507900 0 (by decide +kernel)⟩

private def data109_20_s1 : {v : ℕ // Piece 48076088562799171875 34095653496069507900 1215868905 17109640636616405925 v} :=
  ⟨0, certify 48076088562799171875 34095653496069507900 1215868905 17109640636616405925 0 (by decide +kernel)⟩

private def data109_20 : Record := (48076088562799171875, 43233892839037165275, 3363352553, 17109640636616405925, 0)

private def data109_20_cert : {o : Record // Valid o} :=
  ⟨data109_20, finish data109_20 (join (d := 48076088562799171875) (by decide) data109_20_s0.property data109_20_s1.property) (by decide +kernel)⟩

private def data109_21_s0 : {v : ℕ // Piece 48076088562799171875 5022323646100783875 2147483648 7215088697016175125 v} :=
  ⟨0, certify 48076088562799171875 5022323646100783875 2147483648 7215088697016175125 0 (by decide +kernel)⟩

private def data109_21_s1 : {v : ℕ // Piece 48076088562799171875 7215088697016175125 1215868905 33574401482615463375 v} :=
  ⟨0, certify 48076088562799171875 7215088697016175125 1215868905 33574401482615463375 0 (by decide +kernel)⟩

private def data109_21 : Record := (48076088562799171875, 5022323646100783875, 3363352553, 33574401482615463375, 0)

private def data109_21_cert : {o : Record // Valid o} :=
  ⟨data109_21, finish data109_21 (join (d := 48076088562799171875) (by decide) data109_21_s0.property data109_21_s1.property) (by decide +kernel)⟩

private def data109_22_s0 : {v : ℕ // Piece 48076088562799171875 7388119714189213125 2147483648 20045526257650044375 v} :=
  ⟨1, certify 48076088562799171875 7388119714189213125 2147483648 20045526257650044375 1 (by decide +kernel)⟩

private def data109_22_s1 : {v : ℕ // Piece 48076088562799171875 20045526257650044375 1215868905 1095831639292123125 v} :=
  ⟨1, certify 48076088562799171875 20045526257650044375 1215868905 1095831639292123125 1 (by decide +kernel)⟩

private def data109_22 : Record := (48076088562799171875, 7388119714189213125, 3363352553, 1095831639292123125, 0)

private def data109_22_cert : {o : Record // Valid o} :=
  ⟨data109_22, finish data109_22 (join (d := 48076088562799171875) (by decide) data109_22_s0.property data109_22_s1.property) (by decide +kernel)⟩

private def data109_23_s0 : {v : ℕ // Piece 48076088562799171875 3568797556534113750 2147483648 36589566092924604375 v} :=
  ⟨1, certify 48076088562799171875 3568797556534113750 2147483648 36589566092924604375 1 (by decide +kernel)⟩

private def data109_23_s1 : {v : ℕ // Piece 48076088562799171875 36589566092924604375 1215868905 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 36589566092924604375 1215868905 9868706842348777500 1 (by decide +kernel)⟩

private def data109_23 : Record := (48076088562799171875, 3568797556534113750, 3363352553, 9868706842348777500, 0)

private def data109_23_cert : {o : Record // Valid o} :=
  ⟨data109_23, finish data109_23 (join (d := 48076088562799171875) (by decide) data109_23_s0.property data109_23_s1.property) (by decide +kernel)⟩

private def data109_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data109_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 1215868905 36981606586768593750 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 1215868905 36981606586768593750 0 (by decide +kernel)⟩

private def data109_24 : Record := (48076088562799171875, 22188963952061156250, 3363352553, 36981606586768593750, 1)

private def data109_24_cert : {o : Record // Valid o} :=
  ⟨data109_24, finish data109_24 (join (d := 48076088562799171875) (by decide) data109_24_s0.property data109_24_s1.property) (by decide +kernel)⟩


private def runs109 : List Record := [data109_0, data109_1, data109_2, data109_3, data109_4, data109_5, data109_6, data109_7, data109_8, data109_9, data109_10, data109_11, data109_12, data109_13, data109_14, data109_15, data109_16, data109_17, data109_18, data109_19, data109_20, data109_21, data109_22, data109_23, data109_24]

private lemma cert109 : ∀ o ∈ runs109, Valid o :=
  valid_cons (o := data109_0) data109_0_cert.property (
    valid_cons (o := data109_1) data109_1_cert.property (
    valid_cons (o := data109_2) data109_2_cert.property (
    valid_cons (o := data109_3) data109_3_cert.property (
    valid_cons (o := data109_4) data109_4_cert.property (
    valid_cons (o := data109_5) data109_5_cert.property (
    valid_cons (o := data109_6) data109_6_cert.property (
    valid_cons (o := data109_7) data109_7_cert.property (
    valid_cons (o := data109_8) data109_8_cert.property (
    valid_cons (o := data109_9) data109_9_cert.property (
    valid_cons (o := data109_10) data109_10_cert.property (
    valid_cons (o := data109_11) data109_11_cert.property (
    valid_cons (o := data109_12) data109_12_cert.property (
    valid_cons (o := data109_13) data109_13_cert.property (
    valid_cons (o := data109_14) data109_14_cert.property (
    valid_cons (o := data109_15) data109_15_cert.property (
    valid_cons (o := data109_16) data109_16_cert.property (
    valid_cons (o := data109_17) data109_17_cert.property (
    valid_cons (o := data109_18) data109_18_cert.property (
    valid_cons (o := data109_19) data109_19_cert.property (
    valid_cons (o := data109_20) data109_20_cert.property (
    valid_cons (o := data109_21) data109_21_cert.property (
    valid_cons (o := data109_22) data109_22_cert.property (
    valid_cons (o := data109_23) data109_23_cert.property (
    valid_cons (o := data109_24) data109_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row109 : Covered 109 26 225225 :=
  col26 109 (by decide) runs109 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert109 (by decide +kernel)

private def data110_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data110_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 1246486905 5443611245467332242 v} :=
  ⟨1, certify 48076088562799171875 9399789213654990406 1246486905 5443611245467332242 1 (by decide +kernel)⟩

private def data110_0 : Record := (48076088562799171875, 1, 3393970553, 5443611245467332242, 0)

private def data110_0_cert : {o : Record // Valid o} :=
  ⟨data110_0, finish data110_0 (join (d := 48076088562799171875) (by decide) data110_0_s0.property data110_0_s1.property) (by decide +kernel)⟩

private def data110_1_s0 : {v : ℕ // Piece 48076088562799171875 26465062591604186257 2147483648 26059296222985300342 v} :=
  ⟨1, certify 48076088562799171875 26465062591604186257 2147483648 26059296222985300342 1 (by decide +kernel)⟩

private def data110_1_s1 : {v : ℕ // Piece 48076088562799171875 26059296222985300342 1246486905 242684679431288819 v} :=
  ⟨0, certify 48076088562799171875 26059296222985300342 1246486905 242684679431288819 0 (by decide +kernel)⟩

private def data110_1 : Record := (48076088562799171875, 26465062591604186257, 3393970553, 242684679431288819, 1)

private def data110_1_cert : {o : Record // Valid o} :=
  ⟨data110_1, finish data110_1 (join (d := 48076088562799171875) (by decide) data110_1_s0.property data110_1_s1.property) (by decide +kernel)⟩

private def data110_2_s0 : {v : ℕ // Piece 48076088562799171875 34980411608123722374 2147483648 10118056101995543844 v} :=
  ⟨1, certify 48076088562799171875 34980411608123722374 2147483648 10118056101995543844 1 (by decide +kernel)⟩

private def data110_2_s1 : {v : ℕ // Piece 48076088562799171875 10118056101995543844 1246486905 24240880056888576258 v} :=
  ⟨0, certify 48076088562799171875 10118056101995543844 1246486905 24240880056888576258 0 (by decide +kernel)⟩

private def data110_2 : Record := (48076088562799171875, 34980411608123722374, 3393970553, 24240880056888576258, 1)

private def data110_2_cert : {o : Record // Valid o} :=
  ⟨data110_2, finish data110_2 (join (d := 48076088562799171875) (by decide) data110_2_s0.property data110_2_s1.property) (by decide +kernel)⟩

private def data110_3_s0 : {v : ℕ // Piece 48076088562799171875 14594199530381642543 2147483648 21370877174111536208 v} :=
  ⟨0, certify 48076088562799171875 14594199530381642543 2147483648 21370877174111536208 0 (by decide +kernel)⟩

private def data110_3_s1 : {v : ℕ // Piece 48076088562799171875 21370877174111536208 1246486905 40280890121731193281 v} :=
  ⟨0, certify 48076088562799171875 21370877174111536208 1246486905 40280890121731193281 0 (by decide +kernel)⟩

private def data110_3 : Record := (48076088562799171875, 14594199530381642543, 3393970553, 40280890121731193281, 0)

private def data110_3_cert : {o : Record // Valid o} :=
  ⟨data110_3, finish data110_3 (join (d := 48076088562799171875) (by decide) data110_3_s0.property data110_3_s1.property) (by decide +kernel)⟩

private def data110_4_s0 : {v : ℕ // Piece 48076088562799171875 37883165033981127896 2147483648 43452187163729293901 v} :=
  ⟨0, certify 48076088562799171875 37883165033981127896 2147483648 43452187163729293901 0 (by decide +kernel)⟩

private def data110_4_s1 : {v : ℕ // Piece 48076088562799171875 43452187163729293901 1246486905 23019654689599235332 v} :=
  ⟨1, certify 48076088562799171875 43452187163729293901 1246486905 23019654689599235332 1 (by decide +kernel)⟩

private def data110_4 : Record := (48076088562799171875, 37883165033981127896, 3393970553, 23019654689599235332, 1)

private def data110_4_cert : {o : Record // Valid o} :=
  ⟨data110_4, finish data110_4 (join (d := 48076088562799171875) (by decide) data110_4_s0.property data110_4_s1.property) (by decide +kernel)⟩

private def data110_5_s0 : {v : ℕ // Piece 48076088562799171875 38366198569801330347 2147483648 37559977221484791507 v} :=
  ⟨0, certify 48076088562799171875 38366198569801330347 2147483648 37559977221484791507 0 (by decide +kernel)⟩

private def data110_5_s1 : {v : ℕ // Piece 48076088562799171875 37559977221484791507 1246486905 34716099888605976099 v} :=
  ⟨0, certify 48076088562799171875 37559977221484791507 1246486905 34716099888605976099 0 (by decide +kernel)⟩

private def data110_5 : Record := (48076088562799171875, 38366198569801330347, 3393970553, 34716099888605976099, 0)

private def data110_5_cert : {o : Record // Valid o} :=
  ⟨data110_5, finish data110_5 (join (d := 48076088562799171875) (by decide) data110_5_s0.property data110_5_s1.property) (by decide +kernel)⟩

private def data110_6_s0 : {v : ℕ // Piece 48076088562799171875 34179219661092849004 2147483648 44604666842382468124 v} :=
  ⟨1, certify 48076088562799171875 34179219661092849004 2147483648 44604666842382468124 1 (by decide +kernel)⟩

private def data110_6_s1 : {v : ℕ // Piece 48076088562799171875 44604666842382468124 1246486905 6383447719253990093 v} :=
  ⟨0, certify 48076088562799171875 44604666842382468124 1246486905 6383447719253990093 0 (by decide +kernel)⟩

private def data110_6 : Record := (48076088562799171875, 34179219661092849004, 3393970553, 6383447719253990093, 1)

private def data110_6_cert : {o : Record // Valid o} :=
  ⟨data110_6, finish data110_6 (join (d := 48076088562799171875) (by decide) data110_6_s0.property data110_6_s1.property) (by decide +kernel)⟩

private def data110_7_s0 : {v : ℕ // Piece 48076088562799171875 40857032635768961203 2147483648 3643544166463218418 v} :=
  ⟨1, certify 48076088562799171875 40857032635768961203 2147483648 3643544166463218418 1 (by decide +kernel)⟩

private def data110_7_s1 : {v : ℕ // Piece 48076088562799171875 3643544166463218418 1246486905 9595335931269960251 v} :=
  ⟨1, certify 48076088562799171875 3643544166463218418 1246486905 9595335931269960251 1 (by decide +kernel)⟩

private def data110_7 : Record := (48076088562799171875, 40857032635768961203, 3393970553, 9595335931269960251, 0)

private def data110_7_cert : {o : Record // Valid o} :=
  ⟨data110_7, finish data110_7 (join (d := 48076088562799171875) (by decide) data110_7_s0.property data110_7_s1.property) (by decide +kernel)⟩

private def data110_8_s0 : {v : ℕ // Piece 48076088562799171875 30740697976959576531 2147483648 23856095615862902211 v} :=
  ⟨0, certify 48076088562799171875 30740697976959576531 2147483648 23856095615862902211 0 (by decide +kernel)⟩

private def data110_8_s1 : {v : ℕ // Piece 48076088562799171875 23856095615862902211 1246486905 32927923187305000002 v} :=
  ⟨1, certify 48076088562799171875 23856095615862902211 1246486905 32927923187305000002 1 (by decide +kernel)⟩

private def data110_8 : Record := (48076088562799171875, 30740697976959576531, 3393970553, 32927923187305000002, 1)

private def data110_8_cert : {o : Record // Valid o} :=
  ⟨data110_8, finish data110_8 (join (d := 48076088562799171875) (by decide) data110_8_s0.property data110_8_s1.property) (by decide +kernel)⟩

private def data110_9_s0 : {v : ℕ // Piece 48076088562799171875 10532872982787076667 2147483648 25090324018918925552 v} :=
  ⟨1, certify 48076088562799171875 10532872982787076667 2147483648 25090324018918925552 1 (by decide +kernel)⟩

private def data110_9_s1 : {v : ℕ // Piece 48076088562799171875 25090324018918925552 1246486905 16339631930023138039 v} :=
  ⟨0, certify 48076088562799171875 25090324018918925552 1246486905 16339631930023138039 0 (by decide +kernel)⟩

private def data110_9 : Record := (48076088562799171875, 10532872982787076667, 3393970553, 16339631930023138039, 1)

private def data110_9_cert : {o : Record // Valid o} :=
  ⟨data110_9, finish data110_9 (join (d := 48076088562799171875) (by decide) data110_9_s0.property data110_9_s1.property) (by decide +kernel)⟩

private def data110_10_s0 : {v : ℕ // Piece 48076088562799171875 29730760362673046369 2147483648 19963464930273948314 v} :=
  ⟨0, certify 48076088562799171875 29730760362673046369 2147483648 19963464930273948314 0 (by decide +kernel)⟩

private def data110_10_s1 : {v : ℕ // Piece 48076088562799171875 19963464930273948314 1246486905 44725278905423510548 v} :=
  ⟨0, certify 48076088562799171875 19963464930273948314 1246486905 44725278905423510548 0 (by decide +kernel)⟩

private def data110_10 : Record := (48076088562799171875, 29730760362673046369, 3393970553, 44725278905423510548, 0)

private def data110_10_cert : {o : Record // Valid o} :=
  ⟨data110_10, finish data110_10 (join (d := 48076088562799171875) (by decide) data110_10_s0.property data110_10_s1.property) (by decide +kernel)⟩

private def data110_11_s0 : {v : ℕ // Piece 48076088562799171875 1291077758781676383 2147483648 7904029752015873 v} :=
  ⟨1, certify 48076088562799171875 1291077758781676383 2147483648 7904029752015873 1 (by decide +kernel)⟩

private def data110_11_s1 : {v : ℕ // Piece 48076088562799171875 7904029752015873 1246486905 13150140193255043811 v} :=
  ⟨0, certify 48076088562799171875 7904029752015873 1246486905 13150140193255043811 0 (by decide +kernel)⟩

private def data110_11 : Record := (48076088562799171875, 1291077758781676383, 3393970553, 13150140193255043811, 1)

private def data110_11_cert : {o : Record // Valid o} :=
  ⟨data110_11, finish data110_11 (join (d := 48076088562799171875) (by decide) data110_11_s0.property data110_11_s1.property) (by decide +kernel)⟩

private def data110_12_s0 : {v : ℕ // Piece 48076088562799171875 21863586877639296646 2147483648 46459541662643587651 v} :=
  ⟨0, certify 48076088562799171875 21863586877639296646 2147483648 46459541662643587651 0 (by decide +kernel)⟩

private def data110_12_s1 : {v : ℕ // Piece 48076088562799171875 46459541662643587651 1246486905 35499083264493932207 v} :=
  ⟨1, certify 48076088562799171875 46459541662643587651 1246486905 35499083264493932207 1 (by decide +kernel)⟩

private def data110_12 : Record := (48076088562799171875, 21863586877639296646, 3393970553, 35499083264493932207, 1)

private def data110_12_cert : {o : Record // Valid o} :=
  ⟨data110_12, finish data110_12 (join (d := 48076088562799171875) (by decide) data110_12_s0.property data110_12_s1.property) (by decide +kernel)⟩

private def data110_13_s0 : {v : ℕ // Piece 48076088562799171875 234619501954102597 2147483648 36842649598949043757 v} :=
  ⟨0, certify 48076088562799171875 234619501954102597 2147483648 36842649598949043757 0 (by decide +kernel)⟩

private def data110_13_s1 : {v : ℕ // Piece 48076088562799171875 36842649598949043757 1246486905 8701238530436141849 v} :=
  ⟨1, certify 48076088562799171875 36842649598949043757 1246486905 8701238530436141849 1 (by decide +kernel)⟩

private def data110_13 : Record := (48076088562799171875, 234619501954102597, 3393970553, 8701238530436141849, 1)

private def data110_13_cert : {o : Record // Valid o} :=
  ⟨data110_13, finish data110_13 (join (d := 48076088562799171875) (by decide) data110_13_s0.property data110_13_s1.property) (by decide +kernel)⟩

private def data110_14_s0 : {v : ℕ // Piece 48076088562799171875 12648092604860353254 2147483648 40202307498105599874 v} :=
  ⟨0, certify 48076088562799171875 12648092604860353254 2147483648 40202307498105599874 0 (by decide +kernel)⟩

private def data110_14_s1 : {v : ℕ // Piece 48076088562799171875 40202307498105599874 1246486905 23056412546894987343 v} :=
  ⟨1, certify 48076088562799171875 40202307498105599874 1246486905 23056412546894987343 1 (by decide +kernel)⟩

private def data110_14 : Record := (48076088562799171875, 12648092604860353254, 3393970553, 23056412546894987343, 1)

private def data110_14_cert : {o : Record // Valid o} :=
  ⟨data110_14, finish data110_14 (join (d := 48076088562799171875) (by decide) data110_14_s0.property data110_14_s1.property) (by decide +kernel)⟩

private def data110_15_s0 : {v : ℕ // Piece 48076088562799171875 30742881049953289703 2147483648 5528987808572980043 v} :=
  ⟨0, certify 48076088562799171875 30742881049953289703 2147483648 5528987808572980043 0 (by decide +kernel)⟩

private def data110_15_s1 : {v : ℕ // Piece 48076088562799171875 5528987808572980043 1246486905 43991408576012441626 v} :=
  ⟨1, certify 48076088562799171875 5528987808572980043 1246486905 43991408576012441626 1 (by decide +kernel)⟩

private def data110_15 : Record := (48076088562799171875, 30742881049953289703, 3393970553, 43991408576012441626, 1)

private def data110_15_cert : {o : Record // Valid o} :=
  ⟨data110_15, finish data110_15 (join (d := 48076088562799171875) (by decide) data110_15_s0.property data110_15_s1.property) (by decide +kernel)⟩

private def data110_16_s0 : {v : ℕ // Piece 48076088562799171875 10292389692663389276 2147483648 42292462635201786056 v} :=
  ⟨1, certify 48076088562799171875 10292389692663389276 2147483648 42292462635201786056 1 (by decide +kernel)⟩

private def data110_16_s1 : {v : ℕ // Piece 48076088562799171875 42292462635201786056 1246486905 17436031408926586792 v} :=
  ⟨1, certify 48076088562799171875 42292462635201786056 1246486905 17436031408926586792 1 (by decide +kernel)⟩

private def data110_16 : Record := (48076088562799171875, 10292389692663389276, 3393970553, 17436031408926586792, 0)

private def data110_16_cert : {o : Record // Valid o} :=
  ⟨data110_16, finish data110_16 (join (d := 48076088562799171875) (by decide) data110_16_s0.property data110_16_s1.property) (by decide +kernel)⟩

private def data110_17_s0 : {v : ℕ // Piece 48076088562799171875 30070463206426769007 2147483648 47591874858086334342 v} :=
  ⟨0, certify 48076088562799171875 30070463206426769007 2147483648 47591874858086334342 0 (by decide +kernel)⟩

private def data110_17_s1 : {v : ℕ // Piece 48076088562799171875 47591874858086334342 1246486905 27721770070449783069 v} :=
  ⟨1, certify 48076088562799171875 47591874858086334342 1246486905 27721770070449783069 1 (by decide +kernel)⟩

private def data110_17 : Record := (48076088562799171875, 30070463206426769007, 3393970553, 27721770070449783069, 1)

private def data110_17_cert : {o : Record // Valid o} :=
  ⟨data110_17, finish data110_17 (join (d := 48076088562799171875) (by decide) data110_17_s0.property data110_17_s1.property) (by decide +kernel)⟩

private def data110_18_s0 : {v : ℕ // Piece 48076088562799171875 21332881329940447749 2147483648 43135398664250592969 v} :=
  ⟨0, certify 48076088562799171875 21332881329940447749 2147483648 43135398664250592969 0 (by decide +kernel)⟩

private def data110_18_s1 : {v : ℕ // Piece 48076088562799171875 43135398664250592969 1246486905 5805740033768945133 v} :=
  ⟨1, certify 48076088562799171875 43135398664250592969 1246486905 5805740033768945133 1 (by decide +kernel)⟩

private def data110_18 : Record := (48076088562799171875, 21332881329940447749, 3393970553, 5805740033768945133, 1)

private def data110_18_cert : {o : Record // Valid o} :=
  ⟨data110_18, finish data110_18 (join (d := 48076088562799171875) (by decide) data110_18_s0.property data110_18_s1.property) (by decide +kernel)⟩

private def data110_19_s0 : {v : ℕ // Piece 48076088562799171875 11361936007075895793 2147483648 28016707505824324458 v} :=
  ⟨0, certify 48076088562799171875 11361936007075895793 2147483648 28016707505824324458 0 (by decide +kernel)⟩

private def data110_19_s1 : {v : ℕ // Piece 48076088562799171875 28016707505824324458 1246486905 44641714933737761031 v} :=
  ⟨0, certify 48076088562799171875 28016707505824324458 1246486905 44641714933737761031 0 (by decide +kernel)⟩

private def data110_19 : Record := (48076088562799171875, 11361936007075895793, 3393970553, 44641714933737761031, 0)

private def data110_19_cert : {o : Record // Valid o} :=
  ⟨data110_19, finish data110_19 (join (d := 48076088562799171875) (by decide) data110_19_s0.property data110_19_s1.property) (by decide +kernel)⟩

private def data110_20_s0 : {v : ℕ // Piece 48076088562799171875 5914001652208915275 2147483648 43164604224829304775 v} :=
  ⟨1, certify 48076088562799171875 5914001652208915275 2147483648 43164604224829304775 1 (by decide +kernel)⟩

private def data110_20_s1 : {v : ℕ // Piece 48076088562799171875 43164604224829304775 1246486905 16146991250026890300 v} :=
  ⟨1, certify 48076088562799171875 43164604224829304775 1246486905 16146991250026890300 1 (by decide +kernel)⟩

private def data110_20 : Record := (48076088562799171875, 5914001652208915275, 3393970553, 16146991250026890300, 0)

private def data110_20_cert : {o : Record // Valid o} :=
  ⟨data110_20, finish data110_20 (join (d := 48076088562799171875) (by decide) data110_20_s0.property data110_20_s1.property) (by decide +kernel)⟩

private def data110_21_s0 : {v : ℕ // Piece 48076088562799171875 23062080806072205750 2147483648 20539743221588190750 v} :=
  ⟨1, certify 48076088562799171875 23062080806072205750 2147483648 20539743221588190750 1 (by decide +kernel)⟩

private def data110_21_s1 : {v : ℕ // Piece 48076088562799171875 20539743221588190750 1246486905 5699332802391072750 v} :=
  ⟨0, certify 48076088562799171875 20539743221588190750 1246486905 5699332802391072750 0 (by decide +kernel)⟩

private def data110_21 : Record := (48076088562799171875, 23062080806072205750, 3393970553, 5699332802391072750, 1)

private def data110_21_cert : {o : Record // Valid o} :=
  ⟨data110_21, finish data110_21 (join (d := 48076088562799171875) (by decide) data110_21_s0.property data110_21_s1.property) (by decide +kernel)⟩

private def data110_22_s0 : {v : ℕ // Piece 48076088562799171875 36900318804578853750 2147483648 25132324317806356875 v} :=
  ⟨1, certify 48076088562799171875 36900318804578853750 2147483648 25132324317806356875 1 (by decide +kernel)⟩

private def data110_22_s1 : {v : ℕ // Piece 48076088562799171875 25132324317806356875 1246486905 2221358796280732500 v} :=
  ⟨1, certify 48076088562799171875 25132324317806356875 1246486905 2221358796280732500 1 (by decide +kernel)⟩

private def data110_22 : Record := (48076088562799171875, 36900318804578853750, 3393970553, 2221358796280732500, 0)

private def data110_22_cert : {o : Record // Valid o} :=
  ⟨data110_22, finish data110_22 (join (d := 48076088562799171875) (by decide) data110_22_s0.property data110_22_s1.property) (by decide +kernel)⟩

private def data110_23_s0 : {v : ℕ // Piece 48076088562799171875 2604059993401020000 2147483648 21636133864361651250 v} :=
  ⟨1, certify 48076088562799171875 2604059993401020000 2147483648 21636133864361651250 1 (by decide +kernel)⟩

private def data110_23_s1 : {v : ℕ // Piece 48076088562799171875 21636133864361651250 1246486905 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 21636133864361651250 1246486905 9868706842348777500 1 (by decide +kernel)⟩

private def data110_23 : Record := (48076088562799171875, 2604059993401020000, 3393970553, 9868706842348777500, 0)

private def data110_23_cert : {o : Record // Valid o} :=
  ⟨data110_23, finish data110_23 (join (d := 48076088562799171875) (by decide) data110_23_s0.property data110_23_s1.property) (by decide +kernel)⟩

private def data110_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data110_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 1246486905 36981606586768593750 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 1246486905 36981606586768593750 0 (by decide +kernel)⟩

private def data110_24 : Record := (48076088562799171875, 22188963952061156250, 3393970553, 36981606586768593750, 1)

private def data110_24_cert : {o : Record // Valid o} :=
  ⟨data110_24, finish data110_24 (join (d := 48076088562799171875) (by decide) data110_24_s0.property data110_24_s1.property) (by decide +kernel)⟩


private def runs110 : List Record := [data110_0, data110_1, data110_2, data110_3, data110_4, data110_5, data110_6, data110_7, data110_8, data110_9, data110_10, data110_11, data110_12, data110_13, data110_14, data110_15, data110_16, data110_17, data110_18, data110_19, data110_20, data110_21, data110_22, data110_23, data110_24]

private lemma cert110 : ∀ o ∈ runs110, Valid o :=
  valid_cons (o := data110_0) data110_0_cert.property (
    valid_cons (o := data110_1) data110_1_cert.property (
    valid_cons (o := data110_2) data110_2_cert.property (
    valid_cons (o := data110_3) data110_3_cert.property (
    valid_cons (o := data110_4) data110_4_cert.property (
    valid_cons (o := data110_5) data110_5_cert.property (
    valid_cons (o := data110_6) data110_6_cert.property (
    valid_cons (o := data110_7) data110_7_cert.property (
    valid_cons (o := data110_8) data110_8_cert.property (
    valid_cons (o := data110_9) data110_9_cert.property (
    valid_cons (o := data110_10) data110_10_cert.property (
    valid_cons (o := data110_11) data110_11_cert.property (
    valid_cons (o := data110_12) data110_12_cert.property (
    valid_cons (o := data110_13) data110_13_cert.property (
    valid_cons (o := data110_14) data110_14_cert.property (
    valid_cons (o := data110_15) data110_15_cert.property (
    valid_cons (o := data110_16) data110_16_cert.property (
    valid_cons (o := data110_17) data110_17_cert.property (
    valid_cons (o := data110_18) data110_18_cert.property (
    valid_cons (o := data110_19) data110_19_cert.property (
    valid_cons (o := data110_20) data110_20_cert.property (
    valid_cons (o := data110_21) data110_21_cert.property (
    valid_cons (o := data110_22) data110_22_cert.property (
    valid_cons (o := data110_23) data110_23_cert.property (
    valid_cons (o := data110_24) data110_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row110 : Covered 110 26 225225 :=
  col26 110 (by decide) runs110 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert110 (by decide +kernel)

private def data118_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data118_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 1491430905 923804161207990367 v} :=
  ⟨1, certify 3698160658676859375 2003467896301271656 1491430905 923804161207990367 1 (by decide +kernel)⟩

private def data118_0 : Record := (3698160658676859375, 1, 3638914553, 923804161207990367, 0)

private def data118_0_cert : {o : Record // Valid o} :=
  ⟨data118_0, finish data118_0 (join (d := 3698160658676859375) (by decide) data118_0_s0.property data118_0_s1.property) (by decide +kernel)⟩

private def data118_1_s0 : {v : ℕ // Piece 3698160658676859375 118799003248850657 2147483648 3627501640027546742 v} :=
  ⟨0, certify 3698160658676859375 118799003248850657 2147483648 3627501640027546742 0 (by decide +kernel)⟩

private def data118_1_s1 : {v : ℕ // Piece 3698160658676859375 3627501640027546742 1491430905 622854849773433619 v} :=
  ⟨0, certify 3698160658676859375 3627501640027546742 1491430905 622854849773433619 0 (by decide +kernel)⟩

private def data118_1 : Record := (3698160658676859375, 118799003248850657, 3638914553, 622854849773433619, 0)

private def data118_1_cert : {o : Record // Valid o} :=
  ⟨data118_1, finish data118_1 (join (d := 3698160658676859375) (by decide) data118_1_s0.property data118_1_s1.property) (by decide +kernel)⟩

private def data118_2_s0 : {v : ℕ // Piece 3698160658676859375 1819753807615352549 2147483648 2220944885002582394 v} :=
  ⟨0, certify 3698160658676859375 1819753807615352549 2147483648 2220944885002582394 0 (by decide +kernel)⟩

private def data118_2_s1 : {v : ℕ // Piece 3698160658676859375 2220944885002582394 1491430905 3192094152972239233 v} :=
  ⟨0, certify 3698160658676859375 2220944885002582394 1491430905 3192094152972239233 0 (by decide +kernel)⟩

private def data118_2 : Record := (3698160658676859375, 1819753807615352549, 3638914553, 3192094152972239233, 0)

private def data118_2_cert : {o : Record // Valid o} :=
  ⟨data118_2, finish data118_2 (join (d := 3698160658676859375) (by decide) data118_2_s0.property data118_2_s1.property) (by decide +kernel)⟩

private def data118_3_s0 : {v : ℕ // Piece 3698160658676859375 381425342022244393 2147483648 2373937884980949808 v} :=
  ⟨0, certify 3698160658676859375 381425342022244393 2147483648 2373937884980949808 0 (by decide +kernel)⟩

private def data118_3_s1 : {v : ℕ // Piece 3698160658676859375 2373937884980949808 1491430905 2161093171650465356 v} :=
  ⟨0, certify 3698160658676859375 2373937884980949808 1491430905 2161093171650465356 0 (by decide +kernel)⟩

private def data118_3 : Record := (3698160658676859375, 381425342022244393, 3638914553, 2161093171650465356, 0)

private def data118_3_cert : {o : Record // Valid o} :=
  ⟨data118_3, finish data118_3 (join (d := 3698160658676859375) (by decide) data118_3_s0.property data118_3_s1.property) (by decide +kernel)⟩

private def data118_4_s0 : {v : ℕ // Piece 3698160658676859375 866763351872400846 2147483648 2228446355609111601 v} :=
  ⟨1, certify 3698160658676859375 866763351872400846 2147483648 2228446355609111601 1 (by decide +kernel)⟩

private def data118_4_s1 : {v : ℕ // Piece 3698160658676859375 2228446355609111601 1491430905 2758015266525494232 v} :=
  ⟨1, certify 3698160658676859375 2228446355609111601 1491430905 2758015266525494232 1 (by decide +kernel)⟩

private def data118_4 : Record := (3698160658676859375, 866763351872400846, 3638914553, 2758015266525494232, 0)

private def data118_4_cert : {o : Record // Valid o} :=
  ⟨data118_4, finish data118_4 (join (d := 3698160658676859375) (by decide) data118_4_s0.property data118_4_s1.property) (by decide +kernel)⟩

private def data118_5_s0 : {v : ℕ // Piece 3698160658676859375 3696279220873538997 2147483648 376514394096112782 v} :=
  ⟨1, certify 3698160658676859375 3696279220873538997 2147483648 376514394096112782 1 (by decide +kernel)⟩

private def data118_5_s1 : {v : ℕ // Piece 3698160658676859375 376514394096112782 1491430905 130707064530138774 v} :=
  ⟨1, certify 3698160658676859375 376514394096112782 1491430905 130707064530138774 1 (by decide +kernel)⟩

private def data118_5 : Record := (3698160658676859375, 3696279220873538997, 3638914553, 130707064530138774, 0)

private def data118_5_cert : {o : Record // Valid o} :=
  ⟨data118_5, finish data118_5 (join (d := 3698160658676859375) (by decide) data118_5_s0.property data118_5_s1.property) (by decide +kernel)⟩

private def data118_6_s0 : {v : ℕ // Piece 3698160658676859375 1352600866706549554 2147483648 1475023401749907049 v} :=
  ⟨1, certify 3698160658676859375 1352600866706549554 2147483648 1475023401749907049 1 (by decide +kernel)⟩

private def data118_6_s1 : {v : ℕ // Piece 3698160658676859375 1475023401749907049 1491430905 2649644716798130693 v} :=
  ⟨0, certify 3698160658676859375 1475023401749907049 1491430905 2649644716798130693 0 (by decide +kernel)⟩

private def data118_6 : Record := (3698160658676859375, 1352600866706549554, 3638914553, 2649644716798130693, 1)

private def data118_6_cert : {o : Record // Valid o} :=
  ⟨data118_6, finish data118_6 (join (d := 3698160658676859375) (by decide) data118_6_s0.property data118_6_s1.property) (by decide +kernel)⟩

private def data118_7_s0 : {v : ℕ // Piece 3698160658676859375 758716066540796303 2147483648 65757425227862768 v} :=
  ⟨0, certify 3698160658676859375 758716066540796303 2147483648 65757425227862768 0 (by decide +kernel)⟩

private def data118_7_s1 : {v : ℕ // Piece 3698160658676859375 65757425227862768 1491430905 3029505793396119451 v} :=
  ⟨0, certify 3698160658676859375 65757425227862768 1491430905 3029505793396119451 0 (by decide +kernel)⟩

private def data118_7 : Record := (3698160658676859375, 758716066540796303, 3638914553, 3029505793396119451, 0)

private def data118_7_cert : {o : Record // Valid o} :=
  ⟨data118_7, finish data118_7 (join (d := 3698160658676859375) (by decide) data118_7_s0.property data118_7_s1.property) (by decide +kernel)⟩

private def data118_8_s0 : {v : ℕ // Piece 3698160658676859375 832990042675119731 2147483648 1067780997263207036 v} :=
  ⟨1, certify 3698160658676859375 832990042675119731 2147483648 1067780997263207036 1 (by decide +kernel)⟩

private def data118_8_s1 : {v : ℕ // Piece 3698160658676859375 1067780997263207036 1491430905 659898510519287527 v} :=
  ⟨0, certify 3698160658676859375 1067780997263207036 1491430905 659898510519287527 0 (by decide +kernel)⟩

private def data118_8 : Record := (3698160658676859375, 832990042675119731, 3638914553, 659898510519287527, 1)

private def data118_8_cert : {o : Record // Valid o} :=
  ⟨data118_8, finish data118_8 (join (d := 3698160658676859375) (by decide) data118_8_s0.property data118_8_s1.property) (by decide +kernel)⟩

private def data118_9_s0 : {v : ℕ // Piece 3698160658676859375 3340392310353880567 2147483648 1387793923043715202 v} :=
  ⟨1, certify 3698160658676859375 3340392310353880567 2147483648 1387793923043715202 1 (by decide +kernel)⟩

private def data118_9_s1 : {v : ℕ // Piece 3698160658676859375 1387793923043715202 1491430905 2823501212540982464 v} :=
  ⟨0, certify 3698160658676859375 1387793923043715202 1491430905 2823501212540982464 0 (by decide +kernel)⟩

private def data118_9 : Record := (3698160658676859375, 3340392310353880567, 3638914553, 2823501212540982464, 1)

private def data118_9_cert : {o : Record // Valid o} :=
  ⟨data118_9, finish data118_9 (join (d := 3698160658676859375) (by decide) data118_9_s0.property data118_9_s1.property) (by decide +kernel)⟩

private def data118_10_s0 : {v : ℕ // Piece 3698160658676859375 2320574460121263669 2147483648 2647171757002656489 v} :=
  ⟨0, certify 3698160658676859375 2320574460121263669 2147483648 2647171757002656489 0 (by decide +kernel)⟩

private def data118_10_s1 : {v : ℕ // Piece 3698160658676859375 2647171757002656489 1491430905 771147125859842148 v} :=
  ⟨0, certify 3698160658676859375 2647171757002656489 1491430905 771147125859842148 0 (by decide +kernel)⟩

private def data118_10 : Record := (3698160658676859375, 2320574460121263669, 3638914553, 771147125859842148, 0)

private def data118_10_cert : {o : Record // Valid o} :=
  ⟨data118_10, finish data118_10 (join (d := 3698160658676859375) (by decide) data118_10_s0.property data118_10_s1.property) (by decide +kernel)⟩

private def data118_11_s0 : {v : ℕ // Piece 3698160658676859375 1905475377814281858 2147483648 3488694909144307473 v} :=
  ⟨1, certify 3698160658676859375 1905475377814281858 2147483648 3488694909144307473 1 (by decide +kernel)⟩

private def data118_11_s1 : {v : ℕ // Piece 3698160658676859375 3488694909144307473 1491430905 855477631434190011 v} :=
  ⟨1, certify 3698160658676859375 3488694909144307473 1491430905 855477631434190011 1 (by decide +kernel)⟩

private def data118_11 : Record := (3698160658676859375, 1905475377814281858, 3638914553, 855477631434190011, 0)

private def data118_11_cert : {o : Record // Valid o} :=
  ⟨data118_11, finish data118_11 (join (d := 3698160658676859375) (by decide) data118_11_s0.property data118_11_s1.property) (by decide +kernel)⟩

private def data118_12_s0 : {v : ℕ // Piece 3698160658676859375 153269847277301221 2147483648 1242558451567351351 v} :=
  ⟨1, certify 3698160658676859375 153269847277301221 2147483648 1242558451567351351 1 (by decide +kernel)⟩

private def data118_12_s1 : {v : ℕ // Piece 3698160658676859375 1242558451567351351 1491430905 1630264806788181857 v} :=
  ⟨0, certify 3698160658676859375 1242558451567351351 1491430905 1630264806788181857 0 (by decide +kernel)⟩

private def data118_12 : Record := (3698160658676859375, 153269847277301221, 3638914553, 1630264806788181857, 1)

private def data118_12_cert : {o : Record // Valid o} :=
  ⟨data118_12, finish data118_12 (join (d := 3698160658676859375) (by decide) data118_12_s0.property data118_12_s1.property) (by decide +kernel)⟩

private def data118_13_s0 : {v : ℕ // Piece 3698160658676859375 3104867114592244997 2147483648 882584703813873782 v} :=
  ⟨0, certify 3698160658676859375 3104867114592244997 2147483648 882584703813873782 0 (by decide +kernel)⟩

private def data118_13_s1 : {v : ℕ // Piece 3698160658676859375 882584703813873782 1491430905 2660235344381787649 v} :=
  ⟨0, certify 3698160658676859375 882584703813873782 1491430905 2660235344381787649 0 (by decide +kernel)⟩

private def data118_13 : Record := (3698160658676859375, 3104867114592244997, 3638914553, 2660235344381787649, 0)

private def data118_13_cert : {o : Record // Valid o} :=
  ⟨data118_13, finish data118_13 (join (d := 3698160658676859375) (by decide) data118_13_s0.property data118_13_s1.property) (by decide +kernel)⟩

private def data118_14_s0 : {v : ℕ // Piece 3698160658676859375 3441385138206205679 2147483648 814478754862262549 v} :=
  ⟨1, certify 3698160658676859375 3441385138206205679 2147483648 814478754862262549 1 (by decide +kernel)⟩

private def data118_14_s1 : {v : ℕ // Piece 3698160658676859375 814478754862262549 1491430905 2254938810590412943 v} :=
  ⟨1, certify 3698160658676859375 814478754862262549 1491430905 2254938810590412943 1 (by decide +kernel)⟩

private def data118_14 : Record := (3698160658676859375, 3441385138206205679, 3638914553, 2254938810590412943, 0)

private def data118_14_cert : {o : Record // Valid o} :=
  ⟨data118_14, finish data118_14 (join (d := 3698160658676859375) (by decide) data118_14_s0.property data118_14_s1.property) (by decide +kernel)⟩

private def data118_15_s0 : {v : ℕ // Piece 3698160658676859375 922690632002619178 2147483648 1544210299704325018 v} :=
  ⟨1, certify 3698160658676859375 922690632002619178 2147483648 1544210299704325018 1 (by decide +kernel)⟩

private def data118_15_s1 : {v : ℕ // Piece 3698160658676859375 1544210299704325018 1491430905 1357041405161911451 v} :=
  ⟨1, certify 3698160658676859375 1544210299704325018 1491430905 1357041405161911451 1 (by decide +kernel)⟩

private def data118_15 : Record := (3698160658676859375, 922690632002619178, 3638914553, 1357041405161911451, 0)

private def data118_15_cert : {o : Record // Valid o} :=
  ⟨data118_15, finish data118_15 (join (d := 3698160658676859375) (by decide) data118_15_s0.property data118_15_s1.property) (by decide +kernel)⟩

private def data118_16_s0 : {v : ℕ // Piece 3698160658676859375 2664007868424080601 2147483648 3259585380329729631 v} :=
  ⟨1, certify 3698160658676859375 2664007868424080601 2147483648 3259585380329729631 1 (by decide +kernel)⟩

private def data118_16_s1 : {v : ℕ // Piece 3698160658676859375 3259585380329729631 1491430905 529083775281617442 v} :=
  ⟨1, certify 3698160658676859375 3259585380329729631 1491430905 529083775281617442 1 (by decide +kernel)⟩

private def data118_16 : Record := (3698160658676859375, 2664007868424080601, 3638914553, 529083775281617442, 0)

private def data118_16_cert : {o : Record // Valid o} :=
  ⟨data118_16, finish data118_16 (join (d := 3698160658676859375) (by decide) data118_16_s0.property data118_16_s1.property) (by decide +kernel)⟩

private def data118_17_s0 : {v : ℕ // Piece 3698160658676859375 2623281220295447157 2147483648 1919409406225616367 v} :=
  ⟨1, certify 3698160658676859375 2623281220295447157 2147483648 1919409406225616367 1 (by decide +kernel)⟩

private def data118_17_s1 : {v : ℕ // Piece 3698160658676859375 1919409406225616367 1491430905 951680355609583494 v} :=
  ⟨0, certify 3698160658676859375 1919409406225616367 1491430905 951680355609583494 0 (by decide +kernel)⟩

private def data118_17 : Record := (3698160658676859375, 2623281220295447157, 3638914553, 951680355609583494, 1)

private def data118_17_cert : {o : Record // Valid o} :=
  ⟨data118_17, finish data118_17 (join (d := 3698160658676859375) (by decide) data118_17_s0.property data118_17_s1.property) (by decide +kernel)⟩

private def data118_18_s0 : {v : ℕ // Piece 3698160658676859375 782808092557044174 2147483648 3231120696046069644 v} :=
  ⟨1, certify 3698160658676859375 782808092557044174 2147483648 3231120696046069644 1 (by decide +kernel)⟩

private def data118_18_s1 : {v : ℕ // Piece 3698160658676859375 3231120696046069644 1491430905 3393388532770128108 v} :=
  ⟨1, certify 3698160658676859375 3231120696046069644 1491430905 3393388532770128108 1 (by decide +kernel)⟩

private def data118_18 : Record := (3698160658676859375, 782808092557044174, 3638914553, 3393388532770128108, 0)

private def data118_18_cert : {o : Record // Valid o} :=
  ⟨data118_18, finish data118_18 (join (d := 3698160658676859375) (by decide) data118_18_s0.property data118_18_s1.property) (by decide +kernel)⟩

private def data118_19_s0 : {v : ℕ // Piece 3698160658676859375 485856099138992643 2147483648 2057747936103692433 v} :=
  ⟨0, certify 3698160658676859375 485856099138992643 2147483648 2057747936103692433 0 (by decide +kernel)⟩

private def data118_19_s1 : {v : ℕ // Piece 3698160658676859375 2057747936103692433 1491430905 374913446273385606 v} :=
  ⟨1, certify 3698160658676859375 2057747936103692433 1491430905 374913446273385606 1 (by decide +kernel)⟩

private def data118_19 : Record := (3698160658676859375, 485856099138992643, 3638914553, 374913446273385606, 1)

private def data118_19_cert : {o : Record // Valid o} :=
  ⟨data118_19, finish data118_19 (join (d := 3698160658676859375) (by decide) data118_19_s0.property data118_19_s1.property) (by decide +kernel)⟩

private def data118_20_s0 : {v : ℕ // Piece 3698160658676859375 79115913932496975 2147483648 2511364349451990600 v} :=
  ⟨0, certify 3698160658676859375 79115913932496975 2147483648 2511364349451990600 0 (by decide +kernel)⟩

private def data118_20_s1 : {v : ℕ // Piece 3698160658676859375 2511364349451990600 1491430905 2865200085582452325 v} :=
  ⟨0, certify 3698160658676859375 2511364349451990600 1491430905 2865200085582452325 0 (by decide +kernel)⟩

private def data118_20 : Record := (3698160658676859375, 79115913932496975, 3638914553, 2865200085582452325, 0)

private def data118_20_cert : {o : Record // Valid o} :=
  ⟨data118_20, finish data118_20 (join (d := 3698160658676859375) (by decide) data118_20_s0.property data118_20_s1.property) (by decide +kernel)⟩

private def data118_21_s0 : {v : ℕ // Piece 3698160658676859375 1493699948997692625 2147483648 2922790500499408875 v} :=
  ⟨0, certify 3698160658676859375 1493699948997692625 2147483648 2922790500499408875 0 (by decide +kernel)⟩

private def data118_21_s1 : {v : ℕ // Piece 3698160658676859375 2922790500499408875 1491430905 2255211847231630875 v} :=
  ⟨1, certify 3698160658676859375 2922790500499408875 1491430905 2255211847231630875 1 (by decide +kernel)⟩

private def data118_21 : Record := (3698160658676859375, 1493699948997692625, 3638914553, 2255211847231630875, 1)

private def data118_21_cert : {o : Record // Valid o} :=
  ⟨data118_21, finish data118_21 (join (d := 3698160658676859375) (by decide) data118_21_s0.property data118_21_s1.property) (by decide +kernel)⟩

private def data118_22_s0 : {v : ℕ // Piece 3698160658676859375 3393075582458966250 2147483648 2064526940498281875 v} :=
  ⟨0, certify 3698160658676859375 3393075582458966250 2147483648 2064526940498281875 0 (by decide +kernel)⟩

private def data118_22_s1 : {v : ℕ // Piece 3698160658676859375 2064526940498281875 1491430905 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 2064526940498281875 1491430905 1682138752218973125 0 (by decide +kernel)⟩

private def data118_22 : Record := (3698160658676859375, 3393075582458966250, 3638914553, 1682138752218973125, 0)

private def data118_22_cert : {o : Record // Valid o} :=
  ⟨data118_22, finish data118_22 (join (d := 3698160658676859375) (by decide) data118_22_s0.property data118_22_s1.property) (by decide +kernel)⟩

private def data118_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data118_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 1491430905 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 1491430905 147926426347074375 0 (by decide +kernel)⟩

private def data118_23 : Record := (3698160658676859375, 443779279041223125, 3638914553, 147926426347074375, 0)

private def data118_23_cert : {o : Record // Valid o} :=
  ⟨data118_23, finish data118_23 (join (d := 3698160658676859375) (by decide) data118_23_s0.property data118_23_s1.property) (by decide +kernel)⟩


private def runs118 : List Record := [data118_0, data118_1, data118_2, data118_3, data118_4, data118_5, data118_6, data118_7, data118_8, data118_9, data118_10, data118_11, data118_12, data118_13, data118_14, data118_15, data118_16, data118_17, data118_18, data118_19, data118_20, data118_21, data118_22, data118_23]

private lemma cert118 : ∀ o ∈ runs118, Valid o :=
  valid_cons (o := data118_0) data118_0_cert.property (
    valid_cons (o := data118_1) data118_1_cert.property (
    valid_cons (o := data118_2) data118_2_cert.property (
    valid_cons (o := data118_3) data118_3_cert.property (
    valid_cons (o := data118_4) data118_4_cert.property (
    valid_cons (o := data118_5) data118_5_cert.property (
    valid_cons (o := data118_6) data118_6_cert.property (
    valid_cons (o := data118_7) data118_7_cert.property (
    valid_cons (o := data118_8) data118_8_cert.property (
    valid_cons (o := data118_9) data118_9_cert.property (
    valid_cons (o := data118_10) data118_10_cert.property (
    valid_cons (o := data118_11) data118_11_cert.property (
    valid_cons (o := data118_12) data118_12_cert.property (
    valid_cons (o := data118_13) data118_13_cert.property (
    valid_cons (o := data118_14) data118_14_cert.property (
    valid_cons (o := data118_15) data118_15_cert.property (
    valid_cons (o := data118_16) data118_16_cert.property (
    valid_cons (o := data118_17) data118_17_cert.property (
    valid_cons (o := data118_18) data118_18_cert.property (
    valid_cons (o := data118_19) data118_19_cert.property (
    valid_cons (o := data118_20) data118_20_cert.property (
    valid_cons (o := data118_21) data118_21_cert.property (
    valid_cons (o := data118_22) data118_22_cert.property (
    valid_cons (o := data118_23) data118_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row118 : Covered 118 25 17325 :=
  col25 118 (by decide) runs118 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert118 (by decide +kernel)

private def data121_0_s0 : {v : ℕ // Piece 9086380738369043484375 1 2147483648 7076584807945133256031 v} :=
  ⟨0, certify 9086380738369043484375 1 2147483648 7076584807945133256031 0 (by decide +kernel)⟩

private def data121_0_s1 : {v : ℕ // Piece 9086380738369043484375 7076584807945133256031 1583284905 7748985819851984770367 v} :=
  ⟨0, certify 9086380738369043484375 7076584807945133256031 1583284905 7748985819851984770367 0 (by decide +kernel)⟩

private def data121_0 : Record := (9086380738369043484375, 1, 3730768553, 7748985819851984770367, 0)

private def data121_0_cert : {o : Record // Valid o} :=
  ⟨data121_0, finish data121_0 (join (d := 9086380738369043484375) (by decide) data121_0_s0.property data121_0_s1.property) (by decide +kernel)⟩

private def data121_1_s0 : {v : ℕ // Piece 9086380738369043484375 3414313647408516652454 2147483648 2457111910462551028199 v} :=
  ⟨0, certify 9086380738369043484375 3414313647408516652454 2147483648 2457111910462551028199 0 (by decide +kernel)⟩

private def data121_1_s1 : {v : ℕ // Piece 9086380738369043484375 2457111910462551028199 1583284905 8149048436843958936868 v} :=
  ⟨0, certify 9086380738369043484375 2457111910462551028199 1583284905 8149048436843958936868 0 (by decide +kernel)⟩

private def data121_1 : Record := (9086380738369043484375, 3414313647408516652454, 3730768553, 8149048436843958936868, 0)

private def data121_1_cert : {o : Record // Valid o} :=
  ⟨data121_1, finish data121_1 (join (d := 9086380738369043484375) (by decide) data121_1_s0.property data121_1_s1.property) (by decide +kernel)⟩

private def data121_2_s0 : {v : ℕ // Piece 9086380738369043484375 7954249271982902870830 2147483648 5045236448622148631980 v} :=
  ⟨0, certify 9086380738369043484375 7954249271982902870830 2147483648 5045236448622148631980 0 (by decide +kernel)⟩

private def data121_2_s1 : {v : ℕ // Piece 9086380738369043484375 5045236448622148631980 1583284905 490276333088766272735 v} :=
  ⟨0, certify 9086380738369043484375 5045236448622148631980 1583284905 490276333088766272735 0 (by decide +kernel)⟩

private def data121_2 : Record := (9086380738369043484375, 7954249271982902870830, 3730768553, 490276333088766272735, 0)

private def data121_2_cert : {o : Record // Valid o} :=
  ⟨data121_2, finish data121_2 (join (d := 9086380738369043484375) (by decide) data121_2_s0.property data121_2_s1.property) (by decide +kernel)⟩

private def data121_3_s0 : {v : ℕ // Piece 9086380738369043484375 6415940911011192122885 2147483648 3752764664775775853810 v} :=
  ⟨1, certify 9086380738369043484375 6415940911011192122885 2147483648 3752764664775775853810 1 (by decide +kernel)⟩

private def data121_3_s1 : {v : ℕ // Piece 9086380738369043484375 3752764664775775853810 1583284905 6143967649981003095670 v} :=
  ⟨0, certify 9086380738369043484375 3752764664775775853810 1583284905 6143967649981003095670 0 (by decide +kernel)⟩

private def data121_3 : Record := (9086380738369043484375, 6415940911011192122885, 3730768553, 6143967649981003095670, 1)

private def data121_3_cert : {o : Record // Valid o} :=
  ⟨data121_3, finish data121_3 (join (d := 9086380738369043484375) (by decide) data121_3_s0.property data121_3_s1.property) (by decide +kernel)⟩

private def data121_4_s0 : {v : ℕ // Piece 9086380738369043484375 6452616605724712375915 2147483648 4722644368611854768365 v} :=
  ⟨1, certify 9086380738369043484375 6452616605724712375915 2147483648 4722644368611854768365 1 (by decide +kernel)⟩

private def data121_4_s1 : {v : ℕ // Piece 9086380738369043484375 4722644368611854768365 1583284905 7812465727876671620180 v} :=
  ⟨0, certify 9086380738369043484375 4722644368611854768365 1583284905 7812465727876671620180 0 (by decide +kernel)⟩

private def data121_4 : Record := (9086380738369043484375, 6452616605724712375915, 3730768553, 7812465727876671620180, 1)

private def data121_4_cert : {o : Record // Valid o} :=
  ⟨data121_4, finish data121_4 (join (d := 9086380738369043484375) (by decide) data121_4_s0.property data121_4_s1.property) (by decide +kernel)⟩

private def data121_5_s0 : {v : ℕ // Piece 9086380738369043484375 1048308923823922031420 2147483648 5765520173655478400270 v} :=
  ⟨1, certify 9086380738369043484375 1048308923823922031420 2147483648 5765520173655478400270 1 (by decide +kernel)⟩

private def data121_5_s1 : {v : ℕ // Piece 9086380738369043484375 5765520173655478400270 1583284905 340555517453060399890 v} :=
  ⟨0, certify 9086380738369043484375 5765520173655478400270 1583284905 340555517453060399890 0 (by decide +kernel)⟩

private def data121_5 : Record := (9086380738369043484375, 1048308923823922031420, 3730768553, 340555517453060399890, 1)

private def data121_5_cert : {o : Record // Valid o} :=
  ⟨data121_5, finish data121_5 (join (d := 9086380738369043484375) (by decide) data121_5_s0.property data121_5_s1.property) (by decide +kernel)⟩

private def data121_6_s0 : {v : ℕ // Piece 9086380738369043484375 8968255693406018708605 2147483648 7095483872938528487380 v} :=
  ⟨1, certify 9086380738369043484375 8968255693406018708605 2147483648 7095483872938528487380 1 (by decide +kernel)⟩

private def data121_6_s1 : {v : ℕ // Piece 9086380738369043484375 7095483872938528487380 1583284905 2186478856814687236160 v} :=
  ⟨1, certify 9086380738369043484375 7095483872938528487380 1583284905 2186478856814687236160 1 (by decide +kernel)⟩

private def data121_6 : Record := (9086380738369043484375, 8968255693406018708605, 3730768553, 2186478856814687236160, 0)

private def data121_6_cert : {o : Record // Valid o} :=
  ⟨data121_6, finish data121_6 (join (d := 9086380738369043484375) (by decide) data121_6_s0.property data121_6_s1.property) (by decide +kernel)⟩

private def data121_7_s0 : {v : ℕ // Piece 9086380738369043484375 6955478521066013153210 2147483648 3667776936031788743885 v} :=
  ⟨1, certify 9086380738369043484375 6955478521066013153210 2147483648 3667776936031788743885 1 (by decide +kernel)⟩

private def data121_7_s1 : {v : ℕ // Piece 9086380738369043484375 3667776936031788743885 1583284905 6087717019858339709320 v} :=
  ⟨1, certify 9086380738369043484375 3667776936031788743885 1583284905 6087717019858339709320 1 (by decide +kernel)⟩

private def data121_7 : Record := (9086380738369043484375, 6955478521066013153210, 3730768553, 6087717019858339709320, 0)

private def data121_7_cert : {o : Record // Valid o} :=
  ⟨data121_7, finish data121_7 (join (d := 9086380738369043484375) (by decide) data121_7_s0.property data121_7_s1.property) (by decide +kernel)⟩

private def data121_8_s0 : {v : ℕ // Piece 9086380738369043484375 6625979074268953764205 2147483648 1437444816336440810980 v} :=
  ⟨0, certify 9086380738369043484375 6625979074268953764205 2147483648 1437444816336440810980 0 (by decide +kernel)⟩

private def data121_8_s1 : {v : ℕ // Piece 9086380738369043484375 1437444816336440810980 1583284905 5904803937963007063235 v} :=
  ⟨1, certify 9086380738369043484375 1437444816336440810980 1583284905 5904803937963007063235 1 (by decide +kernel)⟩

private def data121_8 : Record := (9086380738369043484375, 6625979074268953764205, 3730768553, 5904803937963007063235, 1)

private def data121_8_cert : {o : Record // Valid o} :=
  ⟨data121_8, finish data121_8 (join (d := 9086380738369043484375) (by decide) data121_8_s0.property data121_8_s1.property) (by decide +kernel)⟩

private def data121_9_s0 : {v : ℕ // Piece 9086380738369043484375 8443286712127762640030 2147483648 8409423037568858645930 v} :=
  ⟨0, certify 9086380738369043484375 8443286712127762640030 2147483648 8409423037568858645930 0 (by decide +kernel)⟩

private def data121_9_s1 : {v : ℕ // Piece 9086380738369043484375 8409423037568858645930 1583284905 6674714135850748912885 v} :=
  ⟨0, certify 9086380738369043484375 8409423037568858645930 1583284905 6674714135850748912885 0 (by decide +kernel)⟩

private def data121_9 : Record := (9086380738369043484375, 8443286712127762640030, 3730768553, 6674714135850748912885, 0)

private def data121_9_cert : {o : Record // Valid o} :=
  ⟨data121_9, finish data121_9 (join (d := 9086380738369043484375) (by decide) data121_9_s0.property data121_9_s1.property) (by decide +kernel)⟩

private def data121_10_s0 : {v : ℕ // Piece 9086380738369043484375 5815534342516770555280 2147483648 2280795074497770331180 v} :=
  ⟨1, certify 9086380738369043484375 5815534342516770555280 2147483648 2280795074497770331180 1 (by decide +kernel)⟩

private def data121_10_s1 : {v : ℕ // Piece 9086380738369043484375 2280795074497770331180 1583284905 4083360035985589340885 v} :=
  ⟨1, certify 9086380738369043484375 2280795074497770331180 1583284905 4083360035985589340885 1 (by decide +kernel)⟩

private def data121_10 : Record := (9086380738369043484375, 5815534342516770555280, 3730768553, 4083360035985589340885, 0)

private def data121_10_cert : {o : Record // Valid o} :=
  ⟨data121_10, finish data121_10 (join (d := 9086380738369043484375) (by decide) data121_10_s0.property data121_10_s1.property) (by decide +kernel)⟩

private def data121_11_s0 : {v : ℕ // Piece 9086380738369043484375 1156712541333726818435 2147483648 3258735999717113059610 v} :=
  ⟨1, certify 9086380738369043484375 1156712541333726818435 2147483648 3258735999717113059610 1 (by decide +kernel)⟩

private def data121_11_s1 : {v : ℕ // Piece 9086380738369043484375 3258735999717113059610 1583284905 6980216052161288159395 v} :=
  ⟨0, certify 9086380738369043484375 3258735999717113059610 1583284905 6980216052161288159395 0 (by decide +kernel)⟩

private def data121_11 : Record := (9086380738369043484375, 1156712541333726818435, 3730768553, 6980216052161288159395, 1)

private def data121_11_cert : {o : Record // Valid o} :=
  ⟨data121_11, finish data121_11 (join (d := 9086380738369043484375) (by decide) data121_11_s0.property data121_11_s1.property) (by decide +kernel)⟩

private def data121_12_s0 : {v : ℕ // Piece 9086380738369043484375 3432163809505468117510 2147483648 1515041599379874530935 v} :=
  ⟨0, certify 9086380738369043484375 3432163809505468117510 2147483648 1515041599379874530935 0 (by decide +kernel)⟩

private def data121_12_s1 : {v : ℕ // Piece 9086380738369043484375 1515041599379874530935 1583284905 1682517011169966998045 v} :=
  ⟨1, certify 9086380738369043484375 1515041599379874530935 1583284905 1682517011169966998045 1 (by decide +kernel)⟩

private def data121_12 : Record := (9086380738369043484375, 3432163809505468117510, 3730768553, 1682517011169966998045, 1)

private def data121_12_cert : {o : Record // Valid o} :=
  ⟨data121_12, finish data121_12 (join (d := 9086380738369043484375) (by decide) data121_12_s0.property data121_12_s1.property) (by decide +kernel)⟩

private def data121_13_s0 : {v : ℕ // Piece 9086380738369043484375 5126725296869261081225 2147483648 5618007720326272180475 v} :=
  ⟨1, certify 9086380738369043484375 5126725296869261081225 2147483648 5618007720326272180475 1 (by decide +kernel)⟩

private def data121_13_s1 : {v : ℕ // Piece 9086380738369043484375 5618007720326272180475 1583284905 3098418819228852293950 v} :=
  ⟨1, certify 9086380738369043484375 5618007720326272180475 1583284905 3098418819228852293950 1 (by decide +kernel)⟩

private def data121_13 : Record := (9086380738369043484375, 5126725296869261081225, 3730768553, 3098418819228852293950, 0)

private def data121_13_cert : {o : Record // Valid o} :=
  ⟨data121_13, finish data121_13 (join (d := 9086380738369043484375) (by decide) data121_13_s0.property data121_13_s1.property) (by decide +kernel)⟩

private def data121_14_s0 : {v : ℕ // Piece 9086380738369043484375 49951891136943102355 2147483648 7680261168070908896755 v} :=
  ⟨0, certify 9086380738369043484375 49951891136943102355 2147483648 7680261168070908896755 0 (by decide +kernel)⟩

private def data121_14_s1 : {v : ℕ // Piece 9086380738369043484375 7680261168070908896755 1583284905 8487970049721635883035 v} :=
  ⟨0, certify 9086380738369043484375 7680261168070908896755 1583284905 8487970049721635883035 0 (by decide +kernel)⟩

private def data121_14 : Record := (9086380738369043484375, 49951891136943102355, 3730768553, 8487970049721635883035, 0)

private def data121_14_cert : {o : Record // Valid o} :=
  ⟨data121_14, finish data121_14 (join (d := 9086380738369043484375) (by decide) data121_14_s0.property data121_14_s1.property) (by decide +kernel)⟩

private def data121_15_s0 : {v : ℕ // Piece 9086380738369043484375 6597726983408293260335 2147483648 7199911610993297314760 v} :=
  ⟨1, certify 9086380738369043484375 6597726983408293260335 2147483648 7199911610993297314760 1 (by decide +kernel)⟩

private def data121_15_s1 : {v : ℕ // Piece 9086380738369043484375 7199911610993297314760 1583284905 8444739901649730930445 v} :=
  ⟨1, certify 9086380738369043484375 7199911610993297314760 1583284905 8444739901649730930445 1 (by decide +kernel)⟩

private def data121_15 : Record := (9086380738369043484375, 6597726983408293260335, 3730768553, 8444739901649730930445, 0)

private def data121_15_cert : {o : Record // Valid o} :=
  ⟨data121_15, finish data121_15 (join (d := 9086380738369043484375) (by decide) data121_15_s0.property data121_15_s1.property) (by decide +kernel)⟩

private def data121_16_s0 : {v : ℕ // Piece 9086380738369043484375 4745608106575072106200 2147483648 7864360034955286414075 v} :=
  ⟨0, certify 9086380738369043484375 4745608106575072106200 2147483648 7864360034955286414075 0 (by decide +kernel)⟩

private def data121_16_s1 : {v : ℕ // Piece 9086380738369043484375 7864360034955286414075 1583284905 139226890803668491025 v} :=
  ⟨0, certify 9086380738369043484375 7864360034955286414075 1583284905 139226890803668491025 0 (by decide +kernel)⟩

private def data121_16 : Record := (9086380738369043484375, 4745608106575072106200, 3730768553, 139226890803668491025, 0)

private def data121_16_cert : {o : Record // Valid o} :=
  ⟨data121_16, finish data121_16 (join (d := 9086380738369043484375) (by decide) data121_16_s0.property data121_16_s1.property) (by decide +kernel)⟩

private def data121_17_s0 : {v : ℕ // Piece 9086380738369043484375 757001297174669992010 2147483648 791314246192614327935 v} :=
  ⟨0, certify 9086380738369043484375 757001297174669992010 2147483648 791314246192614327935 0 (by decide +kernel)⟩

private def data121_17_s1 : {v : ℕ // Piece 9086380738369043484375 791314246192614327935 1583284905 5505933997019229736420 v} :=
  ⟨1, certify 9086380738369043484375 791314246192614327935 1583284905 5505933997019229736420 1 (by decide +kernel)⟩

private def data121_17 : Record := (9086380738369043484375, 757001297174669992010, 3730768553, 5505933997019229736420, 1)

private def data121_17_cert : {o : Record // Valid o} :=
  ⟨data121_17, finish data121_17 (join (d := 9086380738369043484375) (by decide) data121_17_s0.property data121_17_s1.property) (by decide +kernel)⟩

private def data121_18_s0 : {v : ℕ // Piece 9086380738369043484375 519027004570562756505 2147483648 5715900141241759762905 v} :=
  ⟨1, certify 9086380738369043484375 519027004570562756505 2147483648 5715900141241759762905 1 (by decide +kernel)⟩

private def data121_18_s1 : {v : ℕ // Piece 9086380738369043484375 5715900141241759762905 1583284905 2253674730260115159210 v} :=
  ⟨0, certify 9086380738369043484375 5715900141241759762905 1583284905 2253674730260115159210 0 (by decide +kernel)⟩

private def data121_18 : Record := (9086380738369043484375, 519027004570562756505, 3730768553, 2253674730260115159210, 1)

private def data121_18_cert : {o : Record // Valid o} :=
  ⟨data121_18, finish data121_18 (join (d := 9086380738369043484375) (by decide) data121_18_s0.property data121_18_s1.property) (by decide +kernel)⟩

private def data121_19_s0 : {v : ℕ // Piece 9086380738369043484375 6265380368830674399885 2147483648 714122037582852268935 v} :=
  ⟨1, certify 9086380738369043484375 6265380368830674399885 2147483648 714122037582852268935 1 (by decide +kernel)⟩

private def data121_19_s1 : {v : ℕ // Piece 9086380738369043484375 714122037582852268935 1583284905 6167563082510927082795 v} :=
  ⟨0, certify 9086380738369043484375 714122037582852268935 1583284905 6167563082510927082795 0 (by decide +kernel)⟩

private def data121_19 : Record := (9086380738369043484375, 6265380368830674399885, 3730768553, 6167563082510927082795, 1)

private def data121_19_cert : {o : Record // Valid o} :=
  ⟨data121_19, finish data121_19 (join (d := 9086380738369043484375) (by decide) data121_19_s0.property data121_19_s1.property) (by decide +kernel)⟩

private def data121_20_s0 : {v : ℕ // Piece 9086380738369043484375 512833145813870866794 2147483648 1721921402400044181489 v} :=
  ⟨1, certify 9086380738369043484375 512833145813870866794 2147483648 1721921402400044181489 1 (by decide +kernel)⟩

private def data121_20_s1 : {v : ℕ // Piece 9086380738369043484375 1721921402400044181489 1583284905 205948366831261899648 v} :=
  ⟨0, certify 9086380738369043484375 1721921402400044181489 1583284905 205948366831261899648 0 (by decide +kernel)⟩

private def data121_20 : Record := (9086380738369043484375, 512833145813870866794, 3730768553, 205948366831261899648, 1)

private def data121_20_cert : {o : Record // Valid o} :=
  ⟨data121_20, finish data121_20 (join (d := 9086380738369043484375) (by decide) data121_20_s0.property data121_20_s1.property) (by decide +kernel)⟩

private def data121_21_s0 : {v : ℕ // Piece 9086380738369043484375 8944679752499607537861 2147483648 2109305167510748620941 v} :=
  ⟨1, certify 9086380738369043484375 8944679752499607537861 2147483648 2109305167510748620941 1 (by decide +kernel)⟩

private def data121_21_s1 : {v : ℕ // Piece 9086380738369043484375 2109305167510748620941 1583284905 7236471692936883443112 v} :=
  ⟨0, certify 9086380738369043484375 2109305167510748620941 1583284905 7236471692936883443112 0 (by decide +kernel)⟩

private def data121_21 : Record := (9086380738369043484375, 8944679752499607537861, 3730768553, 7236471692936883443112, 1)

private def data121_21_cert : {o : Record // Valid o} :=
  ⟨data121_21, finish data121_21 (join (d := 9086380738369043484375) (by decide) data121_21_s0.property data121_21_s1.property) (by decide +kernel)⟩

private def data121_22_s0 : {v : ℕ // Piece 9086380738369043484375 1156253707843850440800 2147483648 8614492723294009996050 v} :=
  ⟨1, certify 9086380738369043484375 1156253707843850440800 2147483648 8614492723294009996050 1 (by decide +kernel)⟩

private def data121_22_s1 : {v : ℕ // Piece 9086380738369043484375 8614492723294009996050 1583284905 6194980584245947211100 v} :=
  ⟨0, certify 9086380738369043484375 8614492723294009996050 1583284905 6194980584245947211100 0 (by decide +kernel)⟩

private def data121_22 : Record := (9086380738369043484375, 1156253707843850440800, 3730768553, 6194980584245947211100, 1)

private def data121_22_cert : {o : Record // Valid o} :=
  ⟨data121_22, finish data121_22 (join (d := 9086380738369043484375) (by decide) data121_22_s0.property data121_22_s1.property) (by decide +kernel)⟩

private def data121_23_s0 : {v : ℕ // Piece 9086380738369043484375 7809592973098553879625 2147483648 4867435813046916159000 v} :=
  ⟨0, certify 9086380738369043484375 7809592973098553879625 2147483648 4867435813046916159000 0 (by decide +kernel)⟩

private def data121_23_s1 : {v : ℕ // Piece 9086380738369043484375 4867435813046916159000 1583284905 7128958894260254978625 v} :=
  ⟨0, certify 9086380738369043484375 4867435813046916159000 1583284905 7128958894260254978625 0 (by decide +kernel)⟩

private def data121_23 : Record := (9086380738369043484375, 7809592973098553879625, 3730768553, 7128958894260254978625, 0)

private def data121_23_cert : {o : Record // Valid o} :=
  ⟨data121_23, finish data121_23 (join (d := 9086380738369043484375) (by decide) data121_23_s0.property data121_23_s1.property) (by decide +kernel)⟩

private def data121_24_s0 : {v : ℕ // Piece 9086380738369043484375 2582239451918869850625 2147483648 5627282400437605306875 v} :=
  ⟨0, certify 9086380738369043484375 2582239451918869850625 2147483648 5627282400437605306875 0 (by decide +kernel)⟩

private def data121_24_s1 : {v : ℕ // Piece 9086380738369043484375 5627282400437605306875 1583284905 3236758004257320335625 v} :=
  ⟨0, certify 9086380738369043484375 5627282400437605306875 1583284905 3236758004257320335625 0 (by decide +kernel)⟩

private def data121_24 : Record := (9086380738369043484375, 2582239451918869850625, 3730768553, 3236758004257320335625, 0)

private def data121_24_cert : {o : Record // Valid o} :=
  ⟨data121_24, finish data121_24 (join (d := 9086380738369043484375) (by decide) data121_24_s0.property data121_24_s1.property) (by decide +kernel)⟩

private def data121_25_s0 : {v : ℕ // Piece 9086380738369043484375 5075035173685798571250 2147483648 7008234595788666240000 v} :=
  ⟨0, certify 9086380738369043484375 5075035173685798571250 2147483648 7008234595788666240000 0 (by decide +kernel)⟩

private def data121_25_s1 : {v : ℕ // Piece 9086380738369043484375 7008234595788666240000 1583284905 8717741962128441742500 v} :=
  ⟨1, certify 9086380738369043484375 7008234595788666240000 1583284905 8717741962128441742500 1 (by decide +kernel)⟩

private def data121_25 : Record := (9086380738369043484375, 5075035173685798571250, 3730768553, 8717741962128441742500, 1)

private def data121_25_cert : {o : Record // Valid o} :=
  ⟨data121_25, finish data121_25 (join (d := 9086380738369043484375) (by decide) data121_25_s0.property data121_25_s1.property) (by decide +kernel)⟩

private def data121_26_s0 : {v : ℕ // Piece 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 v} :=
  ⟨0, certify 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 0 (by decide +kernel)⟩

private def data121_26_s1 : {v : ℕ // Piece 9086380738369043484375 5192217564782310562500 1583284905 5192217564782310562500 v} :=
  ⟨1, certify 9086380738369043484375 5192217564782310562500 1583284905 5192217564782310562500 1 (by decide +kernel)⟩

private def data121_26 : Record := (9086380738369043484375, 1298054391195577640625, 3730768553, 5192217564782310562500, 1)

private def data121_26_cert : {o : Record // Valid o} :=
  ⟨data121_26, finish data121_26 (join (d := 9086380738369043484375) (by decide) data121_26_s0.property data121_26_s1.property) (by decide +kernel)⟩


private def runs121 : List Record := [data121_0, data121_1, data121_2, data121_3, data121_4, data121_5, data121_6, data121_7, data121_8, data121_9, data121_10, data121_11, data121_12, data121_13, data121_14, data121_15, data121_16, data121_17, data121_18, data121_19, data121_20, data121_21, data121_22, data121_23, data121_24, data121_25, data121_26]

private lemma cert121 : ∀ o ∈ runs121, Valid o :=
  valid_cons (o := data121_0) data121_0_cert.property (
    valid_cons (o := data121_1) data121_1_cert.property (
    valid_cons (o := data121_2) data121_2_cert.property (
    valid_cons (o := data121_3) data121_3_cert.property (
    valid_cons (o := data121_4) data121_4_cert.property (
    valid_cons (o := data121_5) data121_5_cert.property (
    valid_cons (o := data121_6) data121_6_cert.property (
    valid_cons (o := data121_7) data121_7_cert.property (
    valid_cons (o := data121_8) data121_8_cert.property (
    valid_cons (o := data121_9) data121_9_cert.property (
    valid_cons (o := data121_10) data121_10_cert.property (
    valid_cons (o := data121_11) data121_11_cert.property (
    valid_cons (o := data121_12) data121_12_cert.property (
    valid_cons (o := data121_13) data121_13_cert.property (
    valid_cons (o := data121_14) data121_14_cert.property (
    valid_cons (o := data121_15) data121_15_cert.property (
    valid_cons (o := data121_16) data121_16_cert.property (
    valid_cons (o := data121_17) data121_17_cert.property (
    valid_cons (o := data121_18) data121_18_cert.property (
    valid_cons (o := data121_19) data121_19_cert.property (
    valid_cons (o := data121_20) data121_20_cert.property (
    valid_cons (o := data121_21) data121_21_cert.property (
    valid_cons (o := data121_22) data121_22_cert.property (
    valid_cons (o := data121_23) data121_23_cert.property (
    valid_cons (o := data121_24) data121_24_cert.property (
    valid_cons (o := data121_25) data121_25_cert.property (
    valid_cons (o := data121_26) data121_26_cert.property (
    valid_empty)))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row121 : Covered 121 28 42567525 :=
  col28 121 (by decide) runs121 [0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert121 (by decide +kernel)

private def data124_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data124_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 1675138905 3362571625275925367 v} :=
  ⟨1, certify 3698160658676859375 2003467896301271656 1675138905 3362571625275925367 1 (by decide +kernel)⟩

private def data124_0 : Record := (3698160658676859375, 1, 3822622553, 3362571625275925367, 0)

private def data124_0_cert : {o : Record // Valid o} :=
  ⟨data124_0, finish data124_0 (join (d := 3698160658676859375) (by decide) data124_0_s0.property data124_0_s1.property) (by decide +kernel)⟩

private def data124_1_s0 : {v : ℕ // Piece 3698160658676859375 1382340708591016907 2147483648 48144305503325492 v} :=
  ⟨1, certify 3698160658676859375 1382340708591016907 2147483648 48144305503325492 1 (by decide +kernel)⟩

private def data124_1_s1 : {v : ℕ // Piece 3698160658676859375 48144305503325492 1675138905 1665216895619804869 v} :=
  ⟨0, certify 3698160658676859375 48144305503325492 1675138905 1665216895619804869 0 (by decide +kernel)⟩

private def data124_1 : Record := (3698160658676859375, 1382340708591016907, 3822622553, 1665216895619804869, 1)

private def data124_1_cert : {o : Record // Valid o} :=
  ⟨data124_1, finish data124_1 (join (d := 3698160658676859375) (by decide) data124_1_s0.property data124_1_s1.property) (by decide +kernel)⟩

private def data124_2_s0 : {v : ℕ // Piece 3698160658676859375 280712010290445674 2147483648 3286276872828313019 v} :=
  ⟨0, certify 3698160658676859375 280712010290445674 2147483648 3286276872828313019 0 (by decide +kernel)⟩

private def data124_2_s1 : {v : ℕ // Piece 3698160658676859375 3286276872828313019 1675138905 3233133782642027983 v} :=
  ⟨0, certify 3698160658676859375 3286276872828313019 1675138905 3233133782642027983 0 (by decide +kernel)⟩

private def data124_2 : Record := (3698160658676859375, 280712010290445674, 3822622553, 3233133782642027983, 0)

private def data124_2_cert : {o : Record // Valid o} :=
  ⟨data124_2, finish data124_2 (join (d := 3698160658676859375) (by decide) data124_2_s0.property data124_2_s1.property) (by decide +kernel)⟩

private def data124_3_s0 : {v : ℕ // Piece 3698160658676859375 3188045986006901893 2147483648 1174600647765332308 v} :=
  ⟨0, certify 3698160658676859375 3188045986006901893 2147483648 1174600647765332308 0 (by decide +kernel)⟩

private def data124_3_s1 : {v : ℕ // Piece 3698160658676859375 1174600647765332308 1675138905 526719154522738481 v} :=
  ⟨0, certify 3698160658676859375 1174600647765332308 1675138905 526719154522738481 0 (by decide +kernel)⟩

private def data124_3 : Record := (3698160658676859375, 3188045986006901893, 3822622553, 526719154522738481, 0)

private def data124_3_cert : {o : Record // Valid o} :=
  ⟨data124_3, finish data124_3 (join (d := 3698160658676859375) (by decide) data124_3_s0.property data124_3_s1.property) (by decide +kernel)⟩

private def data124_4_s0 : {v : ℕ // Piece 3698160658676859375 2875004497362355221 2147483648 525162512543306601 v} :=
  ⟨0, certify 3698160658676859375 2875004497362355221 2147483648 525162512543306601 0 (by decide +kernel)⟩

private def data124_4_s1 : {v : ℕ // Piece 3698160658676859375 525162512543306601 1675138905 1530167458901556732 v} :=
  ⟨1, certify 3698160658676859375 525162512543306601 1675138905 1530167458901556732 1 (by decide +kernel)⟩

private def data124_4 : Record := (3698160658676859375, 2875004497362355221, 3822622553, 1530167458901556732, 1)

private def data124_4_cert : {o : Record // Valid o} :=
  ⟨data124_4, finish data124_4 (join (d := 3698160658676859375) (by decide) data124_4_s0.property data124_4_s1.property) (by decide +kernel)⟩

private def data124_5_s0 : {v : ℕ // Piece 3698160658676859375 714363116643976497 2147483648 1560510494304909657 v} :=
  ⟨0, certify 3698160658676859375 714363116643976497 2147483648 1560510494304909657 0 (by decide +kernel)⟩

private def data124_5_s1 : {v : ℕ // Piece 3698160658676859375 1560510494304909657 1675138905 3652040933496802524 v} :=
  ⟨0, certify 3698160658676859375 1560510494304909657 1675138905 3652040933496802524 0 (by decide +kernel)⟩

private def data124_5 : Record := (3698160658676859375, 714363116643976497, 3822622553, 3652040933496802524, 0)

private def data124_5_cert : {o : Record // Valid o} :=
  ⟨data124_5, finish data124_5 (join (d := 3698160658676859375) (by decide) data124_5_s0.property data124_5_s1.property) (by decide +kernel)⟩

private def data124_6_s0 : {v : ℕ // Piece 3698160658676859375 2070348908265222679 2147483648 3687070577893086424 v} :=
  ⟨1, certify 3698160658676859375 2070348908265222679 2147483648 3687070577893086424 1 (by decide +kernel)⟩

private def data124_6_s1 : {v : ℕ // Piece 3698160658676859375 3687070577893086424 1675138905 3027214878230970068 v} :=
  ⟨0, certify 3698160658676859375 3687070577893086424 1675138905 3027214878230970068 0 (by decide +kernel)⟩

private def data124_6 : Record := (3698160658676859375, 2070348908265222679, 3822622553, 3027214878230970068, 1)

private def data124_6_cert : {o : Record // Valid o} :=
  ⟨data124_6, finish data124_6 (join (d := 3698160658676859375) (by decide) data124_6_s0.property data124_6_s1.property) (by decide +kernel)⟩

private def data124_7_s0 : {v : ℕ // Piece 3698160658676859375 1937310750090204428 2147483648 1270245497917639643 v} :=
  ⟨0, certify 3698160658676859375 1937310750090204428 2147483648 1270245497917639643 0 (by decide +kernel)⟩

private def data124_7_s1 : {v : ℕ // Piece 3698160658676859375 1270245497917639643 1675138905 593383352950050076 v} :=
  ⟨0, certify 3698160658676859375 1270245497917639643 1675138905 593383352950050076 0 (by decide +kernel)⟩

private def data124_7 : Record := (3698160658676859375, 1937310750090204428, 3822622553, 593383352950050076, 0)

private def data124_7_cert : {o : Record // Valid o} :=
  ⟨data124_7, finish data124_7 (join (d := 3698160658676859375) (by decide) data124_7_s0.property data124_7_s1.property) (by decide +kernel)⟩

private def data124_8_s0 : {v : ℕ // Piece 3698160658676859375 2846354181285319106 2147483648 675983392980122036 v} :=
  ⟨0, certify 3698160658676859375 2846354181285319106 2147483648 675983392980122036 0 (by decide +kernel)⟩

private def data124_8_s1 : {v : ℕ // Piece 3698160658676859375 675983392980122036 1675138905 3382825038637333777 v} :=
  ⟨1, certify 3698160658676859375 675983392980122036 1675138905 3382825038637333777 1 (by decide +kernel)⟩

private def data124_8 : Record := (3698160658676859375, 2846354181285319106, 3822622553, 3382825038637333777, 1)

private def data124_8_cert : {o : Record // Valid o} :=
  ⟨data124_8, finish data124_8 (join (d := 3698160658676859375) (by decide) data124_8_s0.property data124_8_s1.property) (by decide +kernel)⟩

private def data124_9_s0 : {v : ℕ // Piece 3698160658676859375 222271410775195567 2147483648 3398652249801620827 v} :=
  ⟨1, certify 3698160658676859375 222271410775195567 2147483648 3398652249801620827 1 (by decide +kernel)⟩

private def data124_9_s1 : {v : ℕ // Piece 3698160658676859375 3398652249801620827 1675138905 3445777822527263714 v} :=
  ⟨0, certify 3698160658676859375 3398652249801620827 1675138905 3445777822527263714 0 (by decide +kernel)⟩

private def data124_9 : Record := (3698160658676859375, 222271410775195567, 3822622553, 3445777822527263714, 1)

private def data124_9_cert : {o : Record // Valid o} :=
  ⟨data124_9, finish data124_9 (join (d := 3698160658676859375) (by decide) data124_9_s0.property data124_9_s1.property) (by decide +kernel)⟩

private def data124_10_s0 : {v : ℕ // Piece 3698160658676859375 3454454323284185544 2147483648 122566315816703364 v} :=
  ⟨1, certify 3698160658676859375 3454454323284185544 2147483648 122566315816703364 1 (by decide +kernel)⟩

private def data124_10_s1 : {v : ℕ // Piece 3698160658676859375 122566315816703364 1675138905 2455553852971700898 v} :=
  ⟨1, certify 3698160658676859375 122566315816703364 1675138905 2455553852971700898 1 (by decide +kernel)⟩

private def data124_10 : Record := (3698160658676859375, 3454454323284185544, 3822622553, 2455553852971700898, 0)

private def data124_10_cert : {o : Record // Valid o} :=
  ⟨data124_10, finish data124_10 (join (d := 3698160658676859375) (by decide) data124_10_s0.property data124_10_s1.property) (by decide +kernel)⟩

private def data124_11_s0 : {v : ℕ // Piece 3698160658676859375 1271588506245706233 2147483648 2324828830815603723 v} :=
  ⟨0, certify 3698160658676859375 1271588506245706233 2147483648 2324828830815603723 0 (by decide +kernel)⟩

private def data124_11_s1 : {v : ℕ // Piece 3698160658676859375 2324828830815603723 1675138905 2724312110874868761 v} :=
  ⟨0, certify 3698160658676859375 2324828830815603723 1675138905 2724312110874868761 0 (by decide +kernel)⟩

private def data124_11 : Record := (3698160658676859375, 1271588506245706233, 3822622553, 2724312110874868761, 0)

private def data124_11_cert : {o : Record // Valid o} :=
  ⟨data124_11, finish data124_11 (join (d := 3698160658676859375) (by decide) data124_11_s0.property data124_11_s1.property) (by decide +kernel)⟩

private def data124_12_s0 : {v : ℕ // Piece 3698160658676859375 510682144476133096 2147483648 2376354787668530101 v} :=
  ⟨1, certify 3698160658676859375 510682144476133096 2147483648 2376354787668530101 1 (by decide +kernel)⟩

private def data124_12_s1 : {v : ℕ // Piece 3698160658676859375 2376354787668530101 1675138905 2849370115283005607 v} :=
  ⟨1, certify 3698160658676859375 2376354787668530101 1675138905 2849370115283005607 1 (by decide +kernel)⟩

private def data124_12 : Record := (3698160658676859375, 510682144476133096, 3822622553, 2849370115283005607, 0)

private def data124_12_cert : {o : Record // Valid o} :=
  ⟨data124_12, finish data124_12 (join (d := 3698160658676859375) (by decide) data124_12_s0.property data124_12_s1.property) (by decide +kernel)⟩

private def data124_13_s0 : {v : ℕ // Piece 3698160658676859375 666740024664340622 2147483648 1068042623237525657 v} :=
  ⟨1, certify 3698160658676859375 666740024664340622 2147483648 1068042623237525657 1 (by decide +kernel)⟩

private def data124_13_s1 : {v : ℕ // Piece 3698160658676859375 1068042623237525657 1675138905 411297049302061399 v} :=
  ⟨0, certify 3698160658676859375 1068042623237525657 1675138905 411297049302061399 0 (by decide +kernel)⟩

private def data124_13 : Record := (3698160658676859375, 666740024664340622, 3822622553, 411297049302061399, 1)

private def data124_13_cert : {o : Record // Valid o} :=
  ⟨data124_13, finish data124_13 (join (d := 3698160658676859375) (by decide) data124_13_s0.property data124_13_s1.property) (by decide +kernel)⟩

private def data124_14_s0 : {v : ℕ // Piece 3698160658676859375 1335695754015938804 2147483648 3136558913675051924 v} :=
  ⟨1, certify 3698160658676859375 1335695754015938804 2147483648 3136558913675051924 1 (by decide +kernel)⟩

private def data124_14_s1 : {v : ℕ // Piece 3698160658676859375 3136558913675051924 1675138905 2389278168227272318 v} :=
  ⟨0, certify 3698160658676859375 3136558913675051924 1675138905 2389278168227272318 0 (by decide +kernel)⟩

private def data124_14 : Record := (3698160658676859375, 1335695754015938804, 3822622553, 2389278168227272318, 1)

private def data124_14_cert : {o : Record // Valid o} :=
  ⟨data124_14, finish data124_14 (join (d := 3698160658676859375) (by decide) data124_14_s0.property data124_14_s1.property) (by decide +kernel)⟩

private def data124_15_s0 : {v : ℕ // Piece 3698160658676859375 2884184465270337928 2147483648 2666257162453637518 v} :=
  ⟨0, certify 3698160658676859375 2884184465270337928 2147483648 2666257162453637518 0 (by decide +kernel)⟩

private def data124_15_s1 : {v : ℕ // Piece 3698160658676859375 2666257162453637518 1675138905 1769832144296435201 v} :=
  ⟨1, certify 3698160658676859375 2666257162453637518 1675138905 1769832144296435201 1 (by decide +kernel)⟩

private def data124_15 : Record := (3698160658676859375, 2884184465270337928, 3822622553, 1769832144296435201, 1)

private def data124_15_cert : {o : Record // Valid o} :=
  ⟨data124_15, finish data124_15 (join (d := 3698160658676859375) (by decide) data124_15_s0.property data124_15_s1.property) (by decide +kernel)⟩

private def data124_16_s0 : {v : ℕ // Piece 3698160658676859375 179662470998313726 2147483648 2386059368620128381 v} :=
  ⟨0, certify 3698160658676859375 179662470998313726 2147483648 2386059368620128381 0 (by decide +kernel)⟩

private def data124_16_s1 : {v : ℕ // Piece 3698160658676859375 2386059368620128381 1675138905 3233940615709234317 v} :=
  ⟨1, certify 3698160658676859375 2386059368620128381 1675138905 3233940615709234317 1 (by decide +kernel)⟩

private def data124_16 : Record := (3698160658676859375, 179662470998313726, 3822622553, 3233940615709234317, 1)

private def data124_16_cert : {o : Record // Valid o} :=
  ⟨data124_16, finish data124_16 (join (d := 3698160658676859375) (by decide) data124_16_s0.property data124_16_s1.property) (by decide +kernel)⟩

private def data124_17_s0 : {v : ℕ // Piece 3698160658676859375 2188355809798995282 2147483648 1201744891728686367 v} :=
  ⟨0, certify 3698160658676859375 2188355809798995282 2147483648 1201744891728686367 0 (by decide +kernel)⟩

private def data124_17_s1 : {v : ℕ // Piece 3698160658676859375 1201744891728686367 1675138905 3322094840817727869 v} :=
  ⟨1, certify 3698160658676859375 1201744891728686367 1675138905 3322094840817727869 1 (by decide +kernel)⟩

private def data124_17 : Record := (3698160658676859375, 2188355809798995282, 3822622553, 3322094840817727869, 1)

private def data124_17_cert : {o : Record // Valid o} :=
  ⟨data124_17, finish data124_17 (join (d := 3698160658676859375) (by decide) data124_17_s0.property data124_17_s1.property) (by decide +kernel)⟩

private def data124_18_s0 : {v : ℕ // Piece 3698160658676859375 2811179259927091674 2147483648 88749106207964019 v} :=
  ⟨0, certify 3698160658676859375 2811179259927091674 2147483648 88749106207964019 0 (by decide +kernel)⟩

private def data124_18_s1 : {v : ℕ // Piece 3698160658676859375 88749106207964019 1675138905 2521700116418875608 v} :=
  ⟨1, certify 3698160658676859375 88749106207964019 1675138905 2521700116418875608 1 (by decide +kernel)⟩

private def data124_18 : Record := (3698160658676859375, 2811179259927091674, 3822622553, 2521700116418875608, 1)

private def data124_18_cert : {o : Record // Valid o} :=
  ⟨data124_18, finish data124_18 (join (d := 3698160658676859375) (by decide) data124_18_s0.property data124_18_s1.property) (by decide +kernel)⟩

private def data124_19_s0 : {v : ℕ // Piece 3698160658676859375 1508561443121815143 2147483648 3230384355915424308 v} :=
  ⟨0, certify 3698160658676859375 1508561443121815143 2147483648 3230384355915424308 0 (by decide +kernel)⟩

private def data124_19_s1 : {v : ℕ // Piece 3698160658676859375 3230384355915424308 1675138905 3273302488759823106 v} :=
  ⟨0, certify 3698160658676859375 3230384355915424308 1675138905 3273302488759823106 0 (by decide +kernel)⟩

private def data124_19 : Record := (3698160658676859375, 1508561443121815143, 3822622553, 3273302488759823106, 0)

private def data124_19_cert : {o : Record // Valid o} :=
  ⟨data124_19, finish data124_19 (join (d := 3698160658676859375) (by decide) data124_19_s0.property data124_19_s1.property) (by decide +kernel)⟩

private def data124_20_s0 : {v : ℕ // Piece 3698160658676859375 1910446742650512600 2147483648 3112759194002490600 v} :=
  ⟨0, certify 3698160658676859375 1910446742650512600 2147483648 3112759194002490600 0 (by decide +kernel)⟩

private def data124_20_s1 : {v : ℕ // Piece 3698160658676859375 3112759194002490600 1675138905 1374242033467671075 v} :=
  ⟨1, certify 3698160658676859375 3112759194002490600 1675138905 1374242033467671075 1 (by decide +kernel)⟩

private def data124_20 : Record := (3698160658676859375, 1910446742650512600, 3822622553, 1374242033467671075, 1)

private def data124_20_cert : {o : Record // Valid o} :=
  ⟨data124_20, finish data124_20 (join (d := 3698160658676859375) (by decide) data124_20_s0.property data124_20_s1.property) (by decide +kernel)⟩

private def data124_21_s0 : {v : ℕ // Piece 3698160658676859375 514345150059552000 2147483648 3039728386939783875 v} :=
  ⟨1, certify 3698160658676859375 514345150059552000 2147483648 3039728386939783875 1 (by decide +kernel)⟩

private def data124_21_s1 : {v : ℕ // Piece 3698160658676859375 3039728386939783875 1675138905 2898370222653693375 v} :=
  ⟨1, certify 3698160658676859375 3039728386939783875 1675138905 2898370222653693375 1 (by decide +kernel)⟩

private def data124_21 : Record := (3698160658676859375, 514345150059552000, 3822622553, 2898370222653693375, 0)

private def data124_21_cert : {o : Record // Valid o} :=
  ⟨data124_21, finish data124_21 (join (d := 3698160658676859375) (by decide) data124_21_s0.property data124_21_s1.property) (by decide +kernel)⟩

private def data124_22_s0 : {v : ℕ // Piece 3698160658676859375 1785179643903810000 2147483648 3029264503631375625 v} :=
  ⟨0, certify 3698160658676859375 1785179643903810000 2147483648 3029264503631375625 0 (by decide +kernel)⟩

private def data124_22_s1 : {v : ℕ // Piece 3698160658676859375 3029264503631375625 1675138905 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 3029264503631375625 1675138905 1682138752218973125 1 (by decide +kernel)⟩

private def data124_22 : Record := (3698160658676859375, 1785179643903810000, 3822622553, 1682138752218973125, 1)

private def data124_22_cert : {o : Record // Valid o} :=
  ⟨data124_22, finish data124_22 (join (d := 3698160658676859375) (by decide) data124_22_s0.property data124_22_s1.property) (by decide +kernel)⟩

private def data124_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data124_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 1675138905 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 1675138905 147926426347074375 0 (by decide +kernel)⟩

private def data124_23 : Record := (3698160658676859375, 443779279041223125, 3822622553, 147926426347074375, 0)

private def data124_23_cert : {o : Record // Valid o} :=
  ⟨data124_23, finish data124_23 (join (d := 3698160658676859375) (by decide) data124_23_s0.property data124_23_s1.property) (by decide +kernel)⟩


private def runs124 : List Record := [data124_0, data124_1, data124_2, data124_3, data124_4, data124_5, data124_6, data124_7, data124_8, data124_9, data124_10, data124_11, data124_12, data124_13, data124_14, data124_15, data124_16, data124_17, data124_18, data124_19, data124_20, data124_21, data124_22, data124_23]

private lemma cert124 : ∀ o ∈ runs124, Valid o :=
  valid_cons (o := data124_0) data124_0_cert.property (
    valid_cons (o := data124_1) data124_1_cert.property (
    valid_cons (o := data124_2) data124_2_cert.property (
    valid_cons (o := data124_3) data124_3_cert.property (
    valid_cons (o := data124_4) data124_4_cert.property (
    valid_cons (o := data124_5) data124_5_cert.property (
    valid_cons (o := data124_6) data124_6_cert.property (
    valid_cons (o := data124_7) data124_7_cert.property (
    valid_cons (o := data124_8) data124_8_cert.property (
    valid_cons (o := data124_9) data124_9_cert.property (
    valid_cons (o := data124_10) data124_10_cert.property (
    valid_cons (o := data124_11) data124_11_cert.property (
    valid_cons (o := data124_12) data124_12_cert.property (
    valid_cons (o := data124_13) data124_13_cert.property (
    valid_cons (o := data124_14) data124_14_cert.property (
    valid_cons (o := data124_15) data124_15_cert.property (
    valid_cons (o := data124_16) data124_16_cert.property (
    valid_cons (o := data124_17) data124_17_cert.property (
    valid_cons (o := data124_18) data124_18_cert.property (
    valid_cons (o := data124_19) data124_19_cert.property (
    valid_cons (o := data124_20) data124_20_cert.property (
    valid_cons (o := data124_21) data124_21_cert.property (
    valid_cons (o := data124_22) data124_22_cert.property (
    valid_cons (o := data124_23) data124_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row124 : Covered 124 25 17325 :=
  col25 124 (by decide) runs124 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert124 (by decide +kernel)

private def data125_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data125_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 1705756905 1893154274306232242 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 1705756905 1893154274306232242 0 (by decide +kernel)⟩

private def data125_0 : Record := (3698160658676859375, 1, 3853240553, 1893154274306232242, 1)

private def data125_0_cert : {o : Record // Valid o} :=
  ⟨data125_0, finish data125_0 (join (d := 3698160658676859375) (by decide) data125_0_s0.property data125_0_s1.property) (by decide +kernel)⟩

private def data125_1_s0 : {v : ℕ // Piece 3698160658676859375 1968106711810914407 2147483648 952287625734101117 v} :=
  ⟨1, certify 3698160658676859375 1968106711810914407 2147483648 952287625734101117 1 (by decide +kernel)⟩

private def data125_1_s1 : {v : ℕ // Piece 3698160658676859375 952287625734101117 1705756905 2589295341253272994 v} :=
  ⟨0, certify 3698160658676859375 952287625734101117 1705756905 2589295341253272994 0 (by decide +kernel)⟩

private def data125_1 : Record := (3698160658676859375, 1968106711810914407, 3853240553, 2589295341253272994, 1)

private def data125_1_cert : {o : Record // Valid o} :=
  ⟨data125_1, finish data125_1 (join (d := 3698160658676859375) (by decide) data125_1_s0.property data125_1_s1.property) (by decide +kernel)⟩

private def data125_2_s0 : {v : ℕ // Piece 3698160658676859375 3695567437103901299 2147483648 1507558812223828019 v} :=
  ⟨1, certify 3698160658676859375 3695567437103901299 2147483648 1507558812223828019 1 (by decide +kernel)⟩

private def data125_2_s1 : {v : ℕ // Piece 3698160658676859375 1507558812223828019 1705756905 3025587595779638608 v} :=
  ⟨0, certify 3698160658676859375 1507558812223828019 1705756905 3025587595779638608 0 (by decide +kernel)⟩

private def data125_2 : Record := (3698160658676859375, 3695567437103901299, 3853240553, 3025587595779638608, 1)

private def data125_2_cert : {o : Record // Valid o} :=
  ⟨data125_2, finish data125_2 (join (d := 3698160658676859375) (by decide) data125_2_s0.property data125_2_s1.property) (by decide +kernel)⟩

private def data125_3_s0 : {v : ℕ // Piece 3698160658676859375 1726340967071490643 2147483648 653131920518364808 v} :=
  ⟨0, certify 3698160658676859375 1726340967071490643 2147483648 653131920518364808 0 (by decide +kernel)⟩

private def data125_3_s1 : {v : ℕ // Piece 3698160658676859375 653131920518364808 1705756905 817087063495755356 v} :=
  ⟨0, certify 3698160658676859375 653131920518364808 1705756905 817087063495755356 0 (by decide +kernel)⟩

private def data125_3 : Record := (3698160658676859375, 1726340967071490643, 3853240553, 817087063495755356, 0)

private def data125_3_cert : {o : Record // Valid o} :=
  ⟨data125_3, finish data125_3 (join (d := 3698160658676859375) (by decide) data125_3_s0.property data125_3_s1.property) (by decide +kernel)⟩

private def data125_4_s0 : {v : ℕ // Piece 3698160658676859375 3343702683156943971 2147483648 2009967404443010976 v} :=
  ⟨1, certify 3698160658676859375 3343702683156943971 2147483648 2009967404443010976 1 (by decide +kernel)⟩

private def data125_4_s1 : {v : ℕ // Piece 3698160658676859375 2009967404443010976 1705756905 1754298407912275482 v} :=
  ⟨1, certify 3698160658676859375 2009967404443010976 1705756905 1754298407912275482 1 (by decide +kernel)⟩

private def data125_4 : Record := (3698160658676859375, 3343702683156943971, 3853240553, 1754298407912275482, 0)

private def data125_4_cert : {o : Record // Valid o} :=
  ⟨data125_4, finish data125_4 (join (d := 3698160658676859375) (by decide) data125_4_s0.property data125_4_s1.property) (by decide +kernel)⟩

private def data125_5_s0 : {v : ℕ // Piece 3698160658676859375 1610886912686851497 2147483648 1784641443315628407 v} :=
  ⟨0, certify 3698160658676859375 1610886912686851497 2147483648 1784641443315628407 0 (by decide +kernel)⟩

private def data125_5_s1 : {v : ℕ // Piece 3698160658676859375 1784641443315628407 1705756905 2845420098243444399 v} :=
  ⟨0, certify 3698160658676859375 1784641443315628407 1705756905 2845420098243444399 0 (by decide +kernel)⟩

private def data125_5 : Record := (3698160658676859375, 1610886912686851497, 3853240553, 2845420098243444399, 0)

private def data125_5_cert : {o : Record // Valid o} :=
  ⟨data125_5, finish data125_5 (join (d := 3698160658676859375) (by decide) data125_5_s0.property data125_5_s1.property) (by decide +kernel)⟩

private def data125_6_s0 : {v : ℕ // Piece 3698160658676859375 126507127379217679 2147483648 2581840496908056424 v} :=
  ⟨1, certify 3698160658676859375 126507127379217679 2147483648 2581840496908056424 1 (by decide +kernel)⟩

private def data125_6_s1 : {v : ℕ // Piece 3698160658676859375 2581840496908056424 1705756905 3492117223108565693 v} :=
  ⟨0, certify 3698160658676859375 2581840496908056424 1705756905 3492117223108565693 0 (by decide +kernel)⟩

private def data125_6 : Record := (3698160658676859375, 126507127379217679, 3853240553, 3492117223108565693, 1)

private def data125_6_cert : {o : Record // Valid o} :=
  ⟨data125_6, finish data125_6 (join (d := 3698160658676859375) (by decide) data125_6_s0.property data125_6_s1.property) (by decide +kernel)⟩

private def data125_7_s0 : {v : ℕ // Piece 3698160658676859375 820628180861728178 2147483648 1765774432101047768 v} :=
  ⟨1, certify 3698160658676859375 820628180861728178 2147483648 1765774432101047768 1 (by decide +kernel)⟩

private def data125_7_s1 : {v : ℕ // Piece 3698160658676859375 1765774432101047768 1705756905 1929250212977124451 v} :=
  ⟨1, certify 3698160658676859375 1765774432101047768 1705756905 1929250212977124451 1 (by decide +kernel)⟩

private def data125_7 : Record := (3698160658676859375, 820628180861728178, 3853240553, 1929250212977124451, 0)

private def data125_7_cert : {o : Record // Valid o} :=
  ⟨data125_7, finish data125_7 (join (d := 3698160658676859375) (by decide) data125_7_s0.property data125_7_s1.property) (by decide +kernel)⟩

private def data125_8_s0 : {v : ℕ // Piece 3698160658676859375 1600817198141115356 2147483648 2915334637528665161 v} :=
  ⟨0, certify 3698160658676859375 1600817198141115356 2147483648 2915334637528665161 0 (by decide +kernel)⟩

private def data125_8_s1 : {v : ℕ // Piece 3698160658676859375 2915334637528665161 1705756905 84888936694976902 v} :=
  ⟨0, certify 3698160658676859375 2915334637528665161 1705756905 84888936694976902 0 (by decide +kernel)⟩

private def data125_8 : Record := (3698160658676859375, 1600817198141115356, 3853240553, 84888936694976902, 0)

private def data125_8_cert : {o : Record // Valid o} :=
  ⟨data125_8, finish data125_8 (join (d := 3698160658676859375) (by decide) data125_8_s0.property data125_8_s1.property) (by decide +kernel)⟩

private def data125_9_s0 : {v : ℕ // Piece 3698160658676859375 452936032171154317 2147483648 1187960068215607702 v} :=
  ⟨1, certify 3698160658676859375 452936032171154317 2147483648 1187960068215607702 1 (by decide +kernel)⟩

private def data125_9_s1 : {v : ℕ // Piece 3698160658676859375 1187960068215607702 1705756905 1137646683025576214 v} :=
  ⟨0, certify 3698160658676859375 1187960068215607702 1705756905 1137646683025576214 0 (by decide +kernel)⟩

private def data125_9 : Record := (3698160658676859375, 452936032171154317, 3853240553, 1137646683025576214, 1)

private def data125_9_cert : {o : Record // Valid o} :=
  ⟨data125_9, finish data125_9 (join (d := 3698160658676859375) (by decide) data125_9_s0.property data125_9_s1.property) (by decide +kernel)⟩

private def data125_10_s0 : {v : ℕ // Piece 3698160658676859375 1044002533147169919 2147483648 2247633978331375239 v} :=
  ⟨1, certify 3698160658676859375 1044002533147169919 2147483648 2247633978331375239 1 (by decide +kernel)⟩

private def data125_10_s1 : {v : ℕ // Piece 3698160658676859375 2247633978331375239 1705756905 2950674432631031523 v} :=
  ⟨0, certify 3698160658676859375 2247633978331375239 1705756905 2950674432631031523 0 (by decide +kernel)⟩

private def data125_10 : Record := (3698160658676859375, 1044002533147169919, 3853240553, 2950674432631031523, 1)

private def data125_10_cert : {o : Record // Valid o} :=
  ⟨data125_10, finish data125_10 (join (d := 3698160658676859375) (by decide) data125_10_s0.property data125_10_s1.property) (by decide +kernel)⟩

private def data125_11_s0 : {v : ℕ // Piece 3698160658676859375 1246335491245368108 2147483648 2452430338805184348 v} :=
  ⟨1, certify 3698160658676859375 1246335491245368108 2147483648 2452430338805184348 1 (by decide +kernel)⟩

private def data125_11_s1 : {v : ℕ // Piece 3698160658676859375 2452430338805184348 1705756905 2392626148692919386 v} :=
  ⟨1, certify 3698160658676859375 2452430338805184348 1705756905 2392626148692919386 1 (by decide +kernel)⟩

private def data125_11 : Record := (3698160658676859375, 1246335491245368108, 3853240553, 2392626148692919386, 0)

private def data125_11_cert : {o : Record // Valid o} :=
  ⟨data125_11, finish data125_11 (join (d := 3698160658676859375) (by decide) data125_11_s0.property data125_11_s1.property) (by decide +kernel)⟩

private def data125_12_s0 : {v : ℕ // Piece 3698160658676859375 1561786689451618096 2147483648 367863060993346351 v} :=
  ⟨1, certify 3698160658676859375 1561786689451618096 2147483648 367863060993346351 1 (by decide +kernel)⟩

private def data125_12_s1 : {v : ℕ // Piece 3698160658676859375 367863060993346351 1705756905 1337465332239976232 v} :=
  ⟨0, certify 3698160658676859375 367863060993346351 1705756905 1337465332239976232 0 (by decide +kernel)⟩

private def data125_12 : Record := (3698160658676859375, 1561786689451618096, 3853240553, 1337465332239976232, 1)

private def data125_12_cert : {o : Record // Valid o} :=
  ⟨data125_12, finish data125_12 (join (d := 3698160658676859375) (by decide) data125_12_s0.property data125_12_s1.property) (by decide +kernel)⟩

private def data125_13_s0 : {v : ℕ // Piece 3698160658676859375 233587244033770622 2147483648 1608119323683933782 v} :=
  ⟨0, certify 3698160658676859375 233587244033770622 2147483648 1608119323683933782 0 (by decide +kernel)⟩

private def data125_13_s1 : {v : ℕ // Piece 3698160658676859375 1608119323683933782 1705756905 2287528314099325774 v} :=
  ⟨0, certify 3698160658676859375 1608119323683933782 1705756905 2287528314099325774 0 (by decide +kernel)⟩

private def data125_13 : Record := (3698160658676859375, 233587244033770622, 3853240553, 2287528314099325774, 0)

private def data125_13_cert : {o : Record // Valid o} :=
  ⟨data125_13, finish data125_13 (join (d := 3698160658676859375) (by decide) data125_13_s0.property data125_13_s1.property) (by decide +kernel)⟩

private def data125_14_s0 : {v : ℕ // Piece 3698160658676859375 3369793165507709429 2147483648 2585632975986675674 v} :=
  ⟨1, certify 3698160658676859375 3369793165507709429 2147483648 2585632975986675674 1 (by decide +kernel)⟩

private def data125_14_s1 : {v : ℕ // Piece 3698160658676859375 2585632975986675674 1705756905 1741711420102100443 v} :=
  ⟨0, certify 3698160658676859375 2585632975986675674 1705756905 1741711420102100443 0 (by decide +kernel)⟩

private def data125_14 : Record := (3698160658676859375, 3369793165507709429, 3853240553, 1741711420102100443, 1)

private def data125_14_cert : {o : Record // Valid o} :=
  ⟨data125_14, finish data125_14 (join (d := 3698160658676859375) (by decide) data125_14_s0.property data125_14_s1.property) (by decide +kernel)⟩

private def data125_15_s0 : {v : ℕ // Piece 3698160658676859375 263290883463837928 2147483648 923789846645668768 v} :=
  ⟨1, certify 3698160658676859375 263290883463837928 2147483648 923789846645668768 1 (by decide +kernel)⟩

private def data125_15_s1 : {v : ℕ // Piece 3698160658676859375 923789846645668768 1705756905 2267402851100230826 v} :=
  ⟨1, certify 3698160658676859375 923789846645668768 1705756905 2267402851100230826 1 (by decide +kernel)⟩

private def data125_15 : Record := (3698160658676859375, 263290883463837928, 3853240553, 2267402851100230826, 0)

private def data125_15_cert : {o : Record // Valid o} :=
  ⟨data125_15, finish data125_15 (join (d := 3698160658676859375) (by decide) data125_15_s0.property data125_15_s1.property) (by decide +kernel)⟩

private def data125_16_s0 : {v : ℕ // Piece 3698160658676859375 542754608395678101 2147483648 2883630075423924006 v} :=
  ⟨0, certify 3698160658676859375 542754608395678101 2147483648 2883630075423924006 0 (by decide +kernel)⟩

private def data125_16_s1 : {v : ℕ // Piece 3698160658676859375 2883630075423924006 1705756905 2907600385478844942 v} :=
  ⟨1, certify 3698160658676859375 2883630075423924006 1705756905 2907600385478844942 1 (by decide +kernel)⟩

private def data125_16 : Record := (3698160658676859375, 542754608395678101, 3853240553, 2907600385478844942, 1)

private def data125_16_cert : {o : Record // Valid o} :=
  ⟨data125_16, finish data125_16 (join (d := 3698160658676859375) (by decide) data125_16_s0.property data125_16_s1.property) (by decide +kernel)⟩

private def data125_17_s0 : {v : ℕ // Piece 3698160658676859375 52401786903802782 2147483648 2690030077867687617 v} :=
  ⟨1, certify 3698160658676859375 52401786903802782 2147483648 2690030077867687617 1 (by decide +kernel)⟩

private def data125_17_s1 : {v : ℕ // Piece 3698160658676859375 2690030077867687617 1705756905 2886417686765587869 v} :=
  ⟨0, certify 3698160658676859375 2690030077867687617 1705756905 2886417686765587869 0 (by decide +kernel)⟩

private def data125_17 : Record := (3698160658676859375, 52401786903802782, 3853240553, 2886417686765587869, 1)

private def data125_17_cert : {o : Record // Valid o} :=
  ⟨data125_17, finish data125_17 (join (d := 3698160658676859375) (by decide) data125_17_s0.property data125_17_s1.property) (by decide +kernel)⟩

private def data125_18_s0 : {v : ℕ // Piece 3698160658676859375 3685206434007151674 2147483648 3557962088646917769 v} :=
  ⟨1, certify 3698160658676859375 3685206434007151674 2147483648 3557962088646917769 1 (by decide +kernel)⟩

private def data125_18_s1 : {v : ℕ // Piece 3698160658676859375 3557962088646917769 1705756905 1036505431564369983 v} :=
  ⟨0, certify 3698160658676859375 3557962088646917769 1705756905 1036505431564369983 0 (by decide +kernel)⟩

private def data125_18 : Record := (3698160658676859375, 3685206434007151674, 3853240553, 1036505431564369983, 1)

private def data125_18_cert : {o : Record // Valid o} :=
  ⟨data125_18, finish data125_18 (join (d := 3698160658676859375) (by decide) data125_18_s0.property data125_18_s1.property) (by decide +kernel)⟩

private def data125_19_s0 : {v : ℕ // Piece 3698160658676859375 1946994990211478268 2147483648 183233616464481183 v} :=
  ⟨0, certify 3698160658676859375 1946994990211478268 2147483648 183233616464481183 0 (by decide +kernel)⟩

private def data125_19_s1 : {v : ℕ // Piece 3698160658676859375 183233616464481183 1705756905 1237330358771151231 v} :=
  ⟨0, certify 3698160658676859375 183233616464481183 1705756905 1237330358771151231 0 (by decide +kernel)⟩

private def data125_19 : Record := (3698160658676859375, 1946994990211478268, 3853240553, 1237330358771151231, 0)

private def data125_19_cert : {o : Record // Valid o} :=
  ⟨data125_19, finish data125_19 (join (d := 3698160658676859375) (by decide) data125_19_s0.property data125_19_s1.property) (by decide +kernel)⟩

private def data125_20_s0 : {v : ℕ // Piece 3698160658676859375 1116939656090825100 2147483648 1283516541828053100 v} :=
  ⟨1, certify 3698160658676859375 1116939656090825100 2147483648 1283516541828053100 1 (by decide +kernel)⟩

private def data125_20_s1 : {v : ℕ // Piece 3698160658676859375 1283516541828053100 1705756905 2412065775625999200 v} :=
  ⟨1, certify 3698160658676859375 1283516541828053100 1705756905 2412065775625999200 1 (by decide +kernel)⟩

private def data125_20 : Record := (3698160658676859375, 1116939656090825100, 3853240553, 2412065775625999200, 0)

private def data125_20_cert : {o : Record // Valid o} :=
  ⟨data125_20, finish data125_20 (join (d := 3698160658676859375) (by decide) data125_20_s0.property data125_20_s1.property) (by decide +kernel)⟩

private def data125_21_s0 : {v : ℕ // Piece 3698160658676859375 1449848241582552000 2147483648 57812282710221375 v} :=
  ⟨1, certify 3698160658676859375 1449848241582552000 2147483648 57812282710221375 1 (by decide +kernel)⟩

private def data125_21_s1 : {v : ℕ // Piece 3698160658676859375 57812282710221375 1705756905 3219949410364724625 v} :=
  ⟨1, certify 3698160658676859375 57812282710221375 1705756905 3219949410364724625 1 (by decide +kernel)⟩

private def data125_21 : Record := (3698160658676859375, 1449848241582552000, 3853240553, 3219949410364724625, 0)

private def data125_21_cert : {o : Record // Valid o} :=
  ⟨data125_21, finish data125_21 (join (d := 3698160658676859375) (by decide) data125_21_s0.property data125_21_s1.property) (by decide +kernel)⟩

private def data125_22_s0 : {v : ℕ // Piece 3698160658676859375 981231674626231875 2147483648 3511633285197922500 v} :=
  ⟨1, certify 3698160658676859375 981231674626231875 2147483648 3511633285197922500 1 (by decide +kernel)⟩

private def data125_22_s1 : {v : ℕ // Piece 3698160658676859375 3511633285197922500 1705756905 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 3511633285197922500 1705756905 1682138752218973125 1 (by decide +kernel)⟩

private def data125_22 : Record := (3698160658676859375, 981231674626231875, 3853240553, 1682138752218973125, 0)

private def data125_22_cert : {o : Record // Valid o} :=
  ⟨data125_22, finish data125_22 (join (d := 3698160658676859375) (by decide) data125_22_s0.property data125_22_s1.property) (by decide +kernel)⟩

private def data125_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data125_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 1705756905 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 1705756905 147926426347074375 0 (by decide +kernel)⟩

private def data125_23 : Record := (3698160658676859375, 443779279041223125, 3853240553, 147926426347074375, 0)

private def data125_23_cert : {o : Record // Valid o} :=
  ⟨data125_23, finish data125_23 (join (d := 3698160658676859375) (by decide) data125_23_s0.property data125_23_s1.property) (by decide +kernel)⟩


private def runs125 : List Record := [data125_0, data125_1, data125_2, data125_3, data125_4, data125_5, data125_6, data125_7, data125_8, data125_9, data125_10, data125_11, data125_12, data125_13, data125_14, data125_15, data125_16, data125_17, data125_18, data125_19, data125_20, data125_21, data125_22, data125_23]

private lemma cert125 : ∀ o ∈ runs125, Valid o :=
  valid_cons (o := data125_0) data125_0_cert.property (
    valid_cons (o := data125_1) data125_1_cert.property (
    valid_cons (o := data125_2) data125_2_cert.property (
    valid_cons (o := data125_3) data125_3_cert.property (
    valid_cons (o := data125_4) data125_4_cert.property (
    valid_cons (o := data125_5) data125_5_cert.property (
    valid_cons (o := data125_6) data125_6_cert.property (
    valid_cons (o := data125_7) data125_7_cert.property (
    valid_cons (o := data125_8) data125_8_cert.property (
    valid_cons (o := data125_9) data125_9_cert.property (
    valid_cons (o := data125_10) data125_10_cert.property (
    valid_cons (o := data125_11) data125_11_cert.property (
    valid_cons (o := data125_12) data125_12_cert.property (
    valid_cons (o := data125_13) data125_13_cert.property (
    valid_cons (o := data125_14) data125_14_cert.property (
    valid_cons (o := data125_15) data125_15_cert.property (
    valid_cons (o := data125_16) data125_16_cert.property (
    valid_cons (o := data125_17) data125_17_cert.property (
    valid_cons (o := data125_18) data125_18_cert.property (
    valid_cons (o := data125_19) data125_19_cert.property (
    valid_cons (o := data125_20) data125_20_cert.property (
    valid_cons (o := data125_21) data125_21_cert.property (
    valid_cons (o := data125_22) data125_22_cert.property (
    valid_cons (o := data125_23) data125_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row125 : Covered 125 25 17325 :=
  col25 125 (by decide) runs125 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert125 (by decide +kernel)

private def data138_0_s0 : {v : ℕ // Piece 122529844256906551386796875 1 2147483648 41786255219828807074412281 v} :=
  ⟨1, certify 122529844256906551386796875 1 2147483648 41786255219828807074412281 1 (by decide +kernel)⟩

private def data138_0_s1 : {v : ℕ // Piece 122529844256906551386796875 41786255219828807074412281 2103790905 23645813658994913795721617 v} :=
  ⟨1, certify 122529844256906551386796875 41786255219828807074412281 2103790905 23645813658994913795721617 1 (by decide +kernel)⟩

private def data138_0 : Record := (122529844256906551386796875, 1, 4251274553, 23645813658994913795721617, 0)

private def data138_0_cert : {o : Record // Valid o} :=
  ⟨data138_0, finish data138_0 (join (d := 122529844256906551386796875) (by decide) data138_0_s0.property data138_0_s1.property) (by decide +kernel)⟩

private def data138_1_s0 : {v : ℕ // Piece 122529844256906551386796875 46076413439492757869347367 2147483648 17520844263955290489345377 v} :=
  ⟨0, certify 122529844256906551386796875 46076413439492757869347367 2147483648 17520844263955290489345377 0 (by decide +kernel)⟩

private def data138_1_s1 : {v : ℕ // Piece 122529844256906551386796875 17520844263955290489345377 2103790905 34021378469817228143776189 v} :=
  ⟨1, certify 122529844256906551386796875 17520844263955290489345377 2103790905 34021378469817228143776189 1 (by decide +kernel)⟩

private def data138_1 : Record := (122529844256906551386796875, 46076413439492757869347367, 4251274553, 34021378469817228143776189, 1)

private def data138_1_cert : {o : Record // Valid o} :=
  ⟨data138_1, finish data138_1 (join (d := 122529844256906551386796875) (by decide) data138_1_s0.property data138_1_s1.property) (by decide +kernel)⟩

private def data138_2_s0 : {v : ℕ // Piece 122529844256906551386796875 90439011900618399565836729 2147483648 113662607012775200355421974 v} :=
  ⟨0, certify 122529844256906551386796875 90439011900618399565836729 2147483648 113662607012775200355421974 0 (by decide +kernel)⟩

private def data138_2_s1 : {v : ℕ // Piece 122529844256906551386796875 113662607012775200355421974 2103790905 95116563355678802205995793 v} :=
  ⟨1, certify 122529844256906551386796875 113662607012775200355421974 2103790905 95116563355678802205995793 1 (by decide +kernel)⟩

private def data138_2 : Record := (122529844256906551386796875, 90439011900618399565836729, 4251274553, 95116563355678802205995793, 1)

private def data138_2_cert : {o : Record // Valid o} :=
  ⟨data138_2, finish data138_2 (join (d := 122529844256906551386796875) (by decide) data138_2_s0.property data138_2_s1.property) (by decide +kernel)⟩

private def data138_3_s0 : {v : ℕ // Piece 122529844256906551386796875 58435258176565358279912178 2147483648 112004858906462903730361143 v} :=
  ⟨0, certify 122529844256906551386796875 58435258176565358279912178 2147483648 112004858906462903730361143 0 (by decide +kernel)⟩

private def data138_3_s1 : {v : ℕ // Piece 122529844256906551386796875 112004858906462903730361143 2103790905 19786049967317120472636201 v} :=
  ⟨0, certify 122529844256906551386796875 112004858906462903730361143 2103790905 19786049967317120472636201 0 (by decide +kernel)⟩

private def data138_3 : Record := (122529844256906551386796875, 58435258176565358279912178, 4251274553, 19786049967317120472636201, 0)

private def data138_3_cert : {o : Record // Valid o} :=
  ⟨data138_3, finish data138_3 (join (d := 122529844256906551386796875) (by decide) data138_3_s0.property data138_3_s1.property) (by decide +kernel)⟩

private def data138_4_s0 : {v : ℕ // Piece 122529844256906551386796875 28040839204265820576816240 2147483648 112589199301695474958899690 v} :=
  ⟨1, certify 122529844256906551386796875 28040839204265820576816240 2147483648 112589199301695474958899690 1 (by decide +kernel)⟩

private def data138_4_s1 : {v : ℕ // Piece 122529844256906551386796875 112589199301695474958899690 2103790905 109983179953183288926535080 v} :=
  ⟨1, certify 122529844256906551386796875 112589199301695474958899690 2103790905 109983179953183288926535080 1 (by decide +kernel)⟩

private def data138_4 : Record := (122529844256906551386796875, 28040839204265820576816240, 4251274553, 109983179953183288926535080, 0)

private def data138_4_cert : {o : Record // Valid o} :=
  ⟨data138_4, finish data138_4 (join (d := 122529844256906551386796875) (by decide) data138_4_s0.property data138_4_s1.property) (by decide +kernel)⟩

private def data138_5_s0 : {v : ℕ // Piece 122529844256906551386796875 111345457919566346841335235 2147483648 87800751725375175917567910 v} :=
  ⟨1, certify 122529844256906551386796875 111345457919566346841335235 2147483648 87800751725375175917567910 1 (by decide +kernel)⟩

private def data138_5_s1 : {v : ℕ // Piece 122529844256906551386796875 87800751725375175917567910 2103790905 57770315079526495892571870 v} :=
  ⟨1, certify 122529844256906551386796875 87800751725375175917567910 2103790905 57770315079526495892571870 1 (by decide +kernel)⟩

private def data138_5 : Record := (122529844256906551386796875, 111345457919566346841335235, 4251274553, 57770315079526495892571870, 0)

private def data138_5_cert : {o : Record // Valid o} :=
  ⟨data138_5, finish data138_5 (join (d := 122529844256906551386796875) (by decide) data138_5_s0.property data138_5_s1.property) (by decide +kernel)⟩

private def data138_6_s0 : {v : ℕ // Piece 122529844256906551386796875 54440216370448533080379720 2147483648 21105115989481804958294445 v} :=
  ⟨1, certify 122529844256906551386796875 54440216370448533080379720 2147483648 21105115989481804958294445 1 (by decide +kernel)⟩

private def data138_6_s1 : {v : ℕ // Piece 122529844256906551386796875 21105115989481804958294445 2103790905 119129970054132475212797865 v} :=
  ⟨0, certify 122529844256906551386796875 21105115989481804958294445 2103790905 119129970054132475212797865 0 (by decide +kernel)⟩

private def data138_6 : Record := (122529844256906551386796875, 54440216370448533080379720, 4251274553, 119129970054132475212797865, 1)

private def data138_6_cert : {o : Record // Valid o} :=
  ⟨data138_6, finish data138_6 (join (d := 122529844256906551386796875) (by decide) data138_6_s0.property data138_6_s1.property) (by decide +kernel)⟩

private def data138_7_s0 : {v : ℕ // Piece 122529844256906551386796875 97092560886939267756073290 2147483648 38553602843912281987621365 v} :=
  ⟨1, certify 122529844256906551386796875 97092560886939267756073290 2147483648 38553602843912281987621365 1 (by decide +kernel)⟩

private def data138_7_s1 : {v : ℕ // Piece 122529844256906551386796875 38553602843912281987621365 2103790905 68705519425986486464934930 v} :=
  ⟨0, certify 122529844256906551386796875 38553602843912281987621365 2103790905 68705519425986486464934930 0 (by decide +kernel)⟩

private def data138_7 : Record := (122529844256906551386796875, 97092560886939267756073290, 4251274553, 68705519425986486464934930, 1)

private def data138_7_cert : {o : Record // Valid o} :=
  ⟨data138_7, finish data138_7 (join (d := 122529844256906551386796875) (by decide) data138_7_s0.property data138_7_s1.property) (by decide +kernel)⟩

private def data138_8_s0 : {v : ℕ // Piece 122529844256906551386796875 66731681242783399162435545 2147483648 3731260817042119426740645 v} :=
  ⟨1, certify 122529844256906551386796875 66731681242783399162435545 2147483648 3731260817042119426740645 1 (by decide +kernel)⟩

private def data138_8_s1 : {v : ℕ // Piece 122529844256906551386796875 3731260817042119426740645 2103790905 46141575539086932710051265 v} :=
  ⟨1, certify 122529844256906551386796875 3731260817042119426740645 2103790905 46141575539086932710051265 1 (by decide +kernel)⟩

private def data138_8 : Record := (122529844256906551386796875, 66731681242783399162435545, 4251274553, 46141575539086932710051265, 0)

private def data138_8_cert : {o : Record // Valid o} :=
  ⟨data138_8, finish data138_8 (join (d := 122529844256906551386796875) (by decide) data138_8_s0.property data138_8_s1.property) (by decide +kernel)⟩

private def data138_9_s0 : {v : ℕ // Piece 122529844256906551386796875 67739680708188016996737015 2147483648 62174199697354024371640590 v} :=
  ⟨1, certify 122529844256906551386796875 67739680708188016996737015 2147483648 62174199697354024371640590 1 (by decide +kernel)⟩

private def data138_9_s1 : {v : ℕ // Piece 122529844256906551386796875 62174199697354024371640590 2103790905 745405448586584566428255 v} :=
  ⟨1, certify 122529844256906551386796875 62174199697354024371640590 2103790905 745405448586584566428255 1 (by decide +kernel)⟩

private def data138_9 : Record := (122529844256906551386796875, 67739680708188016996737015, 4251274553, 745405448586584566428255, 0)

private def data138_9_cert : {o : Record // Valid o} :=
  ⟨data138_9, finish data138_9 (join (d := 122529844256906551386796875) (by decide) data138_9_s0.property data138_9_s1.property) (by decide +kernel)⟩

private def data138_10_s0 : {v : ℕ // Piece 122529844256906551386796875 16366563812427439761702705 2147483648 109258274983897673890732605 v} :=
  ⟨0, certify 122529844256906551386796875 16366563812427439761702705 2147483648 109258274983897673890732605 0 (by decide +kernel)⟩

private def data138_10_s1 : {v : ℕ // Piece 122529844256906551386796875 109258274983897673890732605 2103790905 74333982208487815711889610 v} :=
  ⟨0, certify 122529844256906551386796875 109258274983897673890732605 2103790905 74333982208487815711889610 0 (by decide +kernel)⟩

private def data138_10 : Record := (122529844256906551386796875, 16366563812427439761702705, 4251274553, 74333982208487815711889610, 0)

private def data138_10_cert : {o : Record // Valid o} :=
  ⟨data138_10, finish data138_10 (join (d := 122529844256906551386796875) (by decide) data138_10_s0.property data138_10_s1.property) (by decide +kernel)⟩

private def data138_11_s0 : {v : ℕ // Piece 122529844256906551386796875 34338672350528277974229060 2147483648 100918084415800753699913985 v} :=
  ⟨0, certify 122529844256906551386796875 34338672350528277974229060 2147483648 100918084415800753699913985 0 (by decide +kernel)⟩

private def data138_11_s1 : {v : ℕ // Piece 122529844256906551386796875 100918084415800753699913985 2103790905 50133639370108150325496270 v} :=
  ⟨0, certify 122529844256906551386796875 100918084415800753699913985 2103790905 50133639370108150325496270 0 (by decide +kernel)⟩

private def data138_11 : Record := (122529844256906551386796875, 34338672350528277974229060, 4251274553, 50133639370108150325496270, 0)

private def data138_11_cert : {o : Record // Valid o} :=
  ⟨data138_11, finish data138_11 (join (d := 122529844256906551386796875) (by decide) data138_11_s0.property data138_11_s1.property) (by decide +kernel)⟩

private def data138_12_s0 : {v : ℕ // Piece 122529844256906551386796875 84469854542949577976742150 2147483648 5724594791612235734797275 v} :=
  ⟨0, certify 122529844256906551386796875 84469854542949577976742150 2147483648 5724594791612235734797275 0 (by decide +kernel)⟩

private def data138_12_s1 : {v : ℕ // Piece 122529844256906551386796875 5724594791612235734797275 2103790905 80550988610797153484353425 v} :=
  ⟨0, certify 122529844256906551386796875 5724594791612235734797275 2103790905 80550988610797153484353425 0 (by decide +kernel)⟩

private def data138_12 : Record := (122529844256906551386796875, 84469854542949577976742150, 4251274553, 80550988610797153484353425, 0)

private def data138_12_cert : {o : Record // Valid o} :=
  ⟨data138_12, finish data138_12 (join (d := 122529844256906551386796875) (by decide) data138_12_s0.property data138_12_s1.property) (by decide +kernel)⟩

private def data138_13_s0 : {v : ℕ // Piece 122529844256906551386796875 71643377280337313414991375 2147483648 20109574181645558794935750 v} :=
  ⟨1, certify 122529844256906551386796875 71643377280337313414991375 2147483648 20109574181645558794935750 1 (by decide +kernel)⟩

private def data138_13_s1 : {v : ℕ // Piece 122529844256906551386796875 20109574181645558794935750 2103790905 103098264962310467968709625 v} :=
  ⟨0, certify 122529844256906551386796875 20109574181645558794935750 2103790905 103098264962310467968709625 0 (by decide +kernel)⟩

private def data138_13 : Record := (122529844256906551386796875, 71643377280337313414991375, 4251274553, 103098264962310467968709625, 1)

private def data138_13_cert : {o : Record // Valid o} :=
  ⟨data138_13, finish data138_13 (join (d := 122529844256906551386796875) (by decide) data138_13_s0.property data138_13_s1.property) (by decide +kernel)⟩

private def data138_14_s0 : {v : ℕ // Piece 122529844256906551386796875 85561791884151332552166900 2147483648 48084165744034936581386400 v} :=
  ⟨1, certify 122529844256906551386796875 85561791884151332552166900 2147483648 48084165744034936581386400 1 (by decide +kernel)⟩

private def data138_14_s1 : {v : ℕ // Piece 122529844256906551386796875 48084165744034936581386400 2103790905 24863880338863940830939800 v} :=
  ⟨1, certify 122529844256906551386796875 48084165744034936581386400 2103790905 24863880338863940830939800 1 (by decide +kernel)⟩

private def data138_14 : Record := (122529844256906551386796875, 85561791884151332552166900, 4251274553, 24863880338863940830939800, 0)

private def data138_14_cert : {o : Record // Valid o} :=
  ⟨data138_14, finish data138_14 (join (d := 122529844256906551386796875) (by decide) data138_14_s0.property data138_14_s1.property) (by decide +kernel)⟩

private def data138_15_s0 : {v : ℕ // Piece 122529844256906551386796875 60771074158173794626000050 2147483648 25422338767895776066535925 v} :=
  ⟨0, certify 122529844256906551386796875 60771074158173794626000050 2147483648 25422338767895776066535925 0 (by decide +kernel)⟩

private def data138_15_s1 : {v : ℕ // Piece 122529844256906551386796875 25422338767895776066535925 2103790905 41983200935316315790815225 v} :=
  ⟨0, certify 122529844256906551386796875 25422338767895776066535925 2103790905 41983200935316315790815225 0 (by decide +kernel)⟩

private def data138_15 : Record := (122529844256906551386796875, 60771074158173794626000050, 4251274553, 41983200935316315790815225, 0)

private def data138_15_cert : {o : Record // Valid o} :=
  ⟨data138_15, finish data138_15 (join (d := 122529844256906551386796875) (by decide) data138_15_s0.property data138_15_s1.property) (by decide +kernel)⟩

private def data138_16_s0 : {v : ℕ // Piece 122529844256906551386796875 10528995129539276179982865 2147483648 78802748248047171792518190 v} :=
  ⟨1, certify 122529844256906551386796875 10528995129539276179982865 2147483648 78802748248047171792518190 1 (by decide +kernel)⟩

private def data138_16_s1 : {v : ℕ // Piece 122529844256906551386796875 78802748248047171792518190 2103790905 76352986318957036151733330 v} :=
  ⟨1, certify 122529844256906551386796875 78802748248047171792518190 2103790905 76352986318957036151733330 1 (by decide +kernel)⟩

private def data138_16 : Record := (122529844256906551386796875, 10528995129539276179982865, 4251274553, 76352986318957036151733330, 0)

private def data138_16_cert : {o : Record // Valid o} :=
  ⟨data138_16, finish data138_16 (join (d := 122529844256906551386796875) (by decide) data138_16_s0.property data138_16_s1.property) (by decide +kernel)⟩

private def data138_17_s0 : {v : ℕ // Piece 122529844256906551386796875 13489941195429074341551555 2147483648 43614912920547949556959455 v} :=
  ⟨1, certify 122529844256906551386796875 13489941195429074341551555 2147483648 43614912920547949556959455 1 (by decide +kernel)⟩

private def data138_17_s1 : {v : ℕ // Piece 122529844256906551386796875 43614912920547949556959455 2103790905 84328656751526308658542560 v} :=
  ⟨0, certify 122529844256906551386796875 43614912920547949556959455 2103790905 84328656751526308658542560 0 (by decide +kernel)⟩

private def data138_17 : Record := (122529844256906551386796875, 13489941195429074341551555, 4251274553, 84328656751526308658542560, 1)

private def data138_17_cert : {o : Record // Valid o} :=
  ⟨data138_17, finish data138_17 (join (d := 122529844256906551386796875) (by decide) data138_17_s0.property data138_17_s1.property) (by decide +kernel)⟩

private def data138_18_s0 : {v : ℕ // Piece 122529844256906551386796875 11636849829350234628934310 2147483648 57224226928088813739542360 v} :=
  ⟨1, certify 122529844256906551386796875 11636849829350234628934310 2147483648 57224226928088813739542360 1 (by decide +kernel)⟩

private def data138_18_s1 : {v : ℕ // Piece 122529844256906551386796875 57224226928088813739542360 2103790905 105041132622361547059119895 v} :=
  ⟨0, certify 122529844256906551386796875 57224226928088813739542360 2103790905 105041132622361547059119895 0 (by decide +kernel)⟩

private def data138_18 : Record := (122529844256906551386796875, 11636849829350234628934310, 4251274553, 105041132622361547059119895, 1)

private def data138_18_cert : {o : Record // Valid o} :=
  ⟨data138_18, finish data138_18 (join (d := 122529844256906551386796875) (by decide) data138_18_s0.property data138_18_s1.property) (by decide +kernel)⟩

private def data138_19_s0 : {v : ℕ // Piece 122529844256906551386796875 98735919058524691852636795 2147483648 112814236550494761829932520 v} :=
  ⟨1, certify 122529844256906551386796875 98735919058524691852636795 2147483648 112814236550494761829932520 1 (by decide +kernel)⟩

private def data138_19_s1 : {v : ℕ // Piece 122529844256906551386796875 112814236550494761829932520 2103790905 14756835197591531353910015 v} :=
  ⟨0, certify 122529844256906551386796875 112814236550494761829932520 2103790905 14756835197591531353910015 0 (by decide +kernel)⟩

private def data138_19 : Record := (122529844256906551386796875, 98735919058524691852636795, 4251274553, 14756835197591531353910015, 1)

private def data138_19_cert : {o : Record // Valid o} :=
  ⟨data138_19, finish data138_19 (join (d := 122529844256906551386796875) (by decide) data138_19_s0.property data138_19_s1.property) (by decide +kernel)⟩

private def data138_20_s0 : {v : ℕ // Piece 122529844256906551386796875 88408402254755786807121309 2147483648 74537448313502785899442704 v} :=
  ⟨1, certify 122529844256906551386796875 88408402254755786807121309 2147483648 74537448313502785899442704 1 (by decide +kernel)⟩

private def data138_20_s1 : {v : ℕ // Piece 122529844256906551386796875 74537448313502785899442704 2103790905 13314528744522704438574153 v} :=
  ⟨0, certify 122529844256906551386796875 74537448313502785899442704 2103790905 13314528744522704438574153 0 (by decide +kernel)⟩

private def data138_20 : Record := (122529844256906551386796875, 88408402254755786807121309, 4251274553, 13314528744522704438574153, 1)

private def data138_20_cert : {o : Record // Valid o} :=
  ⟨data138_20, finish data138_20 (join (d := 122529844256906551386796875) (by decide) data138_20_s0.property data138_20_s1.property) (by decide +kernel)⟩

private def data138_21_s0 : {v : ℕ // Piece 122529844256906551386796875 52641963289562772707181828 2147483648 117286642813989927321276543 v} :=
  ⟨1, certify 122529844256906551386796875 52641963289562772707181828 2147483648 117286642813989927321276543 1 (by decide +kernel)⟩

private def data138_21_s1 : {v : ℕ // Piece 122529844256906551386796875 117286642813989927321276543 2103790905 78914131995962240341519626 v} :=
  ⟨0, certify 122529844256906551386796875 117286642813989927321276543 2103790905 78914131995962240341519626 0 (by decide +kernel)⟩

private def data138_21 : Record := (122529844256906551386796875, 52641963289562772707181828, 4251274553, 78914131995962240341519626, 1)

private def data138_21_cert : {o : Record // Valid o} :=
  ⟨data138_21, finish data138_21 (join (d := 122529844256906551386796875) (by decide) data138_21_s0.property data138_21_s1.property) (by decide +kernel)⟩

private def data138_22_s0 : {v : ℕ // Piece 122529844256906551386796875 96377637719863156443964011 2147483648 97448461295257563443622216 v} :=
  ⟨1, certify 122529844256906551386796875 96377637719863156443964011 2147483648 97448461295257563443622216 1 (by decide +kernel)⟩

private def data138_22_s1 : {v : ℕ // Piece 122529844256906551386796875 97448461295257563443622216 2103790905 33927622314202563196241412 v} :=
  ⟨0, certify 122529844256906551386796875 97448461295257563443622216 2103790905 33927622314202563196241412 0 (by decide +kernel)⟩

private def data138_22 : Record := (122529844256906551386796875, 96377637719863156443964011, 4251274553, 33927622314202563196241412, 1)

private def data138_22_cert : {o : Record // Valid o} :=
  ⟨data138_22, finish data138_22 (join (d := 122529844256906551386796875) (by decide) data138_22_s0.property data138_22_s1.property) (by decide +kernel)⟩

private def data138_23_s0 : {v : ℕ // Piece 122529844256906551386796875 622623344454409947787377 2147483648 82924143169073995097998812 v} :=
  ⟨0, certify 122529844256906551386796875 622623344454409947787377 2147483648 82924143169073995097998812 0 (by decide +kernel)⟩

private def data138_23_s1 : {v : ℕ // Piece 122529844256906551386796875 82924143169073995097998812 2103790905 106481196392029013912769234 v} :=
  ⟨0, certify 122529844256906551386796875 82924143169073995097998812 2103790905 106481196392029013912769234 0 (by decide +kernel)⟩

private def data138_23 : Record := (122529844256906551386796875, 622623344454409947787377, 4251274553, 106481196392029013912769234, 0)

private def data138_23_cert : {o : Record // Valid o} :=
  ⟨data138_23, finish data138_23 (join (d := 122529844256906551386796875) (by decide) data138_23_s0.property data138_23_s1.property) (by decide +kernel)⟩

private def data138_24_s0 : {v : ℕ // Piece 122529844256906551386796875 85753342694759969544780015 2147483648 12847040384567189020770465 v} :=
  ⟨0, certify 122529844256906551386796875 85753342694759969544780015 2147483648 12847040384567189020770465 0 (by decide +kernel)⟩

private def data138_24_s1 : {v : ℕ // Piece 122529844256906551386796875 12847040384567189020770465 2103790905 121333393554436806365240505 v} :=
  ⟨1, certify 122529844256906551386796875 12847040384567189020770465 2103790905 121333393554436806365240505 1 (by decide +kernel)⟩

private def data138_24 : Record := (122529844256906551386796875, 85753342694759969544780015, 4251274553, 121333393554436806365240505, 1)

private def data138_24_cert : {o : Record // Valid o} :=
  ⟨data138_24, finish data138_24 (join (d := 122529844256906551386796875) (by decide) data138_24_s0.property data138_24_s1.property) (by decide +kernel)⟩

private def data138_25_s0 : {v : ℕ // Piece 122529844256906551386796875 94818171153220582054280625 2147483648 60694377088809290605121250 v} :=
  ⟨1, certify 122529844256906551386796875 94818171153220582054280625 2147483648 60694377088809290605121250 1 (by decide +kernel)⟩

private def data138_25_s1 : {v : ℕ // Piece 122529844256906551386796875 60694377088809290605121250 2103790905 74899911445780497599739375 v} :=
  ⟨1, certify 122529844256906551386796875 60694377088809290605121250 2103790905 74899911445780497599739375 1 (by decide +kernel)⟩

private def data138_25 : Record := (122529844256906551386796875, 94818171153220582054280625, 4251274553, 74899911445780497599739375, 0)

private def data138_25_cert : {o : Record // Valid o} :=
  ⟨data138_25, finish data138_25 (join (d := 122529844256906551386796875) (by decide) data138_25_s0.property data138_25_s1.property) (by decide +kernel)⟩

private def data138_26_s0 : {v : ℕ // Piece 122529844256906551386796875 13950502663546838614443750 2147483648 86522672389177532726662500 v} :=
  ⟨1, certify 122529844256906551386796875 13950502663546838614443750 2147483648 86522672389177532726662500 1 (by decide +kernel)⟩

private def data138_26_s1 : {v : ℕ // Piece 122529844256906551386796875 86522672389177532726662500 2103790905 110205434713491891978356250 v} :=
  ⟨0, certify 122529844256906551386796875 86522672389177532726662500 2103790905 110205434713491891978356250 0 (by decide +kernel)⟩

private def data138_26 : Record := (122529844256906551386796875, 13950502663546838614443750, 4251274553, 110205434713491891978356250, 1)

private def data138_26_cert : {o : Record // Valid o} :=
  ⟨data138_26, finish data138_26 (join (d := 122529844256906551386796875) (by decide) data138_26_s0.property data138_26_s1.property) (by decide +kernel)⟩

private def data138_27_s0 : {v : ℕ // Piece 122529844256906551386796875 117510907454074138332076875 2147483648 115288464364112457446805000 v} :=
  ⟨0, certify 122529844256906551386796875 117510907454074138332076875 2147483648 115288464364112457446805000 0 (by decide +kernel)⟩

private def data138_27_s1 : {v : ℕ // Piece 122529844256906551386796875 115288464364112457446805000 2103790905 49860068005642207574244375 v} :=
  ⟨1, certify 122529844256906551386796875 115288464364112457446805000 2103790905 49860068005642207574244375 1 (by decide +kernel)⟩

private def data138_27 : Record := (122529844256906551386796875, 117510907454074138332076875, 4251274553, 49860068005642207574244375, 1)

private def data138_27_cert : {o : Record // Valid o} :=
  ⟨data138_27, finish data138_27 (join (d := 122529844256906551386796875) (by decide) data138_27_s0.property data138_27_s1.property) (by decide +kernel)⟩

private def data138_28_s0 : {v : ℕ // Piece 122529844256906551386796875 73260412416937287188521875 2147483648 103978980603255899585193750 v} :=
  ⟨1, certify 122529844256906551386796875 73260412416937287188521875 2147483648 103978980603255899585193750 1 (by decide +kernel)⟩

private def data138_28_s1 : {v : ℕ // Piece 122529844256906551386796875 103978980603255899585193750 2103790905 22474614040090283584012500 v} :=
  ⟨0, certify 122529844256906551386796875 103978980603255899585193750 2103790905 22474614040090283584012500 0 (by decide +kernel)⟩

private def data138_28 : Record := (122529844256906551386796875, 73260412416937287188521875, 4251274553, 22474614040090283584012500, 1)

private def data138_28_cert : {o : Record // Valid o} :=
  ⟨data138_28, finish data138_28 (join (d := 122529844256906551386796875) (by decide) data138_28_s0.property data138_28_s1.property) (by decide +kernel)⟩

private def data138_29_s0 : {v : ℕ // Piece 122529844256906551386796875 114624693014525483555390625 2147483648 59288634317858008735546875 v} :=
  ⟨1, certify 122529844256906551386796875 114624693014525483555390625 2147483648 59288634317858008735546875 1 (by decide +kernel)⟩

private def data138_29_s1 : {v : ℕ // Piece 122529844256906551386796875 59288634317858008735546875 2103790905 59288634317858008735546875 v} :=
  ⟨0, certify 122529844256906551386796875 59288634317858008735546875 2103790905 59288634317858008735546875 0 (by decide +kernel)⟩

private def data138_29 : Record := (122529844256906551386796875, 114624693014525483555390625, 4251274553, 59288634317858008735546875, 1)

private def data138_29_cert : {o : Record // Valid o} :=
  ⟨data138_29, finish data138_29 (join (d := 122529844256906551386796875) (by decide) data138_29_s0.property data138_29_s1.property) (by decide +kernel)⟩


private def runs138 : List Record := [data138_0, data138_1, data138_2, data138_3, data138_4, data138_5, data138_6, data138_7, data138_8, data138_9, data138_10, data138_11, data138_12, data138_13, data138_14, data138_15, data138_16, data138_17, data138_18, data138_19, data138_20, data138_21, data138_22, data138_23, data138_24, data138_25, data138_26, data138_27, data138_28, data138_29]

private lemma cert138 : ∀ o ∈ runs138, Valid o :=
  valid_cons (o := data138_0) data138_0_cert.property (
    valid_cons (o := data138_1) data138_1_cert.property (
    valid_cons (o := data138_2) data138_2_cert.property (
    valid_cons (o := data138_3) data138_3_cert.property (
    valid_cons (o := data138_4) data138_4_cert.property (
    valid_cons (o := data138_5) data138_5_cert.property (
    valid_cons (o := data138_6) data138_6_cert.property (
    valid_cons (o := data138_7) data138_7_cert.property (
    valid_cons (o := data138_8) data138_8_cert.property (
    valid_cons (o := data138_9) data138_9_cert.property (
    valid_cons (o := data138_10) data138_10_cert.property (
    valid_cons (o := data138_11) data138_11_cert.property (
    valid_cons (o := data138_12) data138_12_cert.property (
    valid_cons (o := data138_13) data138_13_cert.property (
    valid_cons (o := data138_14) data138_14_cert.property (
    valid_cons (o := data138_15) data138_15_cert.property (
    valid_cons (o := data138_16) data138_16_cert.property (
    valid_cons (o := data138_17) data138_17_cert.property (
    valid_cons (o := data138_18) data138_18_cert.property (
    valid_cons (o := data138_19) data138_19_cert.property (
    valid_cons (o := data138_20) data138_20_cert.property (
    valid_cons (o := data138_21) data138_21_cert.property (
    valid_cons (o := data138_22) data138_22_cert.property (
    valid_cons (o := data138_23) data138_23_cert.property (
    valid_cons (o := data138_24) data138_24_cert.property (
    valid_cons (o := data138_25) data138_25_cert.property (
    valid_cons (o := data138_26) data138_26_cert.property (
    valid_cons (o := data138_27) data138_27_cert.property (
    valid_cons (o := data138_28) data138_28_cert.property (
    valid_cons (o := data138_29) data138_29_cert.property (
    valid_empty))))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row138 : Covered 138 31 638512875 :=
  col31 138 (by decide) runs138 [0, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert138 (by decide +kernel)

private def data160_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data160_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data160_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 629903257 2880954587265066617 v} :=
  ⟨0, certify 3698160658676859375 902143351100857336 629903257 2880954587265066617 0 (by decide +kernel)⟩

private def data160_0 : Record := (3698160658676859375, 1, 4924870553, 2880954587265066617, 1)

private def data160_0_cert : {o : Record // Valid o} :=
  ⟨data160_0, finish data160_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_0_s0.property data160_0_s1.property) data160_0_s2.property) (by decide +kernel)⟩

private def data160_1_s0 : {v : ℕ // Piece 3698160658676859375 2371217592567873782 2147483648 278595468852607367 v} :=
  ⟨1, certify 3698160658676859375 2371217592567873782 2147483648 278595468852607367 1 (by decide +kernel)⟩

private def data160_1_s1 : {v : ℕ // Piece 3698160658676859375 278595468852607367 2147483648 3497488592727733502 v} :=
  ⟨0, certify 3698160658676859375 278595468852607367 2147483648 3497488592727733502 0 (by decide +kernel)⟩

private def data160_1_s2 : {v : ℕ // Piece 3698160658676859375 3497488592727733502 629903257 201488665633282369 v} :=
  ⟨0, certify 3698160658676859375 3497488592727733502 629903257 201488665633282369 0 (by decide +kernel)⟩

private def data160_1 : Record := (3698160658676859375, 2371217592567873782, 4924870553, 201488665633282369, 1)

private def data160_1_cert : {o : Record // Valid o} :=
  ⟨data160_1, finish data160_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_1_s0.property data160_1_s1.property) data160_1_s2.property) (by decide +kernel)⟩

private def data160_2_s0 : {v : ℕ // Piece 3698160658676859375 2944891171649160674 2147483648 1799578700862431144 v} :=
  ⟨1, certify 3698160658676859375 2944891171649160674 2147483648 1799578700862431144 1 (by decide +kernel)⟩

private def data160_2_s1 : {v : ℕ // Piece 3698160658676859375 1799578700862431144 2147483648 1409773800844104464 v} :=
  ⟨0, certify 3698160658676859375 1799578700862431144 2147483648 1409773800844104464 0 (by decide +kernel)⟩

private def data160_2_s2 : {v : ℕ // Piece 3698160658676859375 1409773800844104464 629903257 3479371560660760483 v} :=
  ⟨1, certify 3698160658676859375 1409773800844104464 629903257 3479371560660760483 1 (by decide +kernel)⟩

private def data160_2 : Record := (3698160658676859375, 2944891171649160674, 4924870553, 3479371560660760483, 0)

private def data160_2_cert : {o : Record // Valid o} :=
  ⟨data160_2, finish data160_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_2_s0.property data160_2_s1.property) data160_2_s2.property) (by decide +kernel)⟩

private def data160_3_s0 : {v : ℕ // Piece 3698160658676859375 1536966556530550018 2147483648 1374898541825346058 v} :=
  ⟨0, certify 3698160658676859375 1536966556530550018 2147483648 1374898541825346058 0 (by decide +kernel)⟩

private def data160_3_s1 : {v : ℕ // Piece 3698160658676859375 1374898541825346058 2147483648 557719272584153923 v} :=
  ⟨1, certify 3698160658676859375 1374898541825346058 2147483648 557719272584153923 1 (by decide +kernel)⟩

private def data160_3_s2 : {v : ℕ // Piece 3698160658676859375 557719272584153923 629903257 207061089231799106 v} :=
  ⟨0, certify 3698160658676859375 557719272584153923 629903257 207061089231799106 0 (by decide +kernel)⟩

private def data160_3 : Record := (3698160658676859375, 1536966556530550018, 4924870553, 207061089231799106, 1)

private def data160_3_cert : {o : Record // Valid o} :=
  ⟨data160_3, finish data160_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_3_s0.property data160_3_s1.property) data160_3_s2.property) (by decide +kernel)⟩

private def data160_4_s0 : {v : ℕ // Piece 3698160658676859375 453387923305675221 2147483648 2686258181023179726 v} :=
  ⟨0, certify 3698160658676859375 453387923305675221 2147483648 2686258181023179726 0 (by decide +kernel)⟩

private def data160_4_s1 : {v : ℕ // Piece 3698160658676859375 2686258181023179726 2147483648 2436728419068286881 v} :=
  ⟨0, certify 3698160658676859375 2686258181023179726 2147483648 2436728419068286881 0 (by decide +kernel)⟩

private def data160_4_s2 : {v : ℕ // Piece 3698160658676859375 2436728419068286881 629903257 2363349899789228607 v} :=
  ⟨1, certify 3698160658676859375 2436728419068286881 629903257 2363349899789228607 1 (by decide +kernel)⟩

private def data160_4 : Record := (3698160658676859375, 453387923305675221, 4924870553, 2363349899789228607, 1)

private def data160_4_cert : {o : Record // Valid o} :=
  ⟨data160_4, finish data160_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_4_s0.property data160_4_s1.property) data160_4_s2.property) (by decide +kernel)⟩

private def data160_5_s0 : {v : ℕ // Piece 3698160658676859375 1152880190795382747 2147483648 625007402781909657 v} :=
  ⟨0, certify 3698160658676859375 1152880190795382747 2147483648 625007402781909657 0 (by decide +kernel)⟩

private def data160_5_s1 : {v : ℕ // Piece 3698160658676859375 625007402781909657 2147483648 418391130204735117 v} :=
  ⟨0, certify 3698160658676859375 625007402781909657 2147483648 418391130204735117 0 (by decide +kernel)⟩

private def data160_5_s2 : {v : ℕ // Piece 3698160658676859375 418391130204735117 629903257 179236287402894399 v} :=
  ⟨0, certify 3698160658676859375 418391130204735117 629903257 179236287402894399 0 (by decide +kernel)⟩

private def data160_5 : Record := (3698160658676859375, 1152880190795382747, 4924870553, 179236287402894399, 0)

private def data160_5_cert : {o : Record // Valid o} :=
  ⟨data160_5, finish data160_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_5_s0.property data160_5_s1.property) data160_5_s2.property) (by decide +kernel)⟩

private def data160_6_s0 : {v : ℕ // Piece 3698160658676859375 3161045280506948929 2147483648 398025467634053299 v} :=
  ⟨1, certify 3698160658676859375 3161045280506948929 2147483648 398025467634053299 1 (by decide +kernel)⟩

private def data160_6_s1 : {v : ℕ // Piece 3698160658676859375 398025467634053299 2147483648 3350737038118008769 v} :=
  ⟨1, certify 3698160658676859375 398025467634053299 2147483648 3350737038118008769 1 (by decide +kernel)⟩

private def data160_6_s2 : {v : ℕ // Piece 3698160658676859375 3350737038118008769 629903257 629737625018053193 v} :=
  ⟨1, certify 3698160658676859375 3350737038118008769 629903257 629737625018053193 1 (by decide +kernel)⟩

private def data160_6 : Record := (3698160658676859375, 3161045280506948929, 4924870553, 629737625018053193, 1)

private def data160_6_cert : {o : Record // Valid o} :=
  ⟨data160_6, finish data160_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_6_s0.property data160_6_s1.property) data160_6_s2.property) (by decide +kernel)⟩

private def data160_7_s0 : {v : ℕ // Piece 3698160658676859375 326240783188809428 2147483648 3351906930679800893 v} :=
  ⟨0, certify 3698160658676859375 326240783188809428 2147483648 3351906930679800893 0 (by decide +kernel)⟩

private def data160_7_s1 : {v : ℕ // Piece 3698160658676859375 3351906930679800893 2147483648 853339620511888808 v} :=
  ⟨1, certify 3698160658676859375 3351906930679800893 2147483648 853339620511888808 1 (by decide +kernel)⟩

private def data160_7_s2 : {v : ℕ // Piece 3698160658676859375 853339620511888808 629903257 930080938836586951 v} :=
  ⟨0, certify 3698160658676859375 853339620511888808 629903257 930080938836586951 0 (by decide +kernel)⟩

private def data160_7 : Record := (3698160658676859375, 326240783188809428, 4924870553, 930080938836586951, 1)

private def data160_7_cert : {o : Record // Valid o} :=
  ⟨data160_7, finish data160_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_7_s0.property data160_7_s1.property) data160_7_s2.property) (by decide +kernel)⟩

private def data160_8_s0 : {v : ℕ // Piece 3698160658676859375 1581002722938718481 2147483648 415462487403315161 v} :=
  ⟨1, certify 3698160658676859375 1581002722938718481 2147483648 415462487403315161 1 (by decide +kernel)⟩

private def data160_8_s1 : {v : ℕ // Piece 3698160658676859375 415462487403315161 2147483648 2777958022581329741 v} :=
  ⟨1, certify 3698160658676859375 415462487403315161 2147483648 2777958022581329741 1 (by decide +kernel)⟩

private def data160_8_s2 : {v : ℕ // Piece 3698160658676859375 2777958022581329741 629903257 1872739289383376902 v} :=
  ⟨1, certify 3698160658676859375 2777958022581329741 629903257 1872739289383376902 1 (by decide +kernel)⟩

private def data160_8 : Record := (3698160658676859375, 1581002722938718481, 4924870553, 1872739289383376902, 1)

private def data160_8_cert : {o : Record // Valid o} :=
  ⟨data160_8, finish data160_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_8_s0.property data160_8_s1.property) data160_8_s2.property) (by decide +kernel)⟩

private def data160_9_s0 : {v : ℕ // Piece 3698160658676859375 2094614026809085567 2147483648 1635897138774710827 v} :=
  ⟨1, certify 3698160658676859375 2094614026809085567 2147483648 1635897138774710827 1 (by decide +kernel)⟩

private def data160_9_s1 : {v : ℕ // Piece 3698160658676859375 1635897138774710827 2147483648 3363170952791575762 v} :=
  ⟨1, certify 3698160658676859375 1635897138774710827 2147483648 3363170952791575762 1 (by decide +kernel)⟩

private def data160_9_s2 : {v : ℕ // Piece 3698160658676859375 3363170952791575762 629903257 587064134368810589 v} :=
  ⟨1, certify 3698160658676859375 3363170952791575762 629903257 587064134368810589 1 (by decide +kernel)⟩

private def data160_9 : Record := (3698160658676859375, 2094614026809085567, 4924870553, 587064134368810589, 1)

private def data160_9_cert : {o : Record // Valid o} :=
  ⟨data160_9, finish data160_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_9_s0.property data160_9_s1.property) data160_9_s2.property) (by decide +kernel)⟩

private def data160_10_s0 : {v : ℕ // Piece 3698160658676859375 2700622591052482419 2147483648 2822578586663218989 v} :=
  ⟨1, certify 3698160658676859375 2700622591052482419 2147483648 2822578586663218989 1 (by decide +kernel)⟩

private def data160_10_s1 : {v : ℕ // Piece 3698160658676859375 2822578586663218989 2147483648 547473705901925784 v} :=
  ⟨0, certify 3698160658676859375 2822578586663218989 2147483648 547473705901925784 0 (by decide +kernel)⟩

private def data160_10_s2 : {v : ℕ // Piece 3698160658676859375 547473705901925784 629903257 985143458045728398 v} :=
  ⟨1, certify 3698160658676859375 547473705901925784 629903257 985143458045728398 1 (by decide +kernel)⟩

private def data160_10 : Record := (3698160658676859375, 2700622591052482419, 4924870553, 985143458045728398, 0)

private def data160_10_cert : {o : Record // Valid o} :=
  ⟨data160_10, finish data160_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_10_s0.property data160_10_s1.property) data160_10_s2.property) (by decide +kernel)⟩

private def data160_11_s0 : {v : ℕ // Piece 3698160658676859375 523269560089049358 2147483648 165320176508849973 v} :=
  ⟨0, certify 3698160658676859375 523269560089049358 2147483648 165320176508849973 0 (by decide +kernel)⟩

private def data160_11_s1 : {v : ℕ // Piece 3698160658676859375 165320176508849973 2147483648 1466355229091405913 v} :=
  ⟨1, certify 3698160658676859375 165320176508849973 2147483648 1466355229091405913 1 (by decide +kernel)⟩

private def data160_11_s2 : {v : ℕ // Piece 3698160658676859375 1466355229091405913 629903257 2521257823777331886 v} :=
  ⟨0, certify 3698160658676859375 1466355229091405913 629903257 2521257823777331886 0 (by decide +kernel)⟩

private def data160_11 : Record := (3698160658676859375, 523269560089049358, 4924870553, 2521257823777331886, 1)

private def data160_11_cert : {o : Record // Valid o} :=
  ⟨data160_11, finish data160_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_11_s0.property data160_11_s1.property) data160_11_s2.property) (by decide +kernel)⟩

private def data160_12_s0 : {v : ℕ // Piece 3698160658676859375 3459103896946702471 2147483648 1300442705355336976 v} :=
  ⟨0, certify 3698160658676859375 3459103896946702471 2147483648 1300442705355336976 0 (by decide +kernel)⟩

private def data160_12_s1 : {v : ℕ // Piece 3698160658676859375 1300442705355336976 2147483648 1234425714790161631 v} :=
  ⟨1, certify 3698160658676859375 1300442705355336976 2147483648 1234425714790161631 1 (by decide +kernel)⟩

private def data160_12_s2 : {v : ℕ // Piece 3698160658676859375 1234425714790161631 629903257 2446101461187198107 v} :=
  ⟨0, certify 3698160658676859375 1234425714790161631 629903257 2446101461187198107 0 (by decide +kernel)⟩

private def data160_12 : Record := (3698160658676859375, 3459103896946702471, 4924870553, 2446101461187198107, 1)

private def data160_12_cert : {o : Record // Valid o} :=
  ⟨data160_12, finish data160_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_12_s0.property data160_12_s1.property) data160_12_s2.property) (by decide +kernel)⟩

private def data160_13_s0 : {v : ℕ // Piece 3698160658676859375 1634568089081929997 2147483648 1698421358212890032 v} :=
  ⟨1, certify 3698160658676859375 1634568089081929997 2147483648 1698421358212890032 1 (by decide +kernel)⟩

private def data160_13_s1 : {v : ℕ // Piece 3698160658676859375 1698421358212890032 2147483648 3561421318737376742 v} :=
  ⟨1, certify 3698160658676859375 1698421358212890032 2147483648 3561421318737376742 1 (by decide +kernel)⟩

private def data160_13_s2 : {v : ℕ // Piece 3698160658676859375 3561421318737376742 629903257 1710309913531141399 v} :=
  ⟨0, certify 3698160658676859375 3561421318737376742 629903257 1710309913531141399 0 (by decide +kernel)⟩

private def data160_13 : Record := (3698160658676859375, 1634568089081929997, 4924870553, 1710309913531141399, 0)

private def data160_13_cert : {o : Record // Valid o} :=
  ⟨data160_13, finish data160_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_13_s0.property data160_13_s1.property) data160_13_s2.property) (by decide +kernel)⟩

private def data160_14_s0 : {v : ℕ // Piece 3698160658676859375 3494202083581775054 2147483648 2276397231844350674 v} :=
  ⟨0, certify 3698160658676859375 3494202083581775054 2147483648 2276397231844350674 0 (by decide +kernel)⟩

private def data160_14_s1 : {v : ℕ // Piece 3698160658676859375 2276397231844350674 2147483648 1308044621039836769 v} :=
  ⟨0, certify 3698160658676859375 2276397231844350674 2147483648 1308044621039836769 0 (by decide +kernel)⟩

private def data160_14_s2 : {v : ℕ // Piece 3698160658676859375 1308044621039836769 629903257 1587418375493272318 v} :=
  ⟨0, certify 3698160658676859375 1308044621039836769 629903257 1587418375493272318 0 (by decide +kernel)⟩

private def data160_14 : Record := (3698160658676859375, 3494202083581775054, 4924870553, 1587418375493272318, 0)

private def data160_14_cert : {o : Record // Valid o} :=
  ⟨data160_14, finish data160_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_14_s0.property data160_14_s1.property) data160_14_s2.property) (by decide +kernel)⟩

private def data160_15_s0 : {v : ℕ // Piece 3698160658676859375 182084017880244178 2147483648 3288533772439918768 v} :=
  ⟨0, certify 3698160658676859375 182084017880244178 2147483648 3288533772439918768 0 (by decide +kernel)⟩

private def data160_15_s1 : {v : ℕ // Piece 3698160658676859375 3288533772439918768 2147483648 3039242993233980433 v} :=
  ⟨0, certify 3698160658676859375 3288533772439918768 2147483648 3039242993233980433 0 (by decide +kernel)⟩

private def data160_15_s2 : {v : ℕ // Piece 3698160658676859375 3039242993233980433 629903257 1352363889704296451 v} :=
  ⟨1, certify 3698160658676859375 3039242993233980433 629903257 1352363889704296451 1 (by decide +kernel)⟩

private def data160_15 : Record := (3698160658676859375, 182084017880244178, 4924870553, 1352363889704296451, 1)

private def data160_15_cert : {o : Record // Valid o} :=
  ⟨data160_15, finish data160_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_15_s0.property data160_15_s1.property) data160_15_s2.property) (by decide +kernel)⟩

private def data160_16_s0 : {v : ℕ // Piece 3698160658676859375 3603603785972493726 2147483648 199905581617317756 v} :=
  ⟨0, certify 3698160658676859375 3603603785972493726 2147483648 199905581617317756 0 (by decide +kernel)⟩

private def data160_16_s1 : {v : ℕ // Piece 3698160658676859375 199905581617317756 2147483648 2750610999261152061 v} :=
  ⟨1, certify 3698160658676859375 199905581617317756 2147483648 2750610999261152061 1 (by decide +kernel)⟩

private def data160_16_s2 : {v : ℕ // Piece 3698160658676859375 2750610999261152061 629903257 2258595115734763692 v} :=
  ⟨1, certify 3698160658676859375 2750610999261152061 629903257 2258595115734763692 1 (by decide +kernel)⟩

private def data160_16 : Record := (3698160658676859375, 3603603785972493726, 4924870553, 2258595115734763692, 0)

private def data160_16_cert : {o : Record // Valid o} :=
  ⟨data160_16, finish data160_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_16_s0.property data160_16_s1.property) data160_16_s2.property) (by decide +kernel)⟩

private def data160_17_s0 : {v : ℕ // Piece 3698160658676859375 61172128386830907 2147483648 2523393589690153242 v} :=
  ⟨0, certify 3698160658676859375 61172128386830907 2147483648 2523393589690153242 0 (by decide +kernel)⟩

private def data160_17_s1 : {v : ℕ // Piece 3698160658676859375 2523393589690153242 2147483648 3300145036338546252 v} :=
  ⟨1, certify 3698160658676859375 2523393589690153242 2147483648 3300145036338546252 1 (by decide +kernel)⟩

private def data160_17_s2 : {v : ℕ // Piece 3698160658676859375 3300145036338546252 629903257 1787201554226062869 v} :=
  ⟨1, certify 3698160658676859375 3300145036338546252 629903257 1787201554226062869 1 (by decide +kernel)⟩

private def data160_17 : Record := (3698160658676859375, 61172128386830907, 4924870553, 1787201554226062869, 0)

private def data160_17_cert : {o : Record // Valid o} :=
  ⟨data160_17, finish data160_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_17_s0.property data160_17_s1.property) data160_17_s2.property) (by decide +kernel)⟩

private def data160_18_s0 : {v : ℕ // Piece 3698160658676859375 2600607537272673549 2147483648 1976377174540845894 v} :=
  ⟨1, certify 3698160658676859375 2600607537272673549 2147483648 1976377174540845894 1 (by decide +kernel)⟩

private def data160_18_s1 : {v : ℕ // Piece 3698160658676859375 1976377174540845894 2147483648 1711468270912039839 v} :=
  ⟨1, certify 3698160658676859375 1976377174540845894 2147483648 1711468270912039839 1 (by decide +kernel)⟩

private def data160_18_s2 : {v : ℕ // Piece 3698160658676859375 1711468270912039839 629903257 1150519870843735608 v} :=
  ⟨0, certify 3698160658676859375 1711468270912039839 629903257 1150519870843735608 0 (by decide +kernel)⟩

private def data160_18 : Record := (3698160658676859375, 2600607537272673549, 4924870553, 1150519870843735608, 0)

private def data160_18_cert : {o : Record // Valid o} :=
  ⟨data160_18, finish data160_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_18_s0.property data160_18_s1.property) data160_18_s2.property) (by decide +kernel)⟩

private def data160_19_s0 : {v : ℕ // Piece 3698160658676859375 1695578534364672018 2147483648 1261985618876940558 v} :=
  ⟨0, certify 3698160658676859375 1695578534364672018 2147483648 1261985618876940558 0 (by decide +kernel)⟩

private def data160_19_s1 : {v : ℕ // Piece 3698160658676859375 1261985618876940558 2147483648 2243781453401208423 v} :=
  ⟨0, certify 3698160658676859375 1261985618876940558 2147483648 2243781453401208423 0 (by decide +kernel)⟩

private def data160_19_s2 : {v : ℕ // Piece 3698160658676859375 2243781453401208423 629903257 2815991825716213731 v} :=
  ⟨0, certify 3698160658676859375 2243781453401208423 629903257 2815991825716213731 0 (by decide +kernel)⟩

private def data160_19 : Record := (3698160658676859375, 1695578534364672018, 4924870553, 2815991825716213731, 0)

private def data160_19_cert : {o : Record // Valid o} :=
  ⟨data160_19, finish data160_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_19_s0.property data160_19_s1.property) data160_19_s2.property) (by decide +kernel)⟩

private def data160_20_s0 : {v : ℕ // Piece 3698160658676859375 196053800372871975 2147483648 289544507084865600 v} :=
  ⟨0, certify 3698160658676859375 196053800372871975 2147483648 289544507084865600 0 (by decide +kernel)⟩

private def data160_20_s1 : {v : ℕ // Piece 3698160658676859375 289544507084865600 2147483648 1429906209093324225 v} :=
  ⟨1, certify 3698160658676859375 289544507084865600 2147483648 1429906209093324225 1 (by decide +kernel)⟩

private def data160_20_s2 : {v : ℕ // Piece 3698160658676859375 1429906209093324225 629903257 628763007410280450 v} :=
  ⟨0, certify 3698160658676859375 1429906209093324225 629903257 628763007410280450 0 (by decide +kernel)⟩

private def data160_20 : Record := (3698160658676859375, 196053800372871975, 4924870553, 628763007410280450, 1)

private def data160_20_cert : {o : Record // Valid o} :=
  ⟨data160_20, finish data160_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_20_s0.property data160_20_s1.property) data160_20_s2.property) (by decide +kernel)⟩

private def data160_21_s0 : {v : ℕ // Piece 3698160658676859375 1873748079928911375 2147483648 3098197330159971375 v} :=
  ⟨1, certify 3698160658676859375 1873748079928911375 2147483648 3098197330159971375 1 (by decide +kernel)⟩

private def data160_21_s1 : {v : ℕ // Piece 3698160658676859375 3098197330159971375 2147483648 497544533747706375 v} :=
  ⟨0, certify 3698160658676859375 3098197330159971375 2147483648 497544533747706375 0 (by decide +kernel)⟩

private def data160_21_s2 : {v : ℕ // Piece 3698160658676859375 497544533747706375 629903257 2576791034942662125 v} :=
  ⟨0, certify 3698160658676859375 497544533747706375 629903257 2576791034942662125 0 (by decide +kernel)⟩

private def data160_21 : Record := (3698160658676859375, 1873748079928911375, 4924870553, 2576791034942662125, 1)

private def data160_21_cert : {o : Record // Valid o} :=
  ⟨data160_21, finish data160_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_21_s0.property data160_21_s1.property) data160_21_s2.property) (by decide +kernel)⟩

private def data160_22_s0 : {v : ℕ // Piece 3698160658676859375 2589127613181388125 2147483648 2546895722064828750 v} :=
  ⟨1, certify 3698160658676859375 2589127613181388125 2147483648 2546895722064828750 1 (by decide +kernel)⟩

private def data160_22_s1 : {v : ℕ // Piece 3698160658676859375 2546895722064828750 2147483648 536646207264378750 v} :=
  ⟨1, certify 3698160658676859375 2546895722064828750 2147483648 536646207264378750 1 (by decide +kernel)⟩

private def data160_22_s2 : {v : ℕ // Piece 3698160658676859375 536646207264378750 629903257 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 536646207264378750 629903257 1682138752218973125 0 (by decide +kernel)⟩

private def data160_22 : Record := (3698160658676859375, 2589127613181388125, 4924870553, 1682138752218973125, 0)

private def data160_22_cert : {o : Record // Valid o} :=
  ⟨data160_22, finish data160_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_22_s0.property data160_22_s1.property) data160_22_s2.property) (by decide +kernel)⟩

private def data160_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data160_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data160_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 629903257 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 1183411410776595000 629903257 147926426347074375 0 (by decide +kernel)⟩

private def data160_23 : Record := (3698160658676859375, 443779279041223125, 4924870553, 147926426347074375, 0)

private def data160_23_cert : {o : Record // Valid o} :=
  ⟨data160_23, finish data160_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data160_23_s0.property data160_23_s1.property) data160_23_s2.property) (by decide +kernel)⟩


private def runs160 : List Record := [data160_0, data160_1, data160_2, data160_3, data160_4, data160_5, data160_6, data160_7, data160_8, data160_9, data160_10, data160_11, data160_12, data160_13, data160_14, data160_15, data160_16, data160_17, data160_18, data160_19, data160_20, data160_21, data160_22, data160_23]

private lemma cert160 : ∀ o ∈ runs160, Valid o :=
  valid_cons (o := data160_0) data160_0_cert.property (
    valid_cons (o := data160_1) data160_1_cert.property (
    valid_cons (o := data160_2) data160_2_cert.property (
    valid_cons (o := data160_3) data160_3_cert.property (
    valid_cons (o := data160_4) data160_4_cert.property (
    valid_cons (o := data160_5) data160_5_cert.property (
    valid_cons (o := data160_6) data160_6_cert.property (
    valid_cons (o := data160_7) data160_7_cert.property (
    valid_cons (o := data160_8) data160_8_cert.property (
    valid_cons (o := data160_9) data160_9_cert.property (
    valid_cons (o := data160_10) data160_10_cert.property (
    valid_cons (o := data160_11) data160_11_cert.property (
    valid_cons (o := data160_12) data160_12_cert.property (
    valid_cons (o := data160_13) data160_13_cert.property (
    valid_cons (o := data160_14) data160_14_cert.property (
    valid_cons (o := data160_15) data160_15_cert.property (
    valid_cons (o := data160_16) data160_16_cert.property (
    valid_cons (o := data160_17) data160_17_cert.property (
    valid_cons (o := data160_18) data160_18_cert.property (
    valid_cons (o := data160_19) data160_19_cert.property (
    valid_cons (o := data160_20) data160_20_cert.property (
    valid_cons (o := data160_21) data160_21_cert.property (
    valid_cons (o := data160_22) data160_22_cert.property (
    valid_cons (o := data160_23) data160_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row160 : Covered 160 25 17325 :=
  col25 160 (by decide) runs160 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert160 (by decide +kernel)

private def data170_0_s0 : {v : ℕ // Piece 1298054391195577640625 1 2147483648 586312851967245052906 v} :=
  ⟨0, certify 1298054391195577640625 1 2147483648 586312851967245052906 0 (by decide +kernel)⟩

private def data170_0_s1 : {v : ℕ // Piece 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 v} :=
  ⟨0, certify 1298054391195577640625 586312851967245052906 2147483648 74865356524638044836 0 (by decide +kernel)⟩

private def data170_0_s2 : {v : ℕ // Piece 1298054391195577640625 74865356524638044836 936083257 671381765369654025992 v} :=
  ⟨1, certify 1298054391195577640625 74865356524638044836 936083257 671381765369654025992 1 (by decide +kernel)⟩

private def data170_0 : Record := (1298054391195577640625, 1, 5231050553, 671381765369654025992, 1)

private def data170_0_cert : {o : Record // Valid o} :=
  ⟨data170_0, finish data170_0 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_0_s0.property data170_0_s1.property) data170_0_s2.property) (by decide +kernel)⟩

private def data170_1_s0 : {v : ℕ // Piece 1298054391195577640625 1234731899554640036231 2147483648 127585699135707431036 v} :=
  ⟨0, certify 1298054391195577640625 1234731899554640036231 2147483648 127585699135707431036 0 (by decide +kernel)⟩

private def data170_1_s1 : {v : ℕ // Piece 1298054391195577640625 127585699135707431036 2147483648 708737856420191187491 v} :=
  ⟨0, certify 1298054391195577640625 127585699135707431036 2147483648 708737856420191187491 0 (by decide +kernel)⟩

private def data170_1_s2 : {v : ℕ // Piece 1298054391195577640625 708737856420191187491 936083257 620759865828046419277 v} :=
  ⟨1, certify 1298054391195577640625 708737856420191187491 936083257 620759865828046419277 1 (by decide +kernel)⟩

private def data170_1 : Record := (1298054391195577640625, 1234731899554640036231, 5231050553, 620759865828046419277, 1)

private def data170_1_cert : {o : Record // Valid o} :=
  ⟨data170_1, finish data170_1 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_1_s0.property data170_1_s1.property) data170_1_s2.property) (by decide +kernel)⟩

private def data170_2_s0 : {v : ℕ // Piece 1298054391195577640625 1065330979245592632817 2147483648 674434703278132847452 v} :=
  ⟨1, certify 1298054391195577640625 1065330979245592632817 2147483648 674434703278132847452 1 (by decide +kernel)⟩

private def data170_2_s1 : {v : ℕ // Piece 1298054391195577640625 674434703278132847452 2147483648 732032778349746826762 v} :=
  ⟨0, certify 1298054391195577640625 674434703278132847452 2147483648 732032778349746826762 0 (by decide +kernel)⟩

private def data170_2_s2 : {v : ℕ // Piece 1298054391195577640625 732032778349746826762 936083257 766525246216775538839 v} :=
  ⟨0, certify 1298054391195577640625 732032778349746826762 936083257 766525246216775538839 0 (by decide +kernel)⟩

private def data170_2 : Record := (1298054391195577640625, 1065330979245592632817, 5231050553, 766525246216775538839, 1)

private def data170_2_cert : {o : Record // Valid o} :=
  ⟨data170_2, finish data170_2 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_2_s0.property data170_2_s1.property) data170_2_s2.property) (by decide +kernel)⟩

private def data170_3_s0 : {v : ℕ // Piece 1298054391195577640625 640397296571888145194 2147483648 204174721001350665014 v} :=
  ⟨0, certify 1298054391195577640625 640397296571888145194 2147483648 204174721001350665014 0 (by decide +kernel)⟩

private def data170_3_s1 : {v : ℕ // Piece 1298054391195577640625 204174721001350665014 2147483648 931842228139964621309 v} :=
  ⟨1, certify 1298054391195577640625 204174721001350665014 2147483648 931842228139964621309 1 (by decide +kernel)⟩

private def data170_3_s2 : {v : ℕ // Piece 1298054391195577640625 931842228139964621309 936083257 808274943399497898073 v} :=
  ⟨1, certify 1298054391195577640625 931842228139964621309 936083257 808274943399497898073 1 (by decide +kernel)⟩

private def data170_3 : Record := (1298054391195577640625, 640397296571888145194, 5231050553, 808274943399497898073, 0)

private def data170_3_cert : {o : Record // Valid o} :=
  ⟨data170_3, finish data170_3 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_3_s0.property data170_3_s1.property) data170_3_s2.property) (by decide +kernel)⟩

private def data170_4_s0 : {v : ℕ // Piece 1298054391195577640625 912462646312530593653 2147483648 524703188174417352493 v} :=
  ⟨0, certify 1298054391195577640625 912462646312530593653 2147483648 524703188174417352493 0 (by decide +kernel)⟩

private def data170_4_s1 : {v : ℕ // Piece 1298054391195577640625 524703188174417352493 2147483648 414276103033292900908 v} :=
  ⟨1, certify 1298054391195577640625 524703188174417352493 2147483648 414276103033292900908 1 (by decide +kernel)⟩

private def data170_4_s2 : {v : ℕ // Piece 1298054391195577640625 414276103033292900908 936083257 562656484770781400651 v} :=
  ⟨1, certify 1298054391195577640625 414276103033292900908 936083257 562656484770781400651 1 (by decide +kernel)⟩

private def data170_4 : Record := (1298054391195577640625, 912462646312530593653, 5231050553, 562656484770781400651, 0)

private def data170_4_cert : {o : Record // Valid o} :=
  ⟨data170_4, finish data170_4 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_4_s0.property data170_4_s1.property) data170_4_s2.property) (by decide +kernel)⟩

private def data170_5_s0 : {v : ℕ // Piece 1298054391195577640625 714643290529538461301 2147483648 1115505766202903450081 v} :=
  ⟨1, certify 1298054391195577640625 714643290529538461301 2147483648 1115505766202903450081 1 (by decide +kernel)⟩

private def data170_5_s1 : {v : ℕ // Piece 1298054391195577640625 1115505766202903450081 2147483648 202805807833101547886 v} :=
  ⟨0, certify 1298054391195577640625 1115505766202903450081 2147483648 202805807833101547886 0 (by decide +kernel)⟩

private def data170_5_s2 : {v : ℕ // Piece 1298054391195577640625 202805807833101547886 936083257 858575300958748729342 v} :=
  ⟨1, certify 1298054391195577640625 202805807833101547886 936083257 858575300958748729342 1 (by decide +kernel)⟩

private def data170_5 : Record := (1298054391195577640625, 714643290529538461301, 5231050553, 858575300958748729342, 0)

private def data170_5_cert : {o : Record // Valid o} :=
  ⟨data170_5, finish data170_5 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_5_s0.property data170_5_s1.property) data170_5_s2.property) (by decide +kernel)⟩

private def data170_6_s0 : {v : ℕ // Piece 1298054391195577640625 887342523405464663107 2147483648 880307277241146792067 v} :=
  ⟨0, certify 1298054391195577640625 887342523405464663107 2147483648 880307277241146792067 0 (by decide +kernel)⟩

private def data170_6_s1 : {v : ℕ // Piece 1298054391195577640625 880307277241146792067 2147483648 898287589680422971702 v} :=
  ⟨1, certify 1298054391195577640625 880307277241146792067 2147483648 898287589680422971702 1 (by decide +kernel)⟩

private def data170_6_s2 : {v : ℕ // Piece 1298054391195577640625 898287589680422971702 936083257 1229240264403246508394 v} :=
  ⟨1, certify 1298054391195577640625 898287589680422971702 936083257 1229240264403246508394 1 (by decide +kernel)⟩

private def data170_6 : Record := (1298054391195577640625, 887342523405464663107, 5231050553, 1229240264403246508394, 0)

private def data170_6_cert : {o : Record // Valid o} :=
  ⟨data170_6, finish data170_6 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_6_s0.property data170_6_s1.property) data170_6_s2.property) (by decide +kernel)⟩

private def data170_7_s0 : {v : ℕ // Piece 1298054391195577640625 442897015644680799599 2147483648 1143739479675604600319 v} :=
  ⟨1, certify 1298054391195577640625 442897015644680799599 2147483648 1143739479675604600319 1 (by decide +kernel)⟩

private def data170_7_s1 : {v : ℕ // Piece 1298054391195577640625 1143739479675604600319 2147483648 564286448592645617639 v} :=
  ⟨0, certify 1298054391195577640625 1143739479675604600319 2147483648 564286448592645617639 0 (by decide +kernel)⟩

private def data170_7_s2 : {v : ℕ // Piece 1298054391195577640625 564286448592645617639 936083257 600877721428980739708 v} :=
  ⟨0, certify 1298054391195577640625 564286448592645617639 936083257 600877721428980739708 0 (by decide +kernel)⟩

private def data170_7 : Record := (1298054391195577640625, 442897015644680799599, 5231050553, 600877721428980739708, 1)

private def data170_7_cert : {o : Record // Valid o} :=
  ⟨data170_7, finish data170_7 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_7_s0.property data170_7_s1.property) data170_7_s2.property) (by decide +kernel)⟩

private def data170_8_s0 : {v : ℕ // Piece 1298054391195577640625 53501388573457279003 2147483648 12782424941420073343 v} :=
  ⟨0, certify 1298054391195577640625 53501388573457279003 2147483648 12782424941420073343 0 (by decide +kernel)⟩

private def data170_8_s1 : {v : ℕ // Piece 1298054391195577640625 12782424941420073343 2147483648 393748138803632675383 v} :=
  ⟨0, certify 1298054391195577640625 12782424941420073343 2147483648 393748138803632675383 0 (by decide +kernel)⟩

private def data170_8_s2 : {v : ℕ // Piece 1298054391195577640625 393748138803632675383 936083257 130403898042878658476 v} :=
  ⟨1, certify 1298054391195577640625 393748138803632675383 936083257 130403898042878658476 1 (by decide +kernel)⟩

private def data170_8 : Record := (1298054391195577640625, 53501388573457279003, 5231050553, 130403898042878658476, 1)

private def data170_8_cert : {o : Record // Valid o} :=
  ⟨data170_8, finish data170_8 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_8_s0.property data170_8_s1.property) data170_8_s2.property) (by decide +kernel)⟩

private def data170_9_s0 : {v : ℕ // Piece 1298054391195577640625 1035476519580077993111 2147483648 1168182079348313233691 v} :=
  ⟨1, certify 1298054391195577640625 1035476519580077993111 2147483648 1168182079348313233691 1 (by decide +kernel)⟩

private def data170_9_s1 : {v : ℕ // Piece 1298054391195577640625 1168182079348313233691 2147483648 810117163250224202921 v} :=
  ⟨1, certify 1298054391195577640625 1168182079348313233691 2147483648 810117163250224202921 1 (by decide +kernel)⟩

private def data170_9_s2 : {v : ℕ // Piece 1298054391195577640625 810117163250224202921 936083257 115709479658388394237 v} :=
  ⟨0, certify 1298054391195577640625 810117163250224202921 936083257 115709479658388394237 0 (by decide +kernel)⟩

private def data170_9 : Record := (1298054391195577640625, 1035476519580077993111, 5231050553, 115709479658388394237, 0)

private def data170_9_cert : {o : Record // Valid o} :=
  ⟨data170_9, finish data170_9 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_9_s0.property data170_9_s1.property) data170_9_s2.property) (by decide +kernel)⟩

private def data170_10_s0 : {v : ℕ // Piece 1298054391195577640625 73271101574988028027 2147483648 237524887221584108962 v} :=
  ⟨0, certify 1298054391195577640625 73271101574988028027 2147483648 237524887221584108962 0 (by decide +kernel)⟩

private def data170_10_s1 : {v : ℕ // Piece 1298054391195577640625 237524887221584108962 2147483648 849100096668932993572 v} :=
  ⟨0, certify 1298054391195577640625 237524887221584108962 2147483648 849100096668932993572 0 (by decide +kernel)⟩

private def data170_10_s2 : {v : ℕ // Piece 1298054391195577640625 849100096668932993572 936083257 1120489974799985790284 v} :=
  ⟨0, certify 1298054391195577640625 849100096668932993572 936083257 1120489974799985790284 0 (by decide +kernel)⟩

private def data170_10 : Record := (1298054391195577640625, 73271101574988028027, 5231050553, 1120489974799985790284, 0)

private def data170_10_cert : {o : Record // Valid o} :=
  ⟨data170_10, finish data170_10 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_10_s0.property data170_10_s1.property) data170_10_s2.property) (by decide +kernel)⟩

private def data170_11_s0 : {v : ℕ // Piece 1298054391195577640625 1253352855089528214539 2147483648 982609559248843759709 v} :=
  ⟨1, certify 1298054391195577640625 1253352855089528214539 2147483648 982609559248843759709 1 (by decide +kernel)⟩

private def data170_11_s1 : {v : ℕ // Piece 1298054391195577640625 982609559248843759709 2147483648 626586494541927539354 v} :=
  ⟨0, certify 1298054391195577640625 982609559248843759709 2147483648 626586494541927539354 0 (by decide +kernel)⟩

private def data170_11_s2 : {v : ℕ // Piece 1298054391195577640625 626586494541927539354 936083257 748477107048221782063 v} :=
  ⟨1, certify 1298054391195577640625 626586494541927539354 936083257 748477107048221782063 1 (by decide +kernel)⟩

private def data170_11 : Record := (1298054391195577640625, 1253352855089528214539, 5231050553, 748477107048221782063, 0)

private def data170_11_cert : {o : Record // Valid o} :=
  ⟨data170_11, finish data170_11 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_11_s0.property data170_11_s1.property) data170_11_s2.property) (by decide +kernel)⟩

private def data170_12_s0 : {v : ℕ // Piece 1298054391195577640625 37735650630380113813 2147483648 106980716588195343703 v} :=
  ⟨0, certify 1298054391195577640625 37735650630380113813 2147483648 106980716588195343703 0 (by decide +kernel)⟩

private def data170_12_s1 : {v : ℕ // Piece 1298054391195577640625 106980716588195343703 2147483648 798859474969913997793 v} :=
  ⟨1, certify 1298054391195577640625 106980716588195343703 2147483648 798859474969913997793 1 (by decide +kernel)⟩

private def data170_12_s2 : {v : ℕ // Piece 1298054391195577640625 798859474969913997793 936083257 901792530106343133746 v} :=
  ⟨0, certify 1298054391195577640625 798859474969913997793 936083257 901792530106343133746 0 (by decide +kernel)⟩

private def data170_12 : Record := (1298054391195577640625, 37735650630380113813, 5231050553, 901792530106343133746, 1)

private def data170_12_cert : {o : Record // Valid o} :=
  ⟨data170_12, finish data170_12 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_12_s0.property data170_12_s1.property) data170_12_s2.property) (by decide +kernel)⟩

private def data170_13_s0 : {v : ℕ // Piece 1298054391195577640625 552567382435632417926 2147483648 418530514745937886706 v} :=
  ⟨0, certify 1298054391195577640625 552567382435632417926 2147483648 418530514745937886706 0 (by decide +kernel)⟩

private def data170_13_s1 : {v : ℕ // Piece 1298054391195577640625 418530514745937886706 2147483648 1022622530953426911386 v} :=
  ⟨0, certify 1298054391195577640625 418530514745937886706 2147483648 1022622530953426911386 0 (by decide +kernel)⟩

private def data170_13_s2 : {v : ℕ // Piece 1298054391195577640625 1022622530953426911386 936083257 1131272189153419341967 v} :=
  ⟨1, certify 1298054391195577640625 1022622530953426911386 936083257 1131272189153419341967 1 (by decide +kernel)⟩

private def data170_13 : Record := (1298054391195577640625, 552567382435632417926, 5231050553, 1131272189153419341967, 1)

private def data170_13_cert : {o : Record // Valid o} :=
  ⟨data170_13, finish data170_13 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_13_s0.property data170_13_s1.property) data170_13_s2.property) (by decide +kernel)⟩

private def data170_14_s0 : {v : ℕ // Piece 1298054391195577640625 1212948827957748123232 2147483648 714703156984498180942 v} :=
  ⟨0, certify 1298054391195577640625 1212948827957748123232 2147483648 714703156984498180942 0 (by decide +kernel)⟩

private def data170_14_s1 : {v : ℕ // Piece 1298054391195577640625 714703156984498180942 2147483648 120053006765545761202 v} :=
  ⟨0, certify 1298054391195577640625 714703156984498180942 2147483648 120053006765545761202 0 (by decide +kernel)⟩

private def data170_14_s2 : {v : ℕ // Piece 1298054391195577640625 120053006765545761202 936083257 1040626104807738389894 v} :=
  ⟨0, certify 1298054391195577640625 120053006765545761202 936083257 1040626104807738389894 0 (by decide +kernel)⟩

private def data170_14 : Record := (1298054391195577640625, 1212948827957748123232, 5231050553, 1040626104807738389894, 0)

private def data170_14_cert : {o : Record // Valid o} :=
  ⟨data170_14, finish data170_14 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_14_s0.property data170_14_s1.property) data170_14_s2.property) (by decide +kernel)⟩

private def data170_15_s0 : {v : ℕ // Piece 1298054391195577640625 220182485428070601974 2147483648 490942492290229708319 v} :=
  ⟨0, certify 1298054391195577640625 220182485428070601974 2147483648 490942492290229708319 0 (by decide +kernel)⟩

private def data170_15_s1 : {v : ℕ // Piece 1298054391195577640625 490942492290229708319 2147483648 1259418108054546684389 v} :=
  ⟨1, certify 1298054391195577640625 490942492290229708319 2147483648 1259418108054546684389 1 (by decide +kernel)⟩

private def data170_15_s2 : {v : ℕ // Piece 1298054391195577640625 1259418108054546684389 936083257 279201143955460008208 v} :=
  ⟨0, certify 1298054391195577640625 1259418108054546684389 936083257 279201143955460008208 0 (by decide +kernel)⟩

private def data170_15 : Record := (1298054391195577640625, 220182485428070601974, 5231050553, 279201143955460008208, 1)

private def data170_15_cert : {o : Record // Valid o} :=
  ⟨data170_15, finish data170_15 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_15_s0.property data170_15_s1.property) data170_15_s2.property) (by decide +kernel)⟩

private def data170_16_s0 : {v : ℕ // Piece 1298054391195577640625 653160881286148266373 2147483648 161585265112684136188 v} :=
  ⟨1, certify 1298054391195577640625 653160881286148266373 2147483648 161585265112684136188 1 (by decide +kernel)⟩

private def data170_16_s1 : {v : ℕ // Piece 1298054391195577640625 161585265112684136188 2147483648 346480847294806381078 v} :=
  ⟨0, certify 1298054391195577640625 161585265112684136188 2147483648 346480847294806381078 0 (by decide +kernel)⟩

private def data170_16_s2 : {v : ℕ // Piece 1298054391195577640625 346480847294806381078 936083257 596624454633401504516 v} :=
  ⟨1, certify 1298054391195577640625 346480847294806381078 936083257 596624454633401504516 1 (by decide +kernel)⟩

private def data170_16 : Record := (1298054391195577640625, 653160881286148266373, 5231050553, 596624454633401504516, 0)

private def data170_16_cert : {o : Record // Valid o} :=
  ⟨data170_16, finish data170_16 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_16_s0.property data170_16_s1.property) data170_16_s2.property) (by decide +kernel)⟩

private def data170_17_s0 : {v : ℕ // Piece 1298054391195577640625 1044007473321366469706 2147483648 104606003100553546886 v} :=
  ⟨1, certify 1298054391195577640625 1044007473321366469706 2147483648 104606003100553546886 1 (by decide +kernel)⟩

private def data170_17_s1 : {v : ℕ // Piece 1298054391195577640625 104606003100553546886 2147483648 611255133950734800716 v} :=
  ⟨0, certify 1298054391195577640625 104606003100553546886 2147483648 611255133950734800716 0 (by decide +kernel)⟩

private def data170_17_s2 : {v : ℕ // Piece 1298054391195577640625 611255133950734800716 936083257 932945095254729770227 v} :=
  ⟨0, certify 1298054391195577640625 611255133950734800716 936083257 932945095254729770227 0 (by decide +kernel)⟩

private def data170_17 : Record := (1298054391195577640625, 1044007473321366469706, 5231050553, 932945095254729770227, 1)

private def data170_17_cert : {o : Record // Valid o} :=
  ⟨data170_17, finish data170_17 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_17_s0.property data170_17_s1.property) data170_17_s2.property) (by decide +kernel)⟩

private def data170_18_s0 : {v : ℕ // Piece 1298054391195577640625 921481939201682853567 2147483648 938807297830416550077 v} :=
  ⟨1, certify 1298054391195577640625 921481939201682853567 2147483648 938807297830416550077 1 (by decide +kernel)⟩

private def data170_18_s1 : {v : ℕ // Piece 1298054391195577640625 938807297830416550077 2147483648 700867246623472201887 v} :=
  ⟨1, certify 1298054391195577640625 938807297830416550077 2147483648 700867246623472201887 1 (by decide +kernel)⟩

private def data170_18_s2 : {v : ℕ // Piece 1298054391195577640625 700867246623472201887 936083257 491024317414749116589 v} :=
  ⟨1, certify 1298054391195577640625 700867246623472201887 936083257 491024317414749116589 1 (by decide +kernel)⟩

private def data170_18 : Record := (1298054391195577640625, 921481939201682853567, 5231050553, 491024317414749116589, 1)

private def data170_18_cert : {o : Record // Valid o} :=
  ⟨data170_18, finish data170_18 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_18_s0.property data170_18_s1.property) data170_18_s2.property) (by decide +kernel)⟩

private def data170_19_s0 : {v : ℕ // Piece 1298054391195577640625 841884314375368426194 2147483648 873773728469891204139 v} :=
  ⟨1, certify 1298054391195577640625 841884314375368426194 2147483648 873773728469891204139 1 (by decide +kernel)⟩

private def data170_19_s1 : {v : ℕ // Piece 1298054391195577640625 873773728469891204139 2147483648 89056744598247302934 v} :=
  ⟨0, certify 1298054391195577640625 873773728469891204139 2147483648 89056744598247302934 0 (by decide +kernel)⟩

private def data170_19_s2 : {v : ℕ // Piece 1298054391195577640625 89056744598247302934 936083257 730331682393656290698 v} :=
  ⟨1, certify 1298054391195577640625 89056744598247302934 936083257 730331682393656290698 1 (by decide +kernel)⟩

private def data170_19 : Record := (1298054391195577640625, 841884314375368426194, 5231050553, 730331682393656290698, 0)

private def data170_19_cert : {o : Record // Valid o} :=
  ⟨data170_19, finish data170_19 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_19_s0.property data170_19_s1.property) data170_19_s2.property) (by decide +kernel)⟩

private def data170_20_s0 : {v : ℕ // Piece 1298054391195577640625 442249589669130352782 2147483648 827604509283647971992 v} :=
  ⟨0, certify 1298054391195577640625 442249589669130352782 2147483648 827604509283647971992 0 (by decide +kernel)⟩

private def data170_20_s1 : {v : ℕ // Piece 1298054391195577640625 827604509283647971992 2147483648 665383691830903005627 v} :=
  ⟨1, certify 1298054391195577640625 827604509283647971992 2147483648 665383691830903005627 1 (by decide +kernel)⟩

private def data170_20_s2 : {v : ℕ // Piece 1298054391195577640625 665383691830903005627 936083257 1196974436641324650369 v} :=
  ⟨1, certify 1298054391195577640625 665383691830903005627 936083257 1196974436641324650369 1 (by decide +kernel)⟩

private def data170_20 : Record := (1298054391195577640625, 442249589669130352782, 5231050553, 1196974436641324650369, 0)

private def data170_20_cert : {o : Record // Valid o} :=
  ⟨data170_20, finish data170_20 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_20_s0.property data170_20_s1.property) data170_20_s2.property) (by decide +kernel)⟩

private def data170_21_s0 : {v : ℕ // Piece 1298054391195577640625 340213171073661267975 2147483648 1233432363058202625975 v} :=
  ⟨1, certify 1298054391195577640625 340213171073661267975 2147483648 1233432363058202625975 1 (by decide +kernel)⟩

private def data170_21_s1 : {v : ℕ // Piece 1298054391195577640625 1233432363058202625975 2147483648 1112470792665864958350 v} :=
  ⟨1, certify 1298054391195577640625 1233432363058202625975 2147483648 1112470792665864958350 1 (by decide +kernel)⟩

private def data170_21_s2 : {v : ℕ // Piece 1298054391195577640625 1112470792665864958350 936083257 1112401435306695799950 v} :=
  ⟨0, certify 1298054391195577640625 1112470792665864958350 936083257 1112401435306695799950 0 (by decide +kernel)⟩

private def data170_21 : Record := (1298054391195577640625, 340213171073661267975, 5231050553, 1112401435306695799950, 0)

private def data170_21_cert : {o : Record // Valid o} :=
  ⟨data170_21, finish data170_21 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_21_s0.property data170_21_s1.property) data170_21_s2.property) (by decide +kernel)⟩

private def data170_22_s0 : {v : ℕ // Piece 1298054391195577640625 456825886189459566750 2147483648 978528034312647616125 v} :=
  ⟨1, certify 1298054391195577640625 456825886189459566750 2147483648 978528034312647616125 1 (by decide +kernel)⟩

private def data170_22_s1 : {v : ℕ // Piece 1298054391195577640625 978528034312647616125 2147483648 1184575269153572787375 v} :=
  ⟨1, certify 1298054391195577640625 978528034312647616125 2147483648 1184575269153572787375 1 (by decide +kernel)⟩

private def data170_22_s2 : {v : ℕ // Piece 1298054391195577640625 1184575269153572787375 936083257 834255921784751231625 v} :=
  ⟨1, certify 1298054391195577640625 1184575269153572787375 936083257 834255921784751231625 1 (by decide +kernel)⟩

private def data170_22 : Record := (1298054391195577640625, 456825886189459566750, 5231050553, 834255921784751231625, 1)

private def data170_22_cert : {o : Record // Valid o} :=
  ⟨data170_22, finish data170_22 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_22_s0.property data170_22_s1.property) data170_22_s2.property) (by decide +kernel)⟩

private def data170_23_s0 : {v : ℕ // Piece 1298054391195577640625 27403492299767010000 2147483648 1218927778585796356875 v} :=
  ⟨0, certify 1298054391195577640625 27403492299767010000 2147483648 1218927778585796356875 0 (by decide +kernel)⟩

private def data170_23_s1 : {v : ℕ // Piece 1298054391195577640625 1218927778585796356875 2147483648 893689326037045203750 v} :=
  ⟨0, certify 1298054391195577640625 1218927778585796356875 2147483648 893689326037045203750 0 (by decide +kernel)⟩

private def data170_23_s2 : {v : ℕ // Piece 1298054391195577640625 893689326037045203750 936083257 1151925327488907326250 v} :=
  ⟨1, certify 1298054391195577640625 893689326037045203750 936083257 1151925327488907326250 1 (by decide +kernel)⟩

private def data170_23 : Record := (1298054391195577640625, 27403492299767010000, 5231050553, 1151925327488907326250, 1)

private def data170_23_cert : {o : Record // Valid o} :=
  ⟨data170_23, finish data170_23 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_23_s0.property data170_23_s1.property) data170_23_s2.property) (by decide +kernel)⟩

private def data170_24_s0 : {v : ℕ // Piece 1298054391195577640625 560660172958928542500 2147483648 42672550798757880000 v} :=
  ⟨0, certify 1298054391195577640625 560660172958928542500 2147483648 42672550798757880000 0 (by decide +kernel)⟩

private def data170_24_s1 : {v : ℕ // Piece 1298054391195577640625 42672550798757880000 2147483648 334451876614917311250 v} :=
  ⟨0, certify 1298054391195577640625 42672550798757880000 2147483648 334451876614917311250 0 (by decide +kernel)⟩

private def data170_24_s2 : {v : ℕ // Piece 1298054391195577640625 334451876614917311250 936083257 645764822816085472500 v} :=
  ⟨0, certify 1298054391195577640625 334451876614917311250 936083257 645764822816085472500 0 (by decide +kernel)⟩

private def data170_24 : Record := (1298054391195577640625, 560660172958928542500, 5231050553, 645764822816085472500, 0)

private def data170_24_cert : {o : Record // Valid o} :=
  ⟨data170_24, finish data170_24 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_24_s0.property data170_24_s1.property) data170_24_s2.property) (by decide +kernel)⟩

private def data170_25_s0 : {v : ℕ // Piece 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 v} :=
  ⟨1, certify 1298054391195577640625 1249978302632778468750 2147483648 1105750036944380953125 1 (by decide +kernel)⟩

private def data170_25_s1 : {v : ℕ // Piece 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 v} :=
  ⟨1, certify 1298054391195577640625 1105750036944380953125 2147483648 528836974190790890625 1 (by decide +kernel)⟩

private def data170_25_s2 : {v : ℕ // Piece 1298054391195577640625 528836974190790890625 936083257 192304354251196687500 v} :=
  ⟨0, certify 1298054391195577640625 528836974190790890625 936083257 192304354251196687500 0 (by decide +kernel)⟩

private def data170_25 : Record := (1298054391195577640625, 1249978302632778468750, 5231050553, 192304354251196687500, 0)

private def data170_25_cert : {o : Record // Valid o} :=
  ⟨data170_25, finish data170_25 (join (d := 1298054391195577640625) (by decide) (join (d := 1298054391195577640625) (by decide) data170_25_s0.property data170_25_s1.property) data170_25_s2.property) (by decide +kernel)⟩


private def runs170 : List Record := [data170_0, data170_1, data170_2, data170_3, data170_4, data170_5, data170_6, data170_7, data170_8, data170_9, data170_10, data170_11, data170_12, data170_13, data170_14, data170_15, data170_16, data170_17, data170_18, data170_19, data170_20, data170_21, data170_22, data170_23, data170_24, data170_25]

private lemma cert170 : ∀ o ∈ runs170, Valid o :=
  valid_cons (o := data170_0) data170_0_cert.property (
    valid_cons (o := data170_1) data170_1_cert.property (
    valid_cons (o := data170_2) data170_2_cert.property (
    valid_cons (o := data170_3) data170_3_cert.property (
    valid_cons (o := data170_4) data170_4_cert.property (
    valid_cons (o := data170_5) data170_5_cert.property (
    valid_cons (o := data170_6) data170_6_cert.property (
    valid_cons (o := data170_7) data170_7_cert.property (
    valid_cons (o := data170_8) data170_8_cert.property (
    valid_cons (o := data170_9) data170_9_cert.property (
    valid_cons (o := data170_10) data170_10_cert.property (
    valid_cons (o := data170_11) data170_11_cert.property (
    valid_cons (o := data170_12) data170_12_cert.property (
    valid_cons (o := data170_13) data170_13_cert.property (
    valid_cons (o := data170_14) data170_14_cert.property (
    valid_cons (o := data170_15) data170_15_cert.property (
    valid_cons (o := data170_16) data170_16_cert.property (
    valid_cons (o := data170_17) data170_17_cert.property (
    valid_cons (o := data170_18) data170_18_cert.property (
    valid_cons (o := data170_19) data170_19_cert.property (
    valid_cons (o := data170_20) data170_20_cert.property (
    valid_cons (o := data170_21) data170_21_cert.property (
    valid_cons (o := data170_22) data170_22_cert.property (
    valid_cons (o := data170_23) data170_23_cert.property (
    valid_cons (o := data170_24) data170_24_cert.property (
    valid_cons (o := data170_25) data170_25_cert.property (
    valid_empty))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row170 : Covered 170 27 6081075 :=
  col27 170 (by decide) runs170 [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert170 (by decide +kernel)

private def data187_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data187_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data187_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 1456589257 2600136605684680367 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 1456589257 2600136605684680367 1 (by decide +kernel)⟩

private def data187_0 : Record := (3698160658676859375, 1, 5751556553, 2600136605684680367, 0)

private def data187_0_cert : {o : Record // Valid o} :=
  ⟨data187_0, finish data187_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_0_s0.property data187_0_s1.property) data187_0_s2.property) (by decide +kernel)⟩

private def data187_1_s0 : {v : ℕ // Piece 3698160658676859375 2911888263231121907 2147483648 572026036756205492 v} :=
  ⟨0, certify 3698160658676859375 2911888263231121907 2147483648 572026036756205492 0 (by decide +kernel)⟩

private def data187_1_s1 : {v : ℕ // Piece 3698160658676859375 572026036756205492 2147483648 3205394457812025377 v} :=
  ⟨1, certify 3698160658676859375 572026036756205492 2147483648 3205394457812025377 1 (by decide +kernel)⟩

private def data187_1_s2 : {v : ℕ // Piece 3698160658676859375 3205394457812025377 1456589257 1193957213265093619 v} :=
  ⟨1, certify 3698160658676859375 3205394457812025377 1456589257 1193957213265093619 1 (by decide +kernel)⟩

private def data187_1 : Record := (3698160658676859375, 2911888263231121907, 5751556553, 1193957213265093619, 0)

private def data187_1_cert : {o : Record // Valid o} :=
  ⟨data187_1, finish data187_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_1_s0.property data187_1_s1.property) data187_1_s2.property) (by decide +kernel)⟩

private def data187_2_s0 : {v : ℕ // Piece 3698160658676859375 1566444071702368799 2147483648 1046331658062929894 v} :=
  ⟨1, certify 3698160658676859375 1566444071702368799 2147483648 1046331658062929894 1 (by decide +kernel)⟩

private def data187_2_s1 : {v : ℕ // Piece 3698160658676859375 1046331658062929894 2147483648 400516313801925089 v} :=
  ⟨0, certify 3698160658676859375 1046331658062929894 2147483648 400516313801925089 0 (by decide +kernel)⟩

private def data187_2_s2 : {v : ℕ // Piece 3698160658676859375 400516313801925089 1456589257 2216943549475169233 v} :=
  ⟨1, certify 3698160658676859375 400516313801925089 1456589257 2216943549475169233 1 (by decide +kernel)⟩

private def data187_2 : Record := (3698160658676859375, 1566444071702368799, 5751556553, 2216943549475169233, 0)

private def data187_2_cert : {o : Record // Valid o} :=
  ⟨data187_2, finish data187_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_2_s0.property data187_2_s1.property) data187_2_s2.property) (by decide +kernel)⟩

private def data187_3_s0 : {v : ℕ // Piece 3698160658676859375 1142802352164743143 2147483648 3052623103997754808 v} :=
  ⟨1, certify 3698160658676859375 1142802352164743143 2147483648 3052623103997754808 1 (by decide +kernel)⟩

private def data187_3_s1 : {v : ℕ // Piece 3698160658676859375 3052623103997754808 2147483648 907781188349590798 v} :=
  ⟨1, certify 3698160658676859375 3052623103997754808 2147483648 907781188349590798 1 (by decide +kernel)⟩

private def data187_3_s2 : {v : ℕ // Piece 3698160658676859375 907781188349590798 1456589257 2740938034271239106 v} :=
  ⟨0, certify 3698160658676859375 907781188349590798 1456589257 2740938034271239106 0 (by decide +kernel)⟩

private def data187_3 : Record := (3698160658676859375, 1142802352164743143, 5751556553, 2740938034271239106, 0)

private def data187_3_cert : {o : Record // Valid o} :=
  ⟨data187_3, finish data187_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_3_s0.property data187_3_s1.property) data187_3_s2.property) (by decide +kernel)⟩

private def data187_4_s0 : {v : ℕ // Piece 3698160658676859375 2335336151440024596 2147483648 3382539767713869726 v} :=
  ⟨0, certify 3698160658676859375 2335336151440024596 2147483648 3382539767713869726 0 (by decide +kernel)⟩

private def data187_4_s1 : {v : ℕ // Piece 3698160658676859375 3382539767713869726 2147483648 1886786244551551881 v} :=
  ⟨1, certify 3698160658676859375 3382539767713869726 2147483648 1886786244551551881 1 (by decide +kernel)⟩

private def data187_4_s2 : {v : ℕ // Piece 3698160658676859375 1886786244551551881 1456589257 2787249738135587982 v} :=
  ⟨0, certify 3698160658676859375 1886786244551551881 1456589257 2787249738135587982 0 (by decide +kernel)⟩

private def data187_4 : Record := (3698160658676859375, 2335336151440024596, 5751556553, 2787249738135587982, 1)

private def data187_4_cert : {o : Record // Valid o} :=
  ⟨data187_4, finish data187_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_4_s0.property data187_4_s1.property) data187_4_s2.property) (by decide +kernel)⟩

private def data187_5_s0 : {v : ℕ // Piece 3698160658676859375 597425230203601497 2147483648 84169677995175282 v} :=
  ⟨1, certify 3698160658676859375 597425230203601497 2147483648 84169677995175282 1 (by decide +kernel)⟩

private def data187_5_s1 : {v : ℕ // Piece 3698160658676859375 84169677995175282 2147483648 3297986583798969492 v} :=
  ⟨1, certify 3698160658676859375 84169677995175282 2147483648 3297986583798969492 1 (by decide +kernel)⟩

private def data187_5_s2 : {v : ℕ // Piece 3698160658676859375 3297986583798969492 1456589257 750227281478896899 v} :=
  ⟨1, certify 3698160658676859375 3297986583798969492 1456589257 750227281478896899 1 (by decide +kernel)⟩

private def data187_5 : Record := (3698160658676859375, 597425230203601497, 5751556553, 750227281478896899, 1)

private def data187_5_cert : {o : Record // Valid o} :=
  ⟨data187_5, finish data187_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_5_s0.property data187_5_s1.property) data187_5_s2.property) (by decide +kernel)⟩

private def data187_6_s0 : {v : ℕ // Piece 3698160658676859375 200512104083626429 2147483648 2232363270574821424 v} :=
  ⟨1, certify 3698160658676859375 200512104083626429 2147483648 2232363270574821424 1 (by decide +kernel)⟩

private def data187_6_s1 : {v : ℕ // Piece 3698160658676859375 2232363270574821424 2147483648 2310073375860414394 v} :=
  ⟨1, certify 3698160658676859375 2232363270574821424 2147483648 2310073375860414394 1 (by decide +kernel)⟩

private def data187_6_s2 : {v : ℕ // Piece 3698160658676859375 2310073375860414394 1456589257 3213146117671166318 v} :=
  ⟨0, certify 3698160658676859375 2310073375860414394 1456589257 3213146117671166318 0 (by decide +kernel)⟩

private def data187_6 : Record := (3698160658676859375, 200512104083626429, 5751556553, 3213146117671166318, 0)

private def data187_6_cert : {o : Record // Valid o} :=
  ⟨data187_6, finish data187_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_6_s0.property data187_6_s1.property) data187_6_s2.property) (by decide +kernel)⟩

private def data187_7_s0 : {v : ℕ // Piece 3698160658676859375 2494519778978591303 2147483648 1777755925068867143 v} :=
  ⟨1, certify 3698160658676859375 2494519778978591303 2147483648 1777755925068867143 1 (by decide +kernel)⟩

private def data187_7_s1 : {v : ℕ // Piece 3698160658676859375 1777755925068867143 2147483648 648614792179489433 v} :=
  ⟨1, certify 3698160658676859375 1777755925068867143 2147483648 648614792179489433 1 (by decide +kernel)⟩

private def data187_7_s2 : {v : ℕ // Piece 3698160658676859375 648614792179489433 1456589257 1463985917498641951 v} :=
  ⟨1, certify 3698160658676859375 648614792179489433 1456589257 1463985917498641951 1 (by decide +kernel)⟩

private def data187_7 : Record := (3698160658676859375, 2494519778978591303, 5751556553, 1463985917498641951, 1)

private def data187_7_cert : {o : Record // Valid o} :=
  ⟨data187_7, finish data187_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_7_s0.property data187_7_s1.property) data187_7_s2.property) (by decide +kernel)⟩

private def data187_8_s0 : {v : ℕ // Piece 3698160658676859375 3164425232403139106 2147483648 2028954739095260786 v} :=
  ⟨1, certify 3698160658676859375 3164425232403139106 2147483648 2028954739095260786 1 (by decide +kernel)⟩

private def data187_8_s1 : {v : ℕ // Piece 3698160658676859375 2028954739095260786 2147483648 2763507840899769116 v} :=
  ⟨0, certify 3698160658676859375 2028954739095260786 2147483648 2763507840899769116 0 (by decide +kernel)⟩

private def data187_8_s2 : {v : ℕ // Piece 3698160658676859375 2763507840899769116 1456589257 298003594340241277 v} :=
  ⟨1, certify 3698160658676859375 2763507840899769116 1456589257 298003594340241277 1 (by decide +kernel)⟩

private def data187_8 : Record := (3698160658676859375, 3164425232403139106, 5751556553, 298003594340241277, 0)

private def data187_8_cert : {o : Record // Valid o} :=
  ⟨data187_8, finish data187_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_8_s0.property data187_8_s1.property) data187_8_s2.property) (by decide +kernel)⟩

private def data187_9_s0 : {v : ℕ // Piece 3698160658676859375 443868705579706192 2147483648 2886464307192778327 v} :=
  ⟨0, certify 3698160658676859375 443868705579706192 2147483648 2886464307192778327 0 (by decide +kernel)⟩

private def data187_9_s1 : {v : ℕ // Piece 3698160658676859375 2886464307192778327 2147483648 3376284701485246387 v} :=
  ⟨1, certify 3698160658676859375 2886464307192778327 2147483648 3376284701485246387 1 (by decide +kernel)⟩

private def data187_9_s2 : {v : ℕ // Piece 3698160658676859375 3376284701485246387 1456589257 2422571316173982464 v} :=
  ⟨0, certify 3698160658676859375 3376284701485246387 1456589257 2422571316173982464 0 (by decide +kernel)⟩

private def data187_9 : Record := (3698160658676859375, 443868705579706192, 5751556553, 2422571316173982464, 1)

private def data187_9_cert : {o : Record // Valid o} :=
  ⟨data187_9, finish data187_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_9_s0.property data187_9_s1.property) data187_9_s2.property) (by decide +kernel)⟩

private def data187_10_s0 : {v : ℕ // Piece 3698160658676859375 969524236426216794 2147483648 2958310061995797114 v} :=
  ⟨0, certify 3698160658676859375 969524236426216794 2147483648 2958310061995797114 0 (by decide +kernel)⟩

private def data187_10_s1 : {v : ℕ // Piece 3698160658676859375 2958310061995797114 2147483648 81810336684003909 v} :=
  ⟨0, certify 3698160658676859375 2958310061995797114 2147483648 81810336684003909 0 (by decide +kernel)⟩

private def data187_10_s2 : {v : ℕ // Piece 3698160658676859375 81810336684003909 1456589257 2776548351250530273 v} :=
  ⟨0, certify 3698160658676859375 81810336684003909 1456589257 2776548351250530273 0 (by decide +kernel)⟩

private def data187_10 : Record := (3698160658676859375, 969524236426216794, 5751556553, 2776548351250530273, 0)

private def data187_10_cert : {o : Record // Valid o} :=
  ⟨data187_10, finish data187_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_10_s0.property data187_10_s1.property) data187_10_s2.property) (by decide +kernel)⟩

private def data187_11_s0 : {v : ℕ // Piece 3698160658676859375 2896440438334716858 2147483648 1037927390539276848 v} :=
  ⟨0, certify 3698160658676859375 2896440438334716858 2147483648 1037927390539276848 0 (by decide +kernel)⟩

private def data187_11_s1 : {v : ℕ // Piece 3698160658676859375 1037927390539276848 2147483648 2321004124847060913 v} :=
  ⟨1, certify 3698160658676859375 1037927390539276848 2147483648 2321004124847060913 1 (by decide +kernel)⟩

private def data187_11_s2 : {v : ℕ // Piece 3698160658676859375 2321004124847060913 1456589257 3373902070051151886 v} :=
  ⟨1, certify 3698160658676859375 2321004124847060913 1456589257 3373902070051151886 1 (by decide +kernel)⟩

private def data187_11 : Record := (3698160658676859375, 2896440438334716858, 5751556553, 3373902070051151886, 0)

private def data187_11_cert : {o : Record // Valid o} :=
  ⟨data187_11, finish data187_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_11_s0.property data187_11_s1.property) data187_11_s2.property) (by decide +kernel)⟩

private def data187_12_s0 : {v : ℕ // Piece 3698160658676859375 1771272560303375596 2147483648 614100839012078851 v} :=
  ⟨0, certify 3698160658676859375 1771272560303375596 2147483648 614100839012078851 0 (by decide +kernel)⟩

private def data187_12_s1 : {v : ℕ // Piece 3698160658676859375 614100839012078851 2147483648 1595513202705691006 v} :=
  ⟨0, certify 3698160658676859375 614100839012078851 2147483648 1595513202705691006 0 (by decide +kernel)⟩

private def data187_12_s2 : {v : ℕ // Piece 3698160658676859375 1595513202705691006 1456589257 535754032060186232 v} :=
  ⟨1, certify 3698160658676859375 1595513202705691006 1456589257 535754032060186232 1 (by decide +kernel)⟩

private def data187_12 : Record := (3698160658676859375, 1771272560303375596, 5751556553, 535754032060186232, 1)

private def data187_12_cert : {o : Record // Valid o} :=
  ⟨data187_12, finish data187_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_12_s0.property data187_12_s1.property) data187_12_s2.property) (by decide +kernel)⟩

private def data187_13_s0 : {v : ℕ // Piece 3698160658676859375 3606558489775368122 2147483648 683901666280893782 v} :=
  ⟨1, certify 3698160658676859375 3606558489775368122 2147483648 683901666280893782 1 (by decide +kernel)⟩

private def data187_13_s1 : {v : ℕ // Piece 3698160658676859375 683901666280893782 2147483648 2233257509959946117 v} :=
  ⟨1, certify 3698160658676859375 683901666280893782 2147483648 2233257509959946117 1 (by decide +kernel)⟩

private def data187_13_s2 : {v : ℕ // Piece 3698160658676859375 2233257509959946117 1456589257 1237463217003310774 v} :=
  ⟨0, certify 3698160658676859375 2233257509959946117 1456589257 1237463217003310774 0 (by decide +kernel)⟩

private def data187_13 : Record := (3698160658676859375, 3606558489775368122, 5751556553, 1237463217003310774, 0)

private def data187_13_cert : {o : Record // Valid o} :=
  ⟨data187_13, finish data187_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_13_s0.property data187_13_s1.property) data187_13_s2.property) (by decide +kernel)⟩

private def data187_14_s0 : {v : ℕ // Piece 3698160658676859375 1334526375151535054 2147483648 3158777112098723174 v} :=
  ⟨1, certify 3698160658676859375 1334526375151535054 2147483648 3158777112098723174 1 (by decide +kernel)⟩

private def data187_14_s1 : {v : ℕ // Piece 3698160658676859375 3158777112098723174 2147483648 1448704193015259269 v} :=
  ⟨1, certify 3698160658676859375 3158777112098723174 2147483648 1448704193015259269 1 (by decide +kernel)⟩

private def data187_14_s2 : {v : ℕ // Piece 3698160658676859375 1448704193015259269 1456589257 986023530942772318 v} :=
  ⟨0, certify 3698160658676859375 1448704193015259269 1456589257 986023530942772318 0 (by decide +kernel)⟩

private def data187_14 : Record := (3698160658676859375, 1334526375151535054, 5751556553, 986023530942772318, 0)

private def data187_14_cert : {o : Record // Valid o} :=
  ⟨data187_14, finish data187_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_14_s0.property data187_14_s1.property) data187_14_s2.property) (by decide +kernel)⟩

private def data187_15_s0 : {v : ℕ // Piece 3698160658676859375 4589011676103553 2147483648 1906160900591200018 v} :=
  ⟨0, certify 3698160658676859375 4589011676103553 2147483648 1906160900591200018 0 (by decide +kernel)⟩

private def data187_15_s1 : {v : ℕ // Piece 3698160658676859375 1906160900591200018 2147483648 2888894282096355433 v} :=
  ⟨0, certify 3698160658676859375 1906160900591200018 2147483648 2888894282096355433 0 (by decide +kernel)⟩

private def data187_15_s2 : {v : ℕ // Piece 3698160658676859375 2888894282096355433 1456589257 1762815871110012701 v} :=
  ⟨1, certify 3698160658676859375 2888894282096355433 1456589257 1762815871110012701 1 (by decide +kernel)⟩

private def data187_15 : Record := (3698160658676859375, 4589011676103553, 5751556553, 1762815871110012701, 1)

private def data187_15_cert : {o : Record // Valid o} :=
  ⟨data187_15, finish data187_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_15_s0.property data187_15_s1.property) data187_15_s2.property) (by decide +kernel)⟩

private def data187_16_s0 : {v : ℕ // Piece 3698160658676859375 3438136676659363101 2147483648 3343780658566799631 v} :=
  ⟨0, certify 3698160658676859375 3438136676659363101 2147483648 3343780658566799631 0 (by decide +kernel)⟩

private def data187_16_s1 : {v : ℕ // Piece 3698160658676859375 3343780658566799631 2147483648 2187555076050746436 v} :=
  ⟨0, certify 3698160658676859375 3343780658566799631 2147483648 2187555076050746436 0 (by decide +kernel)⟩

private def data187_16_s2 : {v : ℕ // Piece 3698160658676859375 2187555076050746436 1456589257 1004519810723484942 v} :=
  ⟨0, certify 3698160658676859375 2187555076050746436 1456589257 1004519810723484942 0 (by decide +kernel)⟩

private def data187_16 : Record := (3698160658676859375, 3438136676659363101, 5751556553, 1004519810723484942, 0)

private def data187_16_cert : {o : Record // Valid o} :=
  ⟨data187_16, finish data187_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_16_s0.property data187_16_s1.property) data187_16_s2.property) (by decide +kernel)⟩

private def data187_17_s0 : {v : ℕ // Piece 3698160658676859375 3008090393746024032 2147483648 419430431442577617 v} :=
  ⟨0, certify 3698160658676859375 3008090393746024032 2147483648 419430431442577617 0 (by decide +kernel)⟩

private def data187_17_s1 : {v : ℕ // Piece 3698160658676859375 419430431442577617 2147483648 3652295128647561252 v} :=
  ⟨1, certify 3698160658676859375 419430431442577617 2147483648 3652295128647561252 1 (by decide +kernel)⟩

private def data187_17_s2 : {v : ℕ // Piece 3698160658676859375 3652295128647561252 1456589257 2243927527837470369 v} :=
  ⟨1, certify 3698160658676859375 3652295128647561252 1456589257 2243927527837470369 1 (by decide +kernel)⟩

private def data187_17 : Record := (3698160658676859375, 3008090393746024032, 5751556553, 2243927527837470369, 0)

private def data187_17_cert : {o : Record // Valid o} :=
  ⟨data187_17, finish data187_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_17_s0.property data187_17_s1.property) data187_17_s2.property) (by decide +kernel)⟩

private def data187_18_s0 : {v : ℕ // Piece 3698160658676859375 3045639722240043549 2147483648 3030321639615597144 v} :=
  ⟨1, certify 3698160658676859375 3045639722240043549 2147483648 3030321639615597144 1 (by decide +kernel)⟩

private def data187_18_s1 : {v : ℕ // Piece 3698160658676859375 3030321639615597144 2147483648 1233944058926594214 v} :=
  ⟨0, certify 3698160658676859375 3030321639615597144 2147483648 1233944058926594214 0 (by decide +kernel)⟩

private def data187_18_s2 : {v : ℕ // Piece 3698160658676859375 1233944058926594214 1456589257 3177136969917177483 v} :=
  ⟨1, certify 3698160658676859375 1233944058926594214 1456589257 3177136969917177483 1 (by decide +kernel)⟩

private def data187_18 : Record := (3698160658676859375, 3045639722240043549, 5751556553, 3177136969917177483, 0)

private def data187_18_cert : {o : Record // Valid o} :=
  ⟨data187_18, finish data187_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_18_s0.property data187_18_s1.property) data187_18_s2.property) (by decide +kernel)⟩

private def data187_19_s0 : {v : ℕ // Piece 3698160658676859375 670116797344326393 2147483648 670029332303413683 v} :=
  ⟨1, certify 3698160658676859375 670116797344326393 2147483648 670029332303413683 1 (by decide +kernel)⟩

private def data187_19_s1 : {v : ℕ // Piece 3698160658676859375 670029332303413683 2147483648 3453086253318172173 v} :=
  ⟨1, certify 3698160658676859375 670029332303413683 2147483648 3453086253318172173 1 (by decide +kernel)⟩

private def data187_19_s2 : {v : ℕ // Piece 3698160658676859375 3453086253318172173 1456589257 2030837445330838731 v} :=
  ⟨0, certify 3698160658676859375 3453086253318172173 1456589257 2030837445330838731 0 (by decide +kernel)⟩

private def data187_19 : Record := (3698160658676859375, 670116797344326393, 5751556553, 2030837445330838731, 0)

private def data187_19_cert : {o : Record // Valid o} :=
  ⟨data187_19, finish data187_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_19_s0.property data187_19_s1.property) data187_19_s2.property) (by decide +kernel)⟩

private def data187_20_s0 : {v : ℕ // Piece 3698160658676859375 477957633755918850 2147483648 744766993584896850 v} :=
  ⟨1, certify 3698160658676859375 477957633755918850 2147483648 744766993584896850 1 (by decide +kernel)⟩

private def data187_20_s1 : {v : ℕ // Piece 3698160658676859375 744766993584896850 2147483648 1233617613996980475 v} :=
  ⟨0, certify 3698160658676859375 744766993584896850 2147483648 1233617613996980475 0 (by decide +kernel)⟩

private def data187_20_s2 : {v : ℕ // Piece 3698160658676859375 1233617613996980475 1456589257 351035527114389825 v} :=
  ⟨1, certify 3698160658676859375 1233617613996980475 1456589257 351035527114389825 1 (by decide +kernel)⟩

private def data187_20 : Record := (3698160658676859375, 477957633755918850, 5751556553, 351035527114389825, 0)

private def data187_20_cert : {o : Record // Valid o} :=
  ⟨data187_20, finish data187_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_20_s0.property data187_20_s1.property) data187_20_s2.property) (by decide +kernel)⟩

private def data187_21_s0 : {v : ℕ // Piece 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 v} :=
  ⟨0, certify 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 0 (by decide +kernel)⟩

private def data187_21_s1 : {v : ℕ // Piece 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 v} :=
  ⟨1, certify 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 1 (by decide +kernel)⟩

private def data187_21_s2 : {v : ℕ // Piece 3698160658676859375 3201733157681378250 1456589257 3380739004220240250 v} :=
  ⟨0, certify 3698160658676859375 3201733157681378250 1456589257 3380739004220240250 0 (by decide +kernel)⟩

private def data187_21 : Record := (3698160658676859375, 1727575721878442625, 5751556553, 3380739004220240250, 1)

private def data187_21_cert : {o : Record // Valid o} :=
  ⟨data187_21, finish data187_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_21_s0.property data187_21_s1.property) data187_21_s2.property) (by decide +kernel)⟩

private def data187_22_s0 : {v : ℕ // Piece 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 v} :=
  ⟨0, certify 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 0 (by decide +kernel)⟩

private def data187_22_s1 : {v : ℕ // Piece 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 v} :=
  ⟨1, certify 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 1 (by decide +kernel)⟩

private def data187_22_s2 : {v : ℕ // Piece 3698160658676859375 1662173364252988125 1456589257 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 1662173364252988125 1456589257 1682138752218973125 0 (by decide +kernel)⟩

private def data187_22 : Record := (3698160658676859375, 2428338019325872500, 5751556553, 1682138752218973125, 1)

private def data187_22_cert : {o : Record // Valid o} :=
  ⟨data187_22, finish data187_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_22_s0.property data187_22_s1.property) data187_22_s2.property) (by decide +kernel)⟩

private def data187_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data187_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data187_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 1456589257 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 1183411410776595000 1456589257 147926426347074375 0 (by decide +kernel)⟩

private def data187_23 : Record := (3698160658676859375, 443779279041223125, 5751556553, 147926426347074375, 0)

private def data187_23_cert : {o : Record // Valid o} :=
  ⟨data187_23, finish data187_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data187_23_s0.property data187_23_s1.property) data187_23_s2.property) (by decide +kernel)⟩


private def runs187 : List Record := [data187_0, data187_1, data187_2, data187_3, data187_4, data187_5, data187_6, data187_7, data187_8, data187_9, data187_10, data187_11, data187_12, data187_13, data187_14, data187_15, data187_16, data187_17, data187_18, data187_19, data187_20, data187_21, data187_22, data187_23]

private lemma cert187 : ∀ o ∈ runs187, Valid o :=
  valid_cons (o := data187_0) data187_0_cert.property (
    valid_cons (o := data187_1) data187_1_cert.property (
    valid_cons (o := data187_2) data187_2_cert.property (
    valid_cons (o := data187_3) data187_3_cert.property (
    valid_cons (o := data187_4) data187_4_cert.property (
    valid_cons (o := data187_5) data187_5_cert.property (
    valid_cons (o := data187_6) data187_6_cert.property (
    valid_cons (o := data187_7) data187_7_cert.property (
    valid_cons (o := data187_8) data187_8_cert.property (
    valid_cons (o := data187_9) data187_9_cert.property (
    valid_cons (o := data187_10) data187_10_cert.property (
    valid_cons (o := data187_11) data187_11_cert.property (
    valid_cons (o := data187_12) data187_12_cert.property (
    valid_cons (o := data187_13) data187_13_cert.property (
    valid_cons (o := data187_14) data187_14_cert.property (
    valid_cons (o := data187_15) data187_15_cert.property (
    valid_cons (o := data187_16) data187_16_cert.property (
    valid_cons (o := data187_17) data187_17_cert.property (
    valid_cons (o := data187_18) data187_18_cert.property (
    valid_cons (o := data187_19) data187_19_cert.property (
    valid_cons (o := data187_20) data187_20_cert.property (
    valid_cons (o := data187_21) data187_21_cert.property (
    valid_cons (o := data187_22) data187_22_cert.property (
    valid_cons (o := data187_23) data187_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row187 : Covered 187 25 17325 :=
  col25 187 (by decide) runs187 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert187 (by decide +kernel)

private def data188_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data188_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data188_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 1487207257 487560879292924742 v} :=
  ⟨0, certify 3698160658676859375 902143351100857336 1487207257 487560879292924742 0 (by decide +kernel)⟩

private def data188_0 : Record := (3698160658676859375, 1, 5782174553, 487560879292924742, 1)

private def data188_0_cert : {o : Record // Valid o} :=
  ⟨data188_0, finish data188_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_0_s0.property data188_0_s1.property) data188_0_s2.property) (by decide +kernel)⟩

private def data188_1_s0 : {v : ℕ // Piece 3698160658676859375 1407389546329316282 2147483648 511431793853887367 v} :=
  ⟨0, certify 3698160658676859375 1407389546329316282 2147483648 511431793853887367 0 (by decide +kernel)⟩

private def data188_1_s1 : {v : ℕ // Piece 3698160658676859375 511431793853887367 2147483648 717225377115351002 v} :=
  ⟨0, certify 3698160658676859375 511431793853887367 2147483648 717225377115351002 0 (by decide +kernel)⟩

private def data188_1_s2 : {v : ℕ // Piece 3698160658676859375 717225377115351002 1487207257 1796456471187530494 v} :=
  ⟨1, certify 3698160658676859375 717225377115351002 1487207257 1796456471187530494 1 (by decide +kernel)⟩

private def data188_1 : Record := (3698160658676859375, 1407389546329316282, 5782174553, 1796456471187530494, 1)

private def data188_1_cert : {o : Record // Valid o} :=
  ⟨data188_1, finish data188_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_1_s0.property data188_1_s1.property) data188_1_s2.property) (by decide +kernel)⟩

private def data188_2_s0 : {v : ℕ // Piece 3698160658676859375 2087086809116543174 2147483648 2483405474568757394 v} :=
  ⟨1, certify 3698160658676859375 2087086809116543174 2147483648 2483405474568757394 1 (by decide +kernel)⟩

private def data188_2_s1 : {v : ℕ // Piece 3698160658676859375 2483405474568757394 2147483648 3620614474984327589 v} :=
  ⟨0, certify 3698160658676859375 2483405474568757394 2147483648 3620614474984327589 0 (by decide +kernel)⟩

private def data188_2_s2 : {v : ℕ // Piece 3698160658676859375 3620614474984327589 1487207257 1687818174901748608 v} :=
  ⟨0, certify 3698160658676859375 3620614474984327589 1487207257 1687818174901748608 0 (by decide +kernel)⟩

private def data188_2 : Record := (3698160658676859375, 2087086809116543174, 5782174553, 1687818174901748608, 1)

private def data188_2_cert : {o : Record // Valid o} :=
  ⟨data188_2, finish data188_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_2_s0.property data188_2_s1.property) data188_2_s2.property) (by decide +kernel)⟩

private def data188_3_s0 : {v : ℕ // Piece 3698160658676859375 485045302506910018 2147483648 2048785595184240433 v} :=
  ⟨0, certify 3698160658676859375 485045302506910018 2147483648 2048785595184240433 0 (by decide +kernel)⟩

private def data188_3_s1 : {v : ℕ // Piece 3698160658676859375 2048785595184240433 2147483648 2957414633325582673 v} :=
  ⟨1, certify 3698160658676859375 2048785595184240433 2147483648 2957414633325582673 1 (by decide +kernel)⟩

private def data188_3_s2 : {v : ℕ // Piece 3698160658676859375 2957414633325582673 1487207257 458672441556005981 v} :=
  ⟨1, certify 3698160658676859375 2957414633325582673 1487207257 458672441556005981 1 (by decide +kernel)⟩

private def data188_3 : Record := (3698160658676859375, 485045302506910018, 5782174553, 458672441556005981, 0)

private def data188_3_cert : {o : Record // Valid o} :=
  ⟨data188_3, finish data188_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_3_s0.property data188_3_s1.property) data188_3_s2.property) (by decide +kernel)⟩

private def data188_4_s0 : {v : ℕ // Piece 3698160658676859375 1839296774101519596 2147483648 1008394407081199101 v} :=
  ⟨0, certify 3698160658676859375 1839296774101519596 2147483648 1008394407081199101 0 (by decide +kernel)⟩

private def data188_4_s1 : {v : ℕ // Piece 3698160658676859375 1008394407081199101 2147483648 3498134634992090631 v} :=
  ⟨0, certify 3698160658676859375 1008394407081199101 2147483648 3498134634992090631 0 (by decide +kernel)⟩

private def data188_4_s2 : {v : ℕ // Piece 3698160658676859375 3498134634992090631 1487207257 760326373169087982 v} :=
  ⟨0, certify 3698160658676859375 3498134634992090631 1487207257 760326373169087982 0 (by decide +kernel)⟩

private def data188_4 : Record := (3698160658676859375, 1839296774101519596, 5782174553, 760326373169087982, 0)

private def data188_4_cert : {o : Record // Valid o} :=
  ⟨data188_4, finish data188_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_4_s0.property data188_4_s1.property) data188_4_s2.property) (by decide +kernel)⟩

private def data188_5_s0 : {v : ℕ // Piece 3698160658676859375 3423424152512663997 2147483648 629879814716925282 v} :=
  ⟨1, certify 3698160658676859375 3423424152512663997 2147483648 629879814716925282 1 (by decide +kernel)⟩

private def data188_5_s1 : {v : ℕ // Piece 3698160658676859375 629879814716925282 2147483648 2791255742557344492 v} :=
  ⟨1, certify 3698160658676859375 629879814716925282 2147483648 2791255742557344492 1 (by decide +kernel)⟩

private def data188_5_s2 : {v : ℕ // Piece 3698160658676859375 2791255742557344492 1487207257 1229923197069663774 v} :=
  ⟨1, certify 3698160658676859375 2791255742557344492 1487207257 1229923197069663774 1 (by decide +kernel)⟩

private def data188_5 : Record := (3698160658676859375, 3423424152512663997, 5782174553, 1229923197069663774, 1)

private def data188_5_cert : {o : Record // Valid o} :=
  ⟨data188_5, finish data188_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_5_s0.property data188_5_s1.property) data188_5_s2.property) (by decide +kernel)⟩

private def data188_6_s0 : {v : ℕ // Piece 3698160658676859375 2437199763441027679 2147483648 3056608315855978924 v} :=
  ⟨1, certify 3698160658676859375 2437199763441027679 2147483648 3056608315855978924 1 (by decide +kernel)⟩

private def data188_6_s1 : {v : ℕ // Piece 3698160658676859375 3056608315855978924 2147483648 913751484700593769 v} :=
  ⟨0, certify 3698160658676859375 3056608315855978924 2147483648 913751484700593769 0 (by decide +kernel)⟩

private def data188_6_s2 : {v : ℕ // Piece 3698160658676859375 913751484700593769 1487207257 3517258868693246318 v} :=
  ⟨0, certify 3698160658676859375 913751484700593769 1487207257 3517258868693246318 0 (by decide +kernel)⟩

private def data188_6 : Record := (3698160658676859375, 2437199763441027679, 5782174553, 3517258868693246318, 1)

private def data188_6_cert : {o : Record // Valid o} :=
  ⟨data188_6, finish data188_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_6_s0.property data188_6_s1.property) data188_6_s2.property) (by decide +kernel)⟩

private def data188_7_s0 : {v : ℕ // Piece 3698160658676859375 3628891523727333803 2147483648 183020139130572143 v} :=
  ⟨1, certify 3698160658676859375 3628891523727333803 2147483648 183020139130572143 1 (by decide +kernel)⟩

private def data188_7_s1 : {v : ℕ // Piece 3698160658676859375 183020139130572143 2147483648 3535245080529422558 v} :=
  ⟨1, certify 3698160658676859375 183020139130572143 2147483648 3535245080529422558 1 (by decide +kernel)⟩

private def data188_7_s2 : {v : ℕ // Piece 3698160658676859375 3535245080529422558 1487207257 3603800746803294451 v} :=
  ⟨0, certify 3698160658676859375 3535245080529422558 1487207257 3603800746803294451 0 (by decide +kernel)⟩

private def data188_7 : Record := (3698160658676859375, 3628891523727333803, 5782174553, 3603800746803294451, 0)

private def data188_7_cert : {o : Record // Valid o} :=
  ⟨data188_7, finish data188_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_7_s0.property data188_7_s1.property) data188_7_s2.property) (by decide +kernel)⟩

private def data188_8_s0 : {v : ℕ // Piece 3698160658676859375 1758098655403419731 2147483648 3625147608221741411 v} :=
  ⟨0, certify 3698160658676859375 1758098655403419731 2147483648 3625147608221741411 0 (by decide +kernel)⟩

private def data188_8_s1 : {v : ℕ // Piece 3698160658676859375 3625147608221741411 2147483648 1375418005713965366 v} :=
  ⟨1, certify 3698160658676859375 3625147608221741411 2147483648 1375418005713965366 1 (by decide +kernel)⟩

private def data188_8_s2 : {v : ℕ // Piece 3698160658676859375 1375418005713965366 1487207257 3431651246618509402 v} :=
  ⟨0, certify 3698160658676859375 1375418005713965366 1487207257 3431651246618509402 0 (by decide +kernel)⟩

private def data188_8 : Record := (3698160658676859375, 1758098655403419731, 5782174553, 3431651246618509402, 1)

private def data188_8_cert : {o : Record // Valid o} :=
  ⟨data188_8, finish data188_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_8_s0.property data188_8_s1.property) data188_8_s2.property) (by decide +kernel)⟩

private def data188_9_s0 : {v : ℕ // Piece 3698160658676859375 3086377234808399317 2147483648 2926826439583983952 v} :=
  ⟨0, certify 3698160658676859375 3086377234808399317 2147483648 2926826439583983952 0 (by decide +kernel)⟩

private def data188_9_s1 : {v : ℕ // Piece 3698160658676859375 2926826439583983952 2147483648 202664709770573887 v} :=
  ⟨0, certify 3698160658676859375 2926826439583983952 2147483648 202664709770573887 0 (by decide +kernel)⟩

private def data188_9_s2 : {v : ℕ // Piece 3698160658676859375 202664709770573887 1487207257 1400756927516419964 v} :=
  ⟨0, certify 3698160658676859375 202664709770573887 1487207257 1400756927516419964 0 (by decide +kernel)⟩

private def data188_9 : Record := (3698160658676859375, 3086377234808399317, 5782174553, 1400756927516419964, 0)

private def data188_9_cert : {o : Record // Valid o} :=
  ⟨data188_9, finish data188_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_9_s0.property data188_9_s1.property) data188_9_s2.property) (by decide +kernel)⟩

private def data188_10_s0 : {v : ℕ // Piece 3698160658676859375 2739601886532607419 2147483648 3314692192099797114 v} :=
  ⟨1, certify 3698160658676859375 2739601886532607419 2147483648 3314692192099797114 1 (by decide +kernel)⟩

private def data188_10_s1 : {v : ℕ // Piece 3698160658676859375 3314692192099797114 2147483648 3524517398196472659 v} :=
  ⟨0, certify 3698160658676859375 3314692192099797114 2147483648 3524517398196472659 0 (by decide +kernel)⟩

private def data188_10_s2 : {v : ℕ // Piece 3698160658676859375 3524517398196472659 1487207257 3432458524765376523 v} :=
  ⟨1, certify 3698160658676859375 3524517398196472659 1487207257 3432458524765376523 1 (by decide +kernel)⟩

private def data188_10 : Record := (3698160658676859375, 2739601886532607419, 5782174553, 3432458524765376523, 0)

private def data188_10_cert : {o : Record // Valid o} :=
  ⟨data188_10, finish data188_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_10_s0.property data188_10_s1.property) data188_10_s2.property) (by decide +kernel)⟩

private def data188_11_s0 : {v : ℕ // Piece 3698160658676859375 620133109357159983 2147483648 3255793618650560598 v} :=
  ⟨1, certify 3698160658676859375 620133109357159983 2147483648 3255793618650560598 1 (by decide +kernel)⟩

private def data188_11_s1 : {v : ℕ // Piece 3698160658676859375 3255793618650560598 2147483648 3150650586787607163 v} :=
  ⟨0, certify 3698160658676859375 3255793618650560598 2147483648 3150650586787607163 0 (by decide +kernel)⟩

private def data188_11_s2 : {v : ℕ // Piece 3698160658676859375 3150650586787607163 1487207257 2399057732447140011 v} :=
  ⟨0, certify 3698160658676859375 3150650586787607163 1487207257 2399057732447140011 0 (by decide +kernel)⟩

private def data188_11 : Record := (3698160658676859375, 620133109357159983, 5782174553, 2399057732447140011, 1)

private def data188_11_cert : {o : Record // Valid o} :=
  ⟨data188_11, finish data188_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_11_s0.property data188_11_s1.property) data188_11_s2.property) (by decide +kernel)⟩

private def data188_12_s0 : {v : ℕ // Piece 3698160658676859375 732112385157157471 2147483648 1339032207880660726 v} :=
  ⟨0, certify 3698160658676859375 732112385157157471 2147483648 1339032207880660726 0 (by decide +kernel)⟩

private def data188_12_s1 : {v : ℕ // Piece 3698160658676859375 1339032207880660726 2147483648 501225166809010381 v} :=
  ⟨0, certify 3698160658676859375 1339032207880660726 2147483648 501225166809010381 0 (by decide +kernel)⟩

private def data188_12_s2 : {v : ℕ // Piece 3698160658676859375 501225166809010381 1487207257 2400430719982984982 v} :=
  ⟨1, certify 3698160658676859375 501225166809010381 1487207257 2400430719982984982 1 (by decide +kernel)⟩

private def data188_12 : Record := (3698160658676859375, 732112385157157471, 5782174553, 2400430719982984982, 1)

private def data188_12_cert : {o : Record // Valid o} :=
  ⟨data188_12, finish data188_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_12_s0.property data188_12_s1.property) data188_12_s2.property) (by decide +kernel)⟩

private def data188_13_s0 : {v : ℕ // Piece 3698160658676859375 279193019745516872 2147483648 741609585160755032 v} :=
  ⟨0, certify 3698160658676859375 279193019745516872 2147483648 741609585160755032 0 (by decide +kernel)⟩

private def data188_13_s1 : {v : ℕ // Piece 3698160658676859375 741609585160755032 2147483648 3660948453196629242 v} :=
  ⟨1, certify 3698160658676859375 741609585160755032 2147483648 3660948453196629242 1 (by decide +kernel)⟩

private def data188_13_s2 : {v : ℕ // Piece 3698160658676859375 3660948453196629242 1487207257 2792115294089543899 v} :=
  ⟨0, certify 3698160658676859375 3660948453196629242 1487207257 2792115294089543899 0 (by decide +kernel)⟩

private def data188_13 : Record := (3698160658676859375, 279193019745516872, 5782174553, 2792115294089543899, 1)

private def data188_13_cert : {o : Record // Valid o} :=
  ⟨data188_13, finish data188_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_13_s0.property data188_13_s1.property) data188_13_s2.property) (by decide +kernel)⟩

private def data188_14_s0 : {v : ℕ // Piece 3698160658676859375 474411097244024429 2147483648 2125482392843800049 v} :=
  ⟨1, certify 3698160658676859375 474411097244024429 2147483648 2125482392843800049 1 (by decide +kernel)⟩

private def data188_14_s1 : {v : ℕ // Piece 3698160658676859375 2125482392843800049 2147483648 3353613082344329894 v} :=
  ⟨1, certify 3698160658676859375 2125482392843800049 2147483648 3353613082344329894 1 (by decide +kernel)⟩

private def data188_14_s2 : {v : ℕ // Piece 3698160658676859375 3353613082344329894 1487207257 1463983939806209818 v} :=
  ⟨0, certify 3698160658676859375 3353613082344329894 1487207257 1463983939806209818 0 (by decide +kernel)⟩

private def data188_14 : Record := (3698160658676859375, 474411097244024429, 5782174553, 1463983939806209818, 0)

private def data188_14_cert : {o : Record // Valid o} :=
  ⟨data188_14, finish data188_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_14_s0.property data188_14_s1.property) data188_14_s2.property) (by decide +kernel)⟩

private def data188_15_s0 : {v : ℕ // Piece 3698160658676859375 117118525413369178 2147483648 2903990927715643 v} :=
  ⟨0, certify 3698160658676859375 117118525413369178 2147483648 2903990927715643 0 (by decide +kernel)⟩

private def data188_15_s1 : {v : ℕ // Piece 3698160658676859375 2903990927715643 2147483648 3008384384312214808 v} :=
  ⟨0, certify 3698160658676859375 2903990927715643 2147483648 3008384384312214808 0 (by decide +kernel)⟩

private def data188_15_s2 : {v : ℕ // Piece 3698160658676859375 3008384384312214808 1487207257 9332263936589576 v} :=
  ⟨0, certify 3698160658676859375 3008384384312214808 1487207257 9332263936589576 0 (by decide +kernel)⟩

private def data188_15 : Record := (3698160658676859375, 117118525413369178, 5782174553, 9332263936589576, 0)

private def data188_15_cert : {o : Record // Valid o} :=
  ⟨data188_15, finish data188_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_15_s0.property data188_15_s1.property) data188_15_s2.property) (by decide +kernel)⟩

private def data188_16_s0 : {v : ℕ // Piece 3698160658676859375 2032543281646055601 2147483648 464769894404767131 v} :=
  ⟨0, certify 3698160658676859375 2032543281646055601 2147483648 464769894404767131 0 (by decide +kernel)⟩

private def data188_16_s1 : {v : ℕ // Piece 3698160658676859375 464769894404767131 2147483648 1416349714976473311 v} :=
  ⟨1, certify 3698160658676859375 464769894404767131 2147483648 1416349714976473311 1 (by decide +kernel)⟩

private def data188_16_s2 : {v : ℕ // Piece 3698160658676859375 1416349714976473311 1487207257 1964496331337220567 v} :=
  ⟨0, certify 3698160658676859375 1416349714976473311 1487207257 1964496331337220567 0 (by decide +kernel)⟩

private def data188_16 : Record := (3698160658676859375, 2032543281646055601, 5782174553, 1964496331337220567, 1)

private def data188_16_cert : {o : Record // Valid o} :=
  ⟨data188_16, finish data188_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_16_s0.property data188_16_s1.property) data188_16_s2.property) (by decide +kernel)⟩

private def data188_17_s0 : {v : ℕ // Piece 3698160658676859375 1354505152417378407 2147483648 139030085170906992 v} :=
  ⟨0, certify 3698160658676859375 1354505152417378407 2147483648 139030085170906992 0 (by decide +kernel)⟩

private def data188_17_s1 : {v : ℕ // Piece 3698160658676859375 139030085170906992 2147483648 526963059405053127 v} :=
  ⟨0, certify 3698160658676859375 139030085170906992 2147483648 526963059405053127 0 (by decide +kernel)⟩

private def data188_17_s2 : {v : ℕ // Piece 3698160658676859375 526963059405053127 1487207257 1647460779929814744 v} :=
  ⟨1, certify 3698160658676859375 526963059405053127 1487207257 1647460779929814744 1 (by decide +kernel)⟩

private def data188_17 : Record := (3698160658676859375, 1354505152417378407, 5782174553, 1647460779929814744, 1)

private def data188_17_cert : {o : Record // Valid o} :=
  ⟨data188_17, finish data188_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_17_s0.property data188_17_s1.property) data188_17_s2.property) (by decide +kernel)⟩

private def data188_18_s0 : {v : ℕ // Piece 3698160658676859375 2472560551620462924 2147483648 711109243255988394 v} :=
  ⟨1, certify 3698160658676859375 2472560551620462924 2147483648 711109243255988394 1 (by decide +kernel)⟩

private def data188_18_s1 : {v : ℕ // Piece 3698160658676859375 711109243255988394 2147483648 3562595013263176089 v} :=
  ⟨1, certify 3698160658676859375 711109243255988394 2147483648 3562595013263176089 1 (by decide +kernel)⟩

private def data188_18_s2 : {v : ℕ // Piece 3698160658676859375 3562595013263176089 1487207257 2495890254340249983 v} :=
  ⟨1, certify 3698160658676859375 3562595013263176089 1487207257 2495890254340249983 1 (by decide +kernel)⟩

private def data188_18 : Record := (3698160658676859375, 2472560551620462924, 5782174553, 2495890254340249983, 1)

private def data188_18_cert : {o : Record // Valid o} :=
  ⟨data188_18, finish data188_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_18_s0.property data188_18_s1.property) data188_18_s2.property) (by decide +kernel)⟩

private def data188_19_s0 : {v : ℕ // Piece 3698160658676859375 947760750578473893 2147483648 677880876107267433 v} :=
  ⟨1, certify 3698160658676859375 947760750578473893 2147483648 677880876107267433 1 (by decide +kernel)⟩

private def data188_19_s1 : {v : ℕ // Piece 3698160658676859375 677880876107267433 2147483648 2247289589994419673 v} :=
  ⟨1, certify 3698160658676859375 677880876107267433 2147483648 2247289589994419673 1 (by decide +kernel)⟩

private def data188_19_s2 : {v : ℕ // Piece 3698160658676859375 2247289589994419673 1487207257 2728288410885932481 v} :=
  ⟨0, certify 3698160658676859375 2247289589994419673 1487207257 2728288410885932481 0 (by decide +kernel)⟩

private def data188_19 : Record := (3698160658676859375, 947760750578473893, 5782174553, 2728288410885932481, 0)

private def data188_19_cert : {o : Record // Valid o} :=
  ⟨data188_19, finish data188_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_19_s0.property data188_19_s1.property) data188_19_s2.property) (by decide +kernel)⟩

private def data188_20_s0 : {v : ℕ // Piece 3698160658676859375 2096294455028965725 2147483648 1166578655387678100 v} :=
  ⟨1, certify 3698160658676859375 2096294455028965725 2147483648 1166578655387678100 1 (by decide +kernel)⟩

private def data188_20_s1 : {v : ℕ // Piece 3698160658676859375 1166578655387678100 2147483648 3257060684724183600 v} :=
  ⟨1, certify 3698160658676859375 1166578655387678100 2147483648 3257060684724183600 1 (by decide +kernel)⟩

private def data188_20_s2 : {v : ℕ // Piece 3698160658676859375 3257060684724183600 1487207257 2675176020116842950 v} :=
  ⟨0, certify 3698160658676859375 3257060684724183600 1487207257 2675176020116842950 0 (by decide +kernel)⟩

private def data188_20 : Record := (3698160658676859375, 2096294455028965725, 5782174553, 2675176020116842950, 0)

private def data188_20_cert : {o : Record // Valid o} :=
  ⟨data188_20, finish data188_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_20_s0.property data188_20_s1.property) data188_20_s2.property) (by decide +kernel)⟩

private def data188_21_s0 : {v : ℕ // Piece 3698160658676859375 3145447594967989500 2147483648 1124870496478643250 v} :=
  ⟨0, certify 3698160658676859375 3145447594967989500 2147483648 1124870496478643250 0 (by decide +kernel)⟩

private def data188_21_s1 : {v : ℕ // Piece 3698160658676859375 1124870496478643250 2147483648 1009147786924347000 v} :=
  ⟨1, certify 3698160658676859375 1124870496478643250 2147483648 1009147786924347000 1 (by decide +kernel)⟩

private def data188_21_s2 : {v : ℕ // Piece 3698160658676859375 1009147786924347000 1487207257 164947127109927750 v} :=
  ⟨0, certify 3698160658676859375 1009147786924347000 1487207257 164947127109927750 0 (by decide +kernel)⟩

private def data188_21 : Record := (3698160658676859375, 3145447594967989500, 5782174553, 164947127109927750, 1)

private def data188_21_cert : {o : Record // Valid o} :=
  ⟨data188_21, finish data188_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_21_s0.property data188_21_s1.property) data188_21_s2.property) (by decide +kernel)⟩

private def data188_22_s0 : {v : ℕ // Piece 3698160658676859375 3071496394747935000 2147483648 778210189654156875 v} :=
  ⟨0, certify 3698160658676859375 3071496394747935000 2147483648 778210189654156875 0 (by decide +kernel)⟩

private def data188_22_s1 : {v : ℕ // Piece 3698160658676859375 778210189654156875 2147483648 858225394975410000 v} :=
  ⟨0, certify 3698160658676859375 778210189654156875 2147483648 858225394975410000 0 (by decide +kernel)⟩

private def data188_22_s2 : {v : ℕ // Piece 3698160658676859375 858225394975410000 1487207257 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 858225394975410000 1487207257 1682138752218973125 0 (by decide +kernel)⟩

private def data188_22 : Record := (3698160658676859375, 3071496394747935000, 5782174553, 1682138752218973125, 0)

private def data188_22_cert : {o : Record // Valid o} :=
  ⟨data188_22, finish data188_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_22_s0.property data188_22_s1.property) data188_22_s2.property) (by decide +kernel)⟩

private def data188_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data188_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data188_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 1487207257 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 1183411410776595000 1487207257 147926426347074375 0 (by decide +kernel)⟩

private def data188_23 : Record := (3698160658676859375, 443779279041223125, 5782174553, 147926426347074375, 0)

private def data188_23_cert : {o : Record // Valid o} :=
  ⟨data188_23, finish data188_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data188_23_s0.property data188_23_s1.property) data188_23_s2.property) (by decide +kernel)⟩


private def runs188 : List Record := [data188_0, data188_1, data188_2, data188_3, data188_4, data188_5, data188_6, data188_7, data188_8, data188_9, data188_10, data188_11, data188_12, data188_13, data188_14, data188_15, data188_16, data188_17, data188_18, data188_19, data188_20, data188_21, data188_22, data188_23]

private lemma cert188 : ∀ o ∈ runs188, Valid o :=
  valid_cons (o := data188_0) data188_0_cert.property (
    valid_cons (o := data188_1) data188_1_cert.property (
    valid_cons (o := data188_2) data188_2_cert.property (
    valid_cons (o := data188_3) data188_3_cert.property (
    valid_cons (o := data188_4) data188_4_cert.property (
    valid_cons (o := data188_5) data188_5_cert.property (
    valid_cons (o := data188_6) data188_6_cert.property (
    valid_cons (o := data188_7) data188_7_cert.property (
    valid_cons (o := data188_8) data188_8_cert.property (
    valid_cons (o := data188_9) data188_9_cert.property (
    valid_cons (o := data188_10) data188_10_cert.property (
    valid_cons (o := data188_11) data188_11_cert.property (
    valid_cons (o := data188_12) data188_12_cert.property (
    valid_cons (o := data188_13) data188_13_cert.property (
    valid_cons (o := data188_14) data188_14_cert.property (
    valid_cons (o := data188_15) data188_15_cert.property (
    valid_cons (o := data188_16) data188_16_cert.property (
    valid_cons (o := data188_17) data188_17_cert.property (
    valid_cons (o := data188_18) data188_18_cert.property (
    valid_cons (o := data188_19) data188_19_cert.property (
    valid_cons (o := data188_20) data188_20_cert.property (
    valid_cons (o := data188_21) data188_21_cert.property (
    valid_cons (o := data188_22) data188_22_cert.property (
    valid_cons (o := data188_23) data188_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row188 : Covered 188 25 17325 :=
  col25 188 (by decide) runs188 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert188 (by decide +kernel)

private def data193_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data193_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data193_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 1640297257 1662322598786787242 v} :=
  ⟨0, certify 3698160658676859375 902143351100857336 1640297257 1662322598786787242 0 (by decide +kernel)⟩

private def data193_0 : Record := (3698160658676859375, 1, 5935264553, 1662322598786787242, 1)

private def data193_0_cert : {o : Record // Valid o} :=
  ⟨data193_0, finish data193_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_0_s0.property data193_0_s1.property) data193_0_s2.property) (by decide +kernel)⟩

private def data193_1_s0 : {v : ℕ // Piece 3698160658676859375 3371481999295710032 2147483648 1173198142475390492 v} :=
  ⟨1, certify 3698160658676859375 3371481999295710032 2147483648 1173198142475390492 1 (by decide +kernel)⟩

private def data193_1_s1 : {v : ℕ // Piece 3698160658676859375 1173198142475390492 2147483648 3229812202194932252 v} :=
  ⟨0, certify 3698160658676859375 1173198142475390492 2147483648 3229812202194932252 0 (by decide +kernel)⟩

private def data193_1_s2 : {v : ℕ // Piece 3698160658676859375 3229812202194932252 1640297257 3040267228389042994 v} :=
  ⟨1, certify 3698160658676859375 3229812202194932252 1640297257 3040267228389042994 1 (by decide +kernel)⟩

private def data193_1 : Record := (3698160658676859375, 3371481999295710032, 5935264553, 3040267228389042994, 0)

private def data193_1_cert : {o : Record // Valid o} :=
  ⟨data193_1, finish data193_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_1_s0.property data193_1_s1.property) data193_1_s2.property) (by decide +kernel)⟩

private def data193_2_s0 : {v : ℕ // Piece 3698160658676859375 3564773339198805674 2147483648 1468505270466598019 v} :=
  ⟨1, certify 3698160658676859375 3564773339198805674 2147483648 1468505270466598019 1 (by decide +kernel)⟩

private def data193_2_s1 : {v : ℕ // Piece 3698160658676859375 1468505270466598019 2147483648 1712670769078590089 v} :=
  ⟨0, certify 3698160658676859375 1468505270466598019 2147483648 1712670769078590089 0 (by decide +kernel)⟩

private def data193_2_s2 : {v : ℕ // Piece 3698160658676859375 1712670769078590089 1640297257 971666428300832983 v} :=
  ⟨1, certify 3698160658676859375 1712670769078590089 1640297257 971666428300832983 1 (by decide +kernel)⟩

private def data193_2 : Record := (3698160658676859375, 3564773339198805674, 5935264553, 971666428300832983, 0)

private def data193_2_cert : {o : Record // Valid o} :=
  ⟨data193_2, finish data193_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_2_s0.property data193_2_s1.property) data193_2_s2.property) (by decide +kernel)⟩

private def data193_3_s0 : {v : ℕ // Piece 3698160658676859375 3467054214582853768 2147483648 3621971399192809183 v} :=
  ⟨0, certify 3698160658676859375 3467054214582853768 2147483648 3621971399192809183 0 (by decide +kernel)⟩

private def data193_3_s1 : {v : ℕ // Piece 3698160658676859375 3621971399192809183 2147483648 2593468663741510798 v} :=
  ⟨1, certify 3698160658676859375 3621971399192809183 2147483648 2593468663741510798 1 (by decide +kernel)⟩

private def data193_3_s2 : {v : ℕ // Piece 3698160658676859375 2593468663741510798 1640297257 1749722392565574731 v} :=
  ⟨1, certify 3698160658676859375 2593468663741510798 1640297257 1749722392565574731 1 (by decide +kernel)⟩

private def data193_3 : Record := (3698160658676859375, 3467054214582853768, 5935264553, 1749722392565574731, 0)

private def data193_3_cert : {o : Record // Valid o} :=
  ⟨data193_3, finish data193_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_3_s0.property data193_3_s1.property) data193_3_s2.property) (by decide +kernel)⟩

private def data193_4_s0 : {v : ℕ // Piece 3698160658676859375 2735681358374822721 2147483648 2643993487781158476 v} :=
  ⟨1, certify 3698160658676859375 2735681358374822721 2147483648 2643993487781158476 1 (by decide +kernel)⟩

private def data193_4_s1 : {v : ℕ // Piece 3698160658676859375 2643993487781158476 2147483648 2711448925141425006 v} :=
  ⟨1, certify 3698160658676859375 2643993487781158476 2147483648 2711448925141425006 1 (by decide +kernel)⟩

private def data193_4_s2 : {v : ℕ // Piece 3698160658676859375 2711448925141425006 1640297257 2363349899789228607 v} :=
  ⟨1, certify 3698160658676859375 2711448925141425006 1640297257 2363349899789228607 1 (by decide +kernel)⟩

private def data193_4 : Record := (3698160658676859375, 2735681358374822721, 5935264553, 2363349899789228607, 1)

private def data193_4_cert : {o : Record // Valid o} :=
  ⟨data193_4, finish data193_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_4_s0.property data193_4_s1.property) data193_4_s2.property) (by decide +kernel)⟩

private def data193_5_s0 : {v : ℕ // Piece 3698160658676859375 1152880190795382747 2147483648 625007402781909657 v} :=
  ⟨0, certify 3698160658676859375 1152880190795382747 2147483648 625007402781909657 0 (by decide +kernel)⟩

private def data193_5_s1 : {v : ℕ // Piece 3698160658676859375 625007402781909657 2147483648 418391130204735117 v} :=
  ⟨0, certify 3698160658676859375 625007402781909657 2147483648 418391130204735117 0 (by decide +kernel)⟩

private def data193_5_s2 : {v : ℕ // Piece 3698160658676859375 418391130204735117 1640297257 3306823587312466899 v} :=
  ⟨1, certify 3698160658676859375 418391130204735117 1640297257 3306823587312466899 1 (by decide +kernel)⟩

private def data193_5 : Record := (3698160658676859375, 1152880190795382747, 5935264553, 3306823587312466899, 1)

private def data193_5_cert : {o : Record // Valid o} :=
  ⟨data193_5, finish data193_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_5_s0.property data193_5_s1.property) data193_5_s2.property) (by decide +kernel)⟩

private def data193_6_s0 : {v : ℕ // Piece 3698160658676859375 3330104053475033929 2147483648 2997304102018360174 v} :=
  ⟨0, certify 3698160658676859375 3330104053475033929 2147483648 2997304102018360174 0 (by decide +kernel)⟩

private def data193_6_s1 : {v : ℕ // Piece 3698160658676859375 2997304102018360174 2147483648 3097148878665881269 v} :=
  ⟨0, certify 3698160658676859375 2997304102018360174 2147483648 3097148878665881269 0 (by decide +kernel)⟩

private def data193_6_s2 : {v : ℕ // Piece 3698160658676859375 3097148878665881269 1640297257 214134808138177568 v} :=
  ⟨1, certify 3698160658676859375 3097148878665881269 1640297257 214134808138177568 1 (by decide +kernel)⟩

private def data193_6 : Record := (3698160658676859375, 3330104053475033929, 5935264553, 214134808138177568, 1)

private def data193_6_cert : {o : Record // Valid o} :=
  ⟨data193_6, finish data193_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_6_s0.property data193_6_s1.property) data193_6_s2.property) (by decide +kernel)⟩

private def data193_7_s0 : {v : ℕ // Piece 3698160658676859375 2869166493250421303 2147483648 3464612779325190893 v} :=
  ⟨0, certify 3698160658676859375 2869166493250421303 2147483648 3464612779325190893 0 (by decide +kernel)⟩

private def data193_7_s1 : {v : ℕ // Piece 3698160658676859375 3464612779325190893 2147483648 120751604316853808 v} :=
  ⟨0, certify 3698160658676859375 3464612779325190893 2147483648 120751604316853808 0 (by decide +kernel)⟩

private def data193_7_s2 : {v : ℕ // Piece 3698160658676859375 120751604316853808 1640297257 1761286572596338201 v} :=
  ⟨0, certify 3698160658676859375 120751604316853808 1640297257 1761286572596338201 0 (by decide +kernel)⟩

private def data193_7 : Record := (3698160658676859375, 2869166493250421303, 5935264553, 1761286572596338201, 0)

private def data193_7_cert : {o : Record // Valid o} :=
  ⟨data193_7, finish data193_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_7_s0.property data193_7_s1.property) data193_7_s2.property) (by decide +kernel)⟩

private def data193_8_s0 : {v : ℕ // Piece 3698160658676859375 193311961492354106 2147483648 190050790112535161 v} :=
  ⟨0, certify 3698160658676859375 193311961492354106 2147483648 190050790112535161 0 (by decide +kernel)⟩

private def data193_8_s1 : {v : ℕ // Piece 3698160658676859375 190050790112535161 2147483648 544973396294540366 v} :=
  ⟨0, certify 3698160658676859375 190050790112535161 2147483648 544973396294540366 0 (by decide +kernel)⟩

private def data193_8_s2 : {v : ℕ // Piece 3698160658676859375 544973396294540366 1640297257 3020930122458287527 v} :=
  ⟨1, certify 3698160658676859375 544973396294540366 1640297257 3020930122458287527 1 (by decide +kernel)⟩

private def data193_8 : Record := (3698160658676859375, 193311961492354106, 5935264553, 3020930122458287527, 1)

private def data193_8_cert : {o : Record // Valid o} :=
  ⟨data193_8, finish data193_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_8_s0.property data193_8_s1.property) data193_8_s2.property) (by decide +kernel)⟩

private def data193_9_s0 : {v : ℕ // Piece 3698160658676859375 1023908464677880567 2147483648 1199161975273824577 v} :=
  ⟨0, certify 3698160658676859375 1023908464677880567 2147483648 1199161975273824577 0 (by decide +kernel)⟩

private def data193_9_s1 : {v : ℕ // Piece 3698160658676859375 1199161975273824577 2147483648 2503788856870477012 v} :=
  ⟨0, certify 3698160658676859375 1199161975273824577 2147483648 2503788856870477012 0 (by decide +kernel)⟩

private def data193_9_s2 : {v : ℕ // Piece 3698160658676859375 2503788856870477012 1640297257 1115372799894076214 v} :=
  ⟨1, certify 3698160658676859375 2503788856870477012 1640297257 1115372799894076214 1 (by decide +kernel)⟩

private def data193_9 : Record := (3698160658676859375, 1023908464677880567, 5935264553, 1115372799894076214, 1)

private def data193_9_cert : {o : Record // Valid o} :=
  ⟨data193_9, finish data193_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_9_s0.property data193_9_s1.property) data193_9_s2.property) (by decide +kernel)⟩

private def data193_10_s0 : {v : ℕ // Piece 3698160658676859375 3228931256577748044 2147483648 1237652590087422114 v} :=
  ⟨1, certify 3698160658676859375 3228931256577748044 2147483648 1237652590087422114 1 (by decide +kernel)⟩

private def data193_10_s1 : {v : ℕ // Piece 3698160658676859375 1237652590087422114 2147483648 1604091036952457034 v} :=
  ⟨0, certify 3698160658676859375 1237652590087422114 2147483648 1604091036952457034 0 (by decide +kernel)⟩

private def data193_10_s2 : {v : ℕ // Piece 3698160658676859375 1604091036952457034 1640297257 3013848733662748398 v} :=
  ⟨1, certify 3698160658676859375 1604091036952457034 1640297257 3013848733662748398 1 (by decide +kernel)⟩

private def data193_10 : Record := (3698160658676859375, 3228931256577748044, 5935264553, 3013848733662748398, 0)

private def data193_10_cert : {o : Record // Valid o} :=
  ⟨data193_10, finish data193_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_10_s0.property data193_10_s1.property) data193_10_s2.property) (by decide +kernel)⟩

private def data193_11_s0 : {v : ℕ // Piece 3698160658676859375 333078440499953733 2147483648 3250642783176401223 v} :=
  ⟨0, certify 3698160658676859375 333078440499953733 2147483648 3250642783176401223 0 (by decide +kernel)⟩

private def data193_11_s1 : {v : ℕ // Piece 3698160658676859375 3250642783176401223 2147483648 3600722237813479038 v} :=
  ⟨0, certify 3698160658676859375 3250642783176401223 2147483648 3600722237813479038 0 (by decide +kernel)⟩

private def data193_11_s2 : {v : ℕ // Piece 3698160658676859375 3600722237813479038 1640297257 1866155078526002511 v} :=
  ⟨1, certify 3698160658676859375 3600722237813479038 1640297257 1866155078526002511 1 (by decide +kernel)⟩

private def data193_11 : Record := (3698160658676859375, 333078440499953733, 5935264553, 1866155078526002511, 1)

private def data193_11_cert : {o : Record // Valid o} :=
  ⟨data193_11, finish data193_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_11_s0.property data193_11_s1.property) data193_11_s2.property) (by decide +kernel)⟩

private def data193_12_s0 : {v : ℕ // Piece 3698160658676859375 1324736888224629346 2147483648 2230265956679804476 v} :=
  ⟨0, certify 3698160658676859375 1324736888224629346 2147483648 2230265956679804476 0 (by decide +kernel)⟩

private def data193_12_s1 : {v : ℕ // Piece 3698160658676859375 2230265956679804476 2147483648 2586895898534841631 v} :=
  ⟨1, certify 3698160658676859375 2230265956679804476 2147483648 2586895898534841631 1 (by decide +kernel)⟩

private def data193_12_s2 : {v : ℕ // Piece 3698160658676859375 2586895898534841631 1640297257 2558807309832588107 v} :=
  ⟨0, certify 3698160658676859375 2586895898534841631 1640297257 2558807309832588107 0 (by decide +kernel)⟩

private def data193_12 : Record := (3698160658676859375, 1324736888224629346, 5935264553, 2558807309832588107, 1)

private def data193_12_cert : {o : Record // Valid o} :=
  ⟨data193_12, finish data193_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_12_s0.property data193_12_s1.property) data193_12_s2.property) (by decide +kernel)⟩

private def data193_13_s0 : {v : ℕ // Piece 3698160658676859375 1007641805991948122 2147483648 226201210282483157 v} :=
  ⟨0, certify 3698160658676859375 1007641805991948122 2147483648 226201210282483157 0 (by decide +kernel)⟩

private def data193_13_s1 : {v : ℕ // Piece 3698160658676859375 226201210282483157 2147483648 187289974916013617 v} :=
  ⟨1, certify 3698160658676859375 226201210282483157 2147483648 187289974916013617 1 (by decide +kernel)⟩

private def data193_13_s2 : {v : ℕ // Piece 3698160658676859375 187289974916013617 1640297257 1400368829756318899 v} :=
  ⟨0, certify 3698160658676859375 187289974916013617 1640297257 1400368829756318899 0 (by decide +kernel)⟩

private def data193_13 : Record := (3698160658676859375, 1007641805991948122, 5935264553, 1400368829756318899, 1)

private def data193_13_cert : {o : Record // Valid o} :=
  ⟨data193_13, finish data193_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_13_s0.property data193_13_s1.property) data193_13_s2.property) (by decide +kernel)⟩

private def data193_14_s0 : {v : ℕ // Piece 3698160658676859375 2444628868071580679 2147483648 3551382144645325049 v} :=
  ⟨1, certify 3698160658676859375 2444628868071580679 2147483648 3551382144645325049 1 (by decide +kernel)⟩

private def data193_14_s1 : {v : ℕ // Piece 3698160658676859375 3551382144645325049 2147483648 2266044334525651769 v} :=
  ⟨1, certify 3698160658676859375 3551382144645325049 2147483648 2266044334525651769 1 (by decide +kernel)⟩

private def data193_14_s2 : {v : ℕ // Piece 3698160658676859375 2266044334525651769 1640297257 1763521264001694193 v} :=
  ⟨1, certify 3698160658676859375 2266044334525651769 1640297257 1763521264001694193 1 (by decide +kernel)⟩

private def data193_14 : Record := (3698160658676859375, 2444628868071580679, 5935264553, 1763521264001694193, 1)

private def data193_14_cert : {o : Record // Valid o} :=
  ⟨data193_14, finish data193_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_14_s0.property data193_14_s1.property) data193_14_s2.property) (by decide +kernel)⟩

private def data193_15_s0 : {v : ℕ // Piece 3698160658676859375 358186906388666053 2147483648 294784667796746893 v} :=
  ⟨1, certify 3698160658676859375 358186906388666053 2147483648 294784667796746893 1 (by decide +kernel)⟩

private def data193_15_s1 : {v : ℕ // Piece 3698160658676859375 294784667796746893 2147483648 2158728550691871058 v} :=
  ⟨0, certify 3698160658676859375 294784667796746893 2147483648 2158728550691871058 0 (by decide +kernel)⟩

private def data193_15_s2 : {v : ℕ // Piece 3698160658676859375 2158728550691871058 1640297257 2979554579522114576 v} :=
  ⟨1, certify 3698160658676859375 2158728550691871058 1640297257 2979554579522114576 1 (by decide +kernel)⟩

private def data193_15 : Record := (3698160658676859375, 358186906388666053, 5935264553, 2979554579522114576, 0)

private def data193_15_cert : {o : Record // Valid o} :=
  ⟨data193_15, finish data193_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_15_s0.property data193_15_s1.property) data193_15_s2.property) (by decide +kernel)⟩

private def data193_16_s0 : {v : ℕ // Piece 3698160658676859375 793001685378080601 2147483648 1827096271435135881 v} :=
  ⟨1, certify 3698160658676859375 793001685378080601 2147483648 1827096271435135881 1 (by decide +kernel)⟩

private def data193_16_s1 : {v : ℕ // Piece 3698160658676859375 1827096271435135881 2147483648 1419273162137482686 v} :=
  ⟨0, certify 3698160658676859375 1827096271435135881 2147483648 1419273162137482686 0 (by decide +kernel)⟩

private def data193_16_s2 : {v : ℕ // Piece 3698160658676859375 1419273162137482686 1640297257 2744639088018008067 v} :=
  ⟨1, certify 3698160658676859375 1419273162137482686 1640297257 2744639088018008067 1 (by decide +kernel)⟩

private def data193_16 : Record := (3698160658676859375, 793001685378080601, 5935264553, 2744639088018008067, 0)

private def data193_16_cert : {o : Record // Valid o} :=
  ⟨data193_16, finish data193_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_16_s0.property data193_16_s1.property) data193_16_s2.property) (by decide +kernel)⟩

private def data193_17_s0 : {v : ℕ // Piece 3698160658676859375 1286848232405447157 2147483648 1952820230922866367 v} :=
  ⟨1, certify 3698160658676859375 1286848232405447157 2147483648 1952820230922866367 1 (by decide +kernel)⟩

private def data193_17_s1 : {v : ℕ // Piece 3698160658676859375 1952820230922866367 2147483648 1461630880310621877 v} :=
  ⟨1, certify 3698160658676859375 1952820230922866367 2147483648 1461630880310621877 1 (by decide +kernel)⟩

private def data193_17_s2 : {v : ℕ // Piece 3698160658676859375 1461630880310621877 1640297257 1237760542079786619 v} :=
  ⟨1, certify 3698160658676859375 1461630880310621877 1640297257 1237760542079786619 1 (by decide +kernel)⟩

private def data193_17 : Record := (3698160658676859375, 1286848232405447157, 5935264553, 1237760542079786619, 1)

private def data193_17_cert : {o : Record // Valid o} :=
  ⟨data193_17, finish data193_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_17_s0.property data193_17_s1.property) data193_17_s2.property) (by decide +kernel)⟩

private def data193_18_s0 : {v : ℕ // Piece 3698160658676859375 571902261655653549 2147483648 370318831344038394 v} :=
  ⟨0, certify 3698160658676859375 571902261655653549 2147483648 370318831344038394 0 (by decide +kernel)⟩

private def data193_18_s1 : {v : ℕ // Piece 3698160658676859375 370318831344038394 2147483648 1056365525660710464 v} :=
  ⟨0, certify 3698160658676859375 370318831344038394 2147483648 1056365525660710464 0 (by decide +kernel)⟩

private def data193_18_s2 : {v : ℕ // Piece 3698160658676859375 1056365525660710464 1640297257 1340710990432831233 v} :=
  ⟨1, certify 3698160658676859375 1056365525660710464 1640297257 1340710990432831233 1 (by decide +kernel)⟩

private def data193_18 : Record := (3698160658676859375, 571902261655653549, 5935264553, 1340710990432831233, 1)

private def data193_18_cert : {o : Record // Valid o} :=
  ⟨data193_18, finish data193_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_18_s0.property data193_18_s1.property) data193_18_s2.property) (by decide +kernel)⟩

private def data193_19_s0 : {v : ℕ // Piece 3698160658676859375 406505390483023893 2147483648 395559407415504933 v} :=
  ⟨0, certify 3698160658676859375 406505390483023893 2147483648 395559407415504933 0 (by decide +kernel)⟩

private def data193_19_s1 : {v : ℕ // Piece 3698160658676859375 395559407415504933 2147483648 2328310839885250923 v} :=
  ⟨1, certify 3698160658676859375 395559407415504933 2147483648 2328310839885250923 1 (by decide +kernel)⟩

private def data193_19_s2 : {v : ℕ // Piece 3698160658676859375 2328310839885250923 1640297257 1231065829140416856 v} :=
  ⟨0, certify 3698160658676859375 2328310839885250923 1640297257 1231065829140416856 0 (by decide +kernel)⟩

private def data193_19 : Record := (3698160658676859375, 406505390483023893, 5935264553, 1231065829140416856, 1)

private def data193_19_cert : {o : Record // Valid o} :=
  ⟨data193_19, finish data193_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_19_s0.property data193_19_s1.property) data193_19_s2.property) (by decide +kernel)⟩

private def data193_20_s0 : {v : ℕ // Piece 3698160658676859375 2309288462473934475 2147483648 1346161838135396850 v} :=
  ⟨0, certify 3698160658676859375 2309288462473934475 2147483648 1346161838135396850 0 (by decide +kernel)⟩

private def data193_20_s1 : {v : ℕ // Piece 3698160658676859375 1346161838135396850 2147483648 1958214874618589850 v} :=
  ⟨0, certify 3698160658676859375 1346161838135396850 2147483648 1958214874618589850 0 (by decide +kernel)⟩

private def data193_20_s2 : {v : ℕ // Piece 3698160658676859375 1958214874618589850 1640297257 628763007410280450 v} :=
  ⟨1, certify 3698160658676859375 1958214874618589850 1640297257 628763007410280450 1 (by decide +kernel)⟩

private def data193_20 : Record := (3698160658676859375, 2309288462473934475, 5935264553, 628763007410280450, 1)

private def data193_20_cert : {o : Record // Valid o} :=
  ⟨data193_20, finish data193_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_20_s0.property data193_20_s1.property) data193_20_s2.property) (by decide +kernel)⟩

private def data193_21_s0 : {v : ℕ // Piece 3698160658676859375 1873748079928911375 2147483648 3098197330159971375 v} :=
  ⟨1, certify 3698160658676859375 1873748079928911375 2147483648 3098197330159971375 1 (by decide +kernel)⟩

private def data193_21_s1 : {v : ℕ // Piece 3698160658676859375 3098197330159971375 2147483648 497544533747706375 v} :=
  ⟨0, certify 3698160658676859375 3098197330159971375 2147483648 497544533747706375 0 (by decide +kernel)⟩

private def data193_21_s2 : {v : ℕ // Piece 3698160658676859375 497544533747706375 1640297257 2576791034942662125 v} :=
  ⟨0, certify 3698160658676859375 497544533747706375 1640297257 2576791034942662125 0 (by decide +kernel)⟩

private def data193_21 : Record := (3698160658676859375, 1873748079928911375, 5935264553, 2576791034942662125, 1)

private def data193_21_cert : {o : Record // Valid o} :=
  ⟨data193_21, finish data193_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_21_s0.property data193_21_s1.property) data193_21_s2.property) (by decide +kernel)⟩

private def data193_22_s0 : {v : ℕ // Piece 3698160658676859375 2589127613181388125 2147483648 2546895722064828750 v} :=
  ⟨1, certify 3698160658676859375 2589127613181388125 2147483648 2546895722064828750 1 (by decide +kernel)⟩

private def data193_22_s1 : {v : ℕ // Piece 3698160658676859375 2546895722064828750 2147483648 536646207264378750 v} :=
  ⟨1, certify 3698160658676859375 2546895722064828750 2147483648 536646207264378750 1 (by decide +kernel)⟩

private def data193_22_s2 : {v : ℕ // Piece 3698160658676859375 536646207264378750 1640297257 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 536646207264378750 1640297257 1682138752218973125 0 (by decide +kernel)⟩

private def data193_22 : Record := (3698160658676859375, 2589127613181388125, 5935264553, 1682138752218973125, 0)

private def data193_22_cert : {o : Record // Valid o} :=
  ⟨data193_22, finish data193_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_22_s0.property data193_22_s1.property) data193_22_s2.property) (by decide +kernel)⟩

private def data193_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data193_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data193_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 1640297257 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 1183411410776595000 1640297257 147926426347074375 0 (by decide +kernel)⟩

private def data193_23 : Record := (3698160658676859375, 443779279041223125, 5935264553, 147926426347074375, 0)

private def data193_23_cert : {o : Record // Valid o} :=
  ⟨data193_23, finish data193_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data193_23_s0.property data193_23_s1.property) data193_23_s2.property) (by decide +kernel)⟩


private def runs193 : List Record := [data193_0, data193_1, data193_2, data193_3, data193_4, data193_5, data193_6, data193_7, data193_8, data193_9, data193_10, data193_11, data193_12, data193_13, data193_14, data193_15, data193_16, data193_17, data193_18, data193_19, data193_20, data193_21, data193_22, data193_23]

private lemma cert193 : ∀ o ∈ runs193, Valid o :=
  valid_cons (o := data193_0) data193_0_cert.property (
    valid_cons (o := data193_1) data193_1_cert.property (
    valid_cons (o := data193_2) data193_2_cert.property (
    valid_cons (o := data193_3) data193_3_cert.property (
    valid_cons (o := data193_4) data193_4_cert.property (
    valid_cons (o := data193_5) data193_5_cert.property (
    valid_cons (o := data193_6) data193_6_cert.property (
    valid_cons (o := data193_7) data193_7_cert.property (
    valid_cons (o := data193_8) data193_8_cert.property (
    valid_cons (o := data193_9) data193_9_cert.property (
    valid_cons (o := data193_10) data193_10_cert.property (
    valid_cons (o := data193_11) data193_11_cert.property (
    valid_cons (o := data193_12) data193_12_cert.property (
    valid_cons (o := data193_13) data193_13_cert.property (
    valid_cons (o := data193_14) data193_14_cert.property (
    valid_cons (o := data193_15) data193_15_cert.property (
    valid_cons (o := data193_16) data193_16_cert.property (
    valid_cons (o := data193_17) data193_17_cert.property (
    valid_cons (o := data193_18) data193_18_cert.property (
    valid_cons (o := data193_19) data193_19_cert.property (
    valid_cons (o := data193_20) data193_20_cert.property (
    valid_cons (o := data193_21) data193_21_cert.property (
    valid_cons (o := data193_22) data193_22_cert.property (
    valid_cons (o := data193_23) data193_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row193 : Covered 193 25 17325 :=
  col25 193 (by decide) runs193 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert193 (by decide +kernel)

private def data198_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data198_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data198_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 1793387257 2193925942858587242 v} :=
  ⟨0, certify 3698160658676859375 902143351100857336 1793387257 2193925942858587242 0 (by decide +kernel)⟩

private def data198_0 : Record := (3698160658676859375, 1, 6088354553, 2193925942858587242, 1)

private def data198_0_cert : {o : Record // Valid o} :=
  ⟨data198_0, finish data198_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_0_s0.property data198_0_s1.property) data198_0_s2.property) (by decide +kernel)⟩

private def data198_1_s0 : {v : ℕ // Piece 3698160658676859375 3245309732140400657 2147483648 870226927963799867 v} :=
  ⟨0, certify 3698160658676859375 3245309732140400657 2147483648 870226927963799867 0 (by decide +kernel)⟩

private def data198_1_s1 : {v : ℕ // Piece 3698160658676859375 870226927963799867 2147483648 1883448774742138502 v} :=
  ⟨1, certify 3698160658676859375 870226927963799867 2147483648 1883448774742138502 1 (by decide +kernel)⟩

private def data198_1_s2 : {v : ℕ // Piece 3698160658676859375 1883448774742138502 1793387257 907496514624727369 v} :=
  ⟨0, certify 3698160658676859375 1883448774742138502 1793387257 907496514624727369 0 (by decide +kernel)⟩

private def data198_1 : Record := (3698160658676859375, 3245309732140400657, 6088354553, 907496514624727369, 1)

private def data198_1_cert : {o : Record // Valid o} :=
  ⟨data198_1, finish data198_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_1_s0.property data198_1_s1.property) data198_1_s2.property) (by decide +kernel)⟩

private def data198_2_s0 : {v : ℕ // Piece 3698160658676859375 540351241326630674 2147483648 935973847930985519 v} :=
  ⟨1, certify 3698160658676859375 540351241326630674 2147483648 935973847930985519 1 (by decide +kernel)⟩

private def data198_2_s1 : {v : ℕ // Piece 3698160658676859375 935973847930985519 2147483648 1734202189439040089 v} :=
  ⟨1, certify 3698160658676859375 935973847930985519 2147483648 1734202189439040089 1 (by decide +kernel)⟩

private def data198_2_s2 : {v : ℕ // Piece 3698160658676859375 1734202189439040089 1793387257 1381041838688526733 v} :=
  ⟨0, certify 3698160658676859375 1734202189439040089 1793387257 1381041838688526733 0 (by decide +kernel)⟩

private def data198_2 : Record := (3698160658676859375, 540351241326630674, 6088354553, 1381041838688526733, 0)

private def data198_2_cert : {o : Record // Valid o} :=
  ⟨data198_2, finish data198_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_2_s0.property data198_2_s1.property) data198_2_s2.property) (by decide +kernel)⟩

private def data198_3_s0 : {v : ℕ // Piece 3698160658676859375 1786164904848844393 2147483648 1336206950669002933 v} :=
  ⟨0, certify 3698160658676859375 1786164904848844393 2147483648 1336206950669002933 0 (by decide +kernel)⟩

private def data198_3_s1 : {v : ℕ // Piece 3698160658676859375 1336206950669002933 2147483648 1586364318735376423 v} :=
  ⟨1, certify 3698160658676859375 1336206950669002933 2147483648 1586364318735376423 1 (by decide +kernel)⟩

private def data198_3_s2 : {v : ℕ // Piece 3698160658676859375 1586364318735376423 1793387257 789718029597924731 v} :=
  ⟨1, certify 3698160658676859375 1586364318735376423 1793387257 789718029597924731 1 (by decide +kernel)⟩

private def data198_3 : Record := (3698160658676859375, 1786164904848844393, 6088354553, 789718029597924731, 0)

private def data198_3_cert : {o : Record // Valid o} :=
  ⟨data198_3, finish data198_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_3_s0.property data198_3_s1.property) data198_3_s2.property) (by decide +kernel)⟩

private def data198_4_s0 : {v : ℕ // Piece 3698160658676859375 1863380410237453971 2147483648 903011097515289726 v} :=
  ⟨1, certify 3698160658676859375 1863380410237453971 2147483648 903011097515289726 1 (by decide +kernel)⟩

private def data198_4_s1 : {v : ℕ // Piece 3698160658676859375 903011097515289726 2147483648 3211079966134884381 v} :=
  ⟨0, certify 3698160658676859375 903011097515289726 2147483648 3211079966134884381 0 (by decide +kernel)⟩

private def data198_4_s2 : {v : ℕ // Piece 3698160658676859375 3211079966134884381 1793387257 1554529518576634857 v} :=
  ⟨1, certify 3698160658676859375 3211079966134884381 1793387257 1554529518576634857 1 (by decide +kernel)⟩

private def data198_4 : Record := (3698160658676859375, 1863380410237453971, 6088354553, 1554529518576634857, 0)

private def data198_4_cert : {o : Record // Valid o} :=
  ⟨data198_4, finish data198_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_4_s0.property data198_4_s1.property) data198_4_s2.property) (by decide +kernel)⟩

private def data198_5_s0 : {v : ℕ // Piece 3698160658676859375 3062865669321507747 2147483648 2549610117113081532 v} :=
  ⟨0, certify 3698160658676859375 3062865669321507747 2147483648 2549610117113081532 0 (by decide +kernel)⟩

private def data198_5_s1 : {v : ℕ // Piece 3698160658676859375 2549610117113081532 2147483648 2065266364240016367 v} :=
  ⟨1, certify 3698160658676859375 2549610117113081532 2147483648 2065266364240016367 1 (by decide +kernel)⟩

private def data198_5_s2 : {v : ℕ // Piece 3698160658676859375 2065266364240016367 1793387257 560036161889801274 v} :=
  ⟨0, certify 3698160658676859375 2065266364240016367 1793387257 560036161889801274 0 (by decide +kernel)⟩

private def data198_5 : Record := (3698160658676859375, 3062865669321507747, 6088354553, 560036161889801274, 1)

private def data198_5_cert : {o : Record // Valid o} :=
  ⟨data198_5, finish data198_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_5_s0.property data198_5_s1.property) data198_5_s2.property) (by decide +kernel)⟩

private def data198_6_s0 : {v : ℕ // Piece 3698160658676859375 1489585247965274554 2147483648 3098789482036257049 v} :=
  ⟨1, certify 3698160658676859375 1489585247965274554 2147483648 3098789482036257049 1 (by decide +kernel)⟩

private def data198_6_s1 : {v : ℕ // Piece 3698160658676859375 3098789482036257049 2147483648 2225543989376371894 v} :=
  ⟨1, certify 3698160658676859375 3098789482036257049 2147483648 2225543989376371894 1 (by decide +kernel)⟩

private def data198_6_s2 : {v : ℕ // Piece 3698160658676859375 2225543989376371894 1793387257 609171406259968193 v} :=
  ⟨1, certify 3698160658676859375 2225543989376371894 1793387257 609171406259968193 1 (by decide +kernel)⟩

private def data198_6 : Record := (3698160658676859375, 1489585247965274554, 6088354553, 609171406259968193, 1)

private def data198_6_cert : {o : Record // Valid o} :=
  ⟨data198_6, finish data198_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_6_s0.property data198_6_s1.property) data198_6_s2.property) (by decide +kernel)⟩

private def data198_7_s0 : {v : ℕ // Piece 3698160658676859375 2109441462773508803 2147483648 3048044760842950268 v} :=
  ⟨1, certify 3698160658676859375 2109441462773508803 2147483648 3048044760842950268 1 (by decide +kernel)⟩

private def data198_7_s1 : {v : ℕ // Piece 3698160658676859375 3048044760842950268 2147483648 404418786781144433 v} :=
  ⟨0, certify 3698160658676859375 3048044760842950268 2147483648 404418786781144433 0 (by decide +kernel)⟩

private def data198_7_s2 : {v : ℕ // Piece 3698160658676859375 404418786781144433 1793387257 2973774681644178826 v} :=
  ⟨1, certify 3698160658676859375 404418786781144433 1793387257 2973774681644178826 1 (by decide +kernel)⟩

private def data198_7 : Record := (3698160658676859375, 2109441462773508803, 6088354553, 2973774681644178826, 0)

private def data198_7_cert : {o : Record // Valid o} :=
  ⟨data198_7, finish data198_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_7_s0.property data198_7_s1.property) data198_7_s2.property) (by decide +kernel)⟩

private def data198_8_s0 : {v : ℕ // Piece 3698160658676859375 236421206136444731 2147483648 3186537726223953911 v} :=
  ⟨0, certify 3698160658676859375 236421206136444731 2147483648 3186537726223953911 0 (by decide +kernel)⟩

private def data198_8_s1 : {v : ℕ // Piece 3698160658676859375 3186537726223953911 2147483648 3251899851696459116 v} :=
  ⟨0, certify 3698160658676859375 3186537726223953911 2147483648 3251899851696459116 0 (by decide +kernel)⟩

private def data198_8_s2 : {v : ℕ // Piece 3698160658676859375 3251899851696459116 1793387257 680733872031878152 v} :=
  ⟨0, certify 3698160658676859375 3251899851696459116 1793387257 680733872031878152 0 (by decide +kernel)⟩

private def data198_8 : Record := (3698160658676859375, 236421206136444731, 6088354553, 680733872031878152, 0)

private def data198_8_cert : {o : Record // Valid o} :=
  ⟨data198_8, finish data198_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_8_s0.property data198_8_s1.property) data198_8_s2.property) (by decide +kernel)⟩

private def data198_9_s0 : {v : ℕ // Piece 3698160658676859375 86966851535971192 2147483648 275445480241243327 v} :=
  ⟨0, certify 3698160658676859375 86966851535971192 2147483648 275445480241243327 0 (by decide +kernel)⟩

private def data198_9_s1 : {v : ℕ // Piece 3698160658676859375 275445480241243327 2147483648 624383563726973887 v} :=
  ⟨0, certify 3698160658676859375 275445480241243327 2147483648 624383563726973887 0 (by decide +kernel)⟩

private def data198_9_s2 : {v : ℕ // Piece 3698160658676859375 624383563726973887 1793387257 2598674204682404339 v} :=
  ⟨1, certify 3698160658676859375 624383563726973887 1793387257 2598674204682404339 1 (by decide +kernel)⟩

private def data198_9 : Record := (3698160658676859375, 86966851535971192, 6088354553, 2598674204682404339, 1)

private def data198_9_cert : {o : Record // Valid o} :=
  ⟨data198_9, finish data198_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_9_s0.property data198_9_s1.property) data198_9_s2.property) (by decide +kernel)⟩

private def data198_10_s0 : {v : ℕ // Piece 3698160658676859375 1145627124934638669 2147483648 3662721616029484614 v} :=
  ⟨0, certify 3698160658676859375 1145627124934638669 2147483648 3662721616029484614 0 (by decide +kernel)⟩

private def data198_10_s1 : {v : ℕ // Piece 3698160658676859375 3662721616029484614 2147483648 2899456552818753909 v} :=
  ⟨0, certify 3698160658676859375 3662721616029484614 2147483648 2899456552818753909 0 (by decide +kernel)⟩

private def data198_10_s2 : {v : ℕ // Piece 3698160658676859375 2899456552818753909 1793387257 987343004004964023 v} :=
  ⟨0, certify 3698160658676859375 2899456552818753909 1793387257 987343004004964023 0 (by decide +kernel)⟩

private def data198_10 : Record := (3698160658676859375, 1145627124934638669, 6088354553, 987343004004964023, 0)

private def data198_10_cert : {o : Record // Valid o} :=
  ⟨data198_10, finish data198_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_10_s0.property data198_10_s1.property) data198_10_s2.property) (by decide +kernel)⟩

private def data198_11_s0 : {v : ℕ // Piece 3698160658676859375 367602959353778733 2147483648 833648039869507473 v} :=
  ⟨0, certify 3698160658676859375 367602959353778733 2147483648 833648039869507473 0 (by decide +kernel)⟩

private def data198_11_s1 : {v : ℕ // Piece 3698160658676859375 833648039869507473 2147483648 1799739574862132163 v} :=
  ⟨0, certify 3698160658676859375 833648039869507473 2147483648 1799739574862132163 0 (by decide +kernel)⟩

private def data198_11_s2 : {v : ℕ // Piece 3698160658676859375 1799739574862132163 1793387257 690094049182802511 v} :=
  ⟨0, certify 3698160658676859375 1799739574862132163 1793387257 690094049182802511 0 (by decide +kernel)⟩

private def data198_11 : Record := (3698160658676859375, 367602959353778733, 6088354553, 690094049182802511, 0)

private def data198_11_cert : {o : Record // Valid o} :=
  ⟨data198_11, finish data198_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_11_s0.property data198_11_s1.property) data198_11_s2.property) (by decide +kernel)⟩

private def data198_12_s0 : {v : ℕ // Piece 3698160658676859375 3525257329847257471 2147483648 2156762142345854476 v} :=
  ⟨1, certify 3698160658676859375 3525257329847257471 2147483648 2156762142345854476 1 (by decide +kernel)⟩

private def data198_12_s1 : {v : ℕ // Piece 3698160658676859375 2156762142345854476 2147483648 813616377728297881 v} :=
  ⟨1, certify 3698160658676859375 2156762142345854476 2147483648 813616377728297881 1 (by decide +kernel)⟩

private def data198_12_s2 : {v : ℕ // Piece 3698160658676859375 813616377728297881 1793387257 3038763087393222482 v} :=
  ⟨0, certify 3698160658676859375 813616377728297881 1793387257 3038763087393222482 0 (by decide +kernel)⟩

private def data198_12 : Record := (3698160658676859375, 3525257329847257471, 6088354553, 3038763087393222482, 0)

private def data198_12_cert : {o : Record // Valid o} :=
  ⟨data198_12, finish data198_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_12_s0.property data198_12_s1.property) data198_12_s2.property) (by decide +kernel)⟩

private def data198_13_s0 : {v : ℕ // Piece 3698160658676859375 932142622960801247 2147483648 193161616970758157 v} :=
  ⟨0, certify 3698160658676859375 932142622960801247 2147483648 193161616970758157 0 (by decide +kernel)⟩

private def data198_13_s1 : {v : ℕ // Piece 3698160658676859375 193161616970758157 2147483648 2341267281578444867 v} :=
  ⟨0, certify 3698160658676859375 193161616970758157 2147483648 2341267281578444867 0 (by decide +kernel)⟩

private def data198_13_s2 : {v : ℕ // Piece 3698160658676859375 2341267281578444867 1793387257 1134149522411703274 v} :=
  ⟨0, certify 3698160658676859375 2341267281578444867 1793387257 1134149522411703274 0 (by decide +kernel)⟩

private def data198_13 : Record := (3698160658676859375, 932142622960801247, 6088354553, 1134149522411703274, 0)

private def data198_13_cert : {o : Record // Valid o} :=
  ⟨data198_13, finish data198_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_13_s0.property data198_13_s1.property) data198_13_s2.property) (by decide +kernel)⟩

private def data198_14_s0 : {v : ℕ // Piece 3698160658676859375 3450109075766043179 2147483648 1118331643914475049 v} :=
  ⟨1, certify 3698160658676859375 3450109075766043179 2147483648 1118331643914475049 1 (by decide +kernel)⟩

private def data198_14_s1 : {v : ℕ // Piece 3698160658676859375 1118331643914475049 2147483648 535317211284911144 v} :=
  ⟨1, certify 3698160658676859375 1118331643914475049 2147483648 535317211284911144 1 (by decide +kernel)⟩

private def data198_14_s2 : {v : ℕ // Piece 3698160658676859375 535317211284911144 1793387257 3510164932896819193 v} :=
  ⟨1, certify 3698160658676859375 535317211284911144 1793387257 3510164932896819193 1 (by decide +kernel)⟩

private def data198_14 : Record := (3698160658676859375, 3450109075766043179, 6088354553, 3510164932896819193, 1)

private def data198_14_cert : {o : Record // Valid o} :=
  ⟨data198_14, finish data198_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_14_s0.property data198_14_s1.property) data198_14_s2.property) (by decide +kernel)⟩

private def data198_15_s0 : {v : ℕ // Piece 3698160658676859375 2528730413630150428 2147483648 908244532376809393 v} :=
  ⟨0, certify 3698160658676859375 2528730413630150428 2147483648 908244532376809393 0 (by decide +kernel)⟩

private def data198_15_s1 : {v : ℕ // Piece 3698160658676859375 908244532376809393 2147483648 2595389467915652308 v} :=
  ⟨1, certify 3698160658676859375 908244532376809393 2147483648 2595389467915652308 1 (by decide +kernel)⟩

private def data198_15_s2 : {v : ℕ // Piece 3698160658676859375 2595389467915652308 1793387257 3537932987274905201 v} :=
  ⟨1, certify 3698160658676859375 2595389467915652308 1793387257 3537932987274905201 1 (by decide +kernel)⟩

private def data198_15 : Record := (3698160658676859375, 2528730413630150428, 6088354553, 3537932987274905201, 0)

private def data198_15_cert : {o : Record // Valid o} :=
  ⟨data198_15, finish data198_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_15_s0.property data198_15_s1.property) data198_15_s2.property) (by decide +kernel)⟩

private def data198_16_s0 : {v : ℕ // Piece 3698160658676859375 35828870676652476 2147483648 1420737116054832756 v} :=
  ⟨0, certify 3698160658676859375 35828870676652476 2147483648 1420737116054832756 0 (by decide +kernel)⟩

private def data198_16_s1 : {v : ℕ // Piece 3698160658676859375 1420737116054832756 2147483648 1743775797009523311 v} :=
  ⟨0, certify 3698160658676859375 1420737116054832756 2147483648 1743775797009523311 0 (by decide +kernel)⟩

private def data198_16_s2 : {v : ℕ // Piece 3698160658676859375 1743775797009523311 1793387257 2399254687710186192 v} :=
  ⟨0, certify 3698160658676859375 1743775797009523311 1793387257 2399254687710186192 0 (by decide +kernel)⟩

private def data198_16 : Record := (3698160658676859375, 35828870676652476, 6088354553, 2399254687710186192, 0)

private def data198_16_cert : {o : Record // Valid o} :=
  ⟨data198_16, finish data198_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_16_s0.property data198_16_s1.property) data198_16_s2.property) (by decide +kernel)⟩

private def data198_17_s0 : {v : ℕ // Piece 3698160658676859375 2183928875526609657 2147483648 229239311853481992 v} :=
  ⟨0, certify 3698160658676859375 2183928875526609657 2147483648 229239311853481992 0 (by decide +kernel)⟩

private def data198_17_s1 : {v : ℕ // Piece 3698160658676859375 229239311853481992 2147483648 3039457076638253127 v} :=
  ⟨1, certify 3698160658676859375 229239311853481992 2147483648 3039457076638253127 1 (by decide +kernel)⟩

private def data198_17_s2 : {v : ℕ // Piece 3698160658676859375 3039457076638253127 1793387257 828060304229758494 v} :=
  ⟨1, certify 3698160658676859375 3039457076638253127 1793387257 828060304229758494 1 (by decide +kernel)⟩

private def data198_17 : Record := (3698160658676859375, 2183928875526609657, 6088354553, 828060304229758494, 0)

private def data198_17_cert : {o : Record // Valid o} :=
  ⟨data198_17, finish data198_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_17_s0.property data198_17_s1.property) data198_17_s2.property) (by decide +kernel)⟩

private def data198_18_s0 : {v : ℕ // Piece 3698160658676859375 2369404630367703549 2147483648 29528419432088394 v} :=
  ⟨1, certify 3698160658676859375 2369404630367703549 2147483648 29528419432088394 1 (by decide +kernel)⟩

private def data198_18_s1 : {v : ℕ // Piece 3698160658676859375 29528419432088394 2147483648 2248296696735104214 v} :=
  ⟨1, certify 3698160658676859375 29528419432088394 2147483648 2248296696735104214 1 (by decide +kernel)⟩

private def data198_18_s2 : {v : ℕ // Piece 3698160658676859375 2248296696735104214 1793387257 3240534009780209358 v} :=
  ⟨1, certify 3698160658676859375 2248296696735104214 1793387257 3240534009780209358 1 (by decide +kernel)⟩

private def data198_18 : Record := (3698160658676859375, 2369404630367703549, 6088354553, 3240534009780209358, 1)

private def data198_18_cert : {o : Record // Valid o} :=
  ⟨data198_18, finish data198_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_18_s0.property data198_18_s1.property) data198_18_s2.property) (by decide +kernel)⟩

private def data198_19_s0 : {v : ℕ // Piece 3698160658676859375 1473145968942730143 2147483648 2846661034267508058 v} :=
  ⟨0, certify 3698160658676859375 1473145968942730143 2147483648 2846661034267508058 0 (by decide +kernel)⟩

private def data198_19_s1 : {v : ℕ // Piece 3698160658676859375 2846661034267508058 2147483648 2248542495920566548 v} :=
  ⟨1, certify 3698160658676859375 2846661034267508058 2147483648 2248542495920566548 1 (by decide +kernel)⟩

private def data198_19_s2 : {v : ℕ // Piece 3698160658676859375 2248542495920566548 1793387257 1502528779805573106 v} :=
  ⟨1, certify 3698160658676859375 2248542495920566548 1793387257 1502528779805573106 1 (by decide +kernel)⟩

private def data198_19 : Record := (3698160658676859375, 1473145968942730143, 6088354553, 1502528779805573106, 0)

private def data198_19_cert : {o : Record // Valid o} :=
  ⟨data198_19, finish data198_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_19_s0.property data198_19_s1.property) data198_19_s2.property) (by decide +kernel)⟩

private def data198_20_s0 : {v : ℕ // Piece 3698160658676859375 3647809626907512600 2147483648 2329692990160693725 v} :=
  ⟨0, certify 3698160658676859375 3647809626907512600 2147483648 2329692990160693725 0 (by decide +kernel)⟩

private def data198_20_s1 : {v : ℕ // Piece 3698160658676859375 2329692990160693725 2147483648 177000282946449225 v} :=
  ⟨0, certify 3698160658676859375 2329692990160693725 2147483648 177000282946449225 0 (by decide +kernel)⟩

private def data198_20_s2 : {v : ℕ // Piece 3698160658676859375 177000282946449225 1793387257 351035527114389825 v} :=
  ⟨0, certify 3698160658676859375 177000282946449225 1793387257 351035527114389825 0 (by decide +kernel)⟩

private def data198_20 : Record := (3698160658676859375, 3647809626907512600, 6088354553, 351035527114389825, 0)

private def data198_20_cert : {o : Record // Valid o} :=
  ⟨data198_20, finish data198_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_20_s0.property data198_20_s1.property) data198_20_s2.property) (by decide +kernel)⟩

private def data198_21_s0 : {v : ℕ // Piece 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 v} :=
  ⟨0, certify 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 0 (by decide +kernel)⟩

private def data198_21_s1 : {v : ℕ // Piece 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 v} :=
  ⟨1, certify 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 1 (by decide +kernel)⟩

private def data198_21_s2 : {v : ℕ // Piece 3698160658676859375 3201733157681378250 1793387257 3380739004220240250 v} :=
  ⟨0, certify 3698160658676859375 3201733157681378250 1793387257 3380739004220240250 0 (by decide +kernel)⟩

private def data198_21 : Record := (3698160658676859375, 1727575721878442625, 6088354553, 3380739004220240250, 1)

private def data198_21_cert : {o : Record // Valid o} :=
  ⟨data198_21, finish data198_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_21_s0.property data198_21_s1.property) data198_21_s2.property) (by decide +kernel)⟩

private def data198_22_s0 : {v : ℕ // Piece 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 v} :=
  ⟨0, certify 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 0 (by decide +kernel)⟩

private def data198_22_s1 : {v : ℕ // Piece 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 v} :=
  ⟨1, certify 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 1 (by decide +kernel)⟩

private def data198_22_s2 : {v : ℕ // Piece 3698160658676859375 1662173364252988125 1793387257 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 1662173364252988125 1793387257 1682138752218973125 0 (by decide +kernel)⟩

private def data198_22 : Record := (3698160658676859375, 2428338019325872500, 6088354553, 1682138752218973125, 1)

private def data198_22_cert : {o : Record // Valid o} :=
  ⟨data198_22, finish data198_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_22_s0.property data198_22_s1.property) data198_22_s2.property) (by decide +kernel)⟩

private def data198_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data198_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data198_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 1793387257 147926426347074375 v} :=
  ⟨0, certify 3698160658676859375 1183411410776595000 1793387257 147926426347074375 0 (by decide +kernel)⟩

private def data198_23 : Record := (3698160658676859375, 443779279041223125, 6088354553, 147926426347074375, 0)

private def data198_23_cert : {o : Record // Valid o} :=
  ⟨data198_23, finish data198_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data198_23_s0.property data198_23_s1.property) data198_23_s2.property) (by decide +kernel)⟩


private def runs198 : List Record := [data198_0, data198_1, data198_2, data198_3, data198_4, data198_5, data198_6, data198_7, data198_8, data198_9, data198_10, data198_11, data198_12, data198_13, data198_14, data198_15, data198_16, data198_17, data198_18, data198_19, data198_20, data198_21, data198_22, data198_23]

private lemma cert198 : ∀ o ∈ runs198, Valid o :=
  valid_cons (o := data198_0) data198_0_cert.property (
    valid_cons (o := data198_1) data198_1_cert.property (
    valid_cons (o := data198_2) data198_2_cert.property (
    valid_cons (o := data198_3) data198_3_cert.property (
    valid_cons (o := data198_4) data198_4_cert.property (
    valid_cons (o := data198_5) data198_5_cert.property (
    valid_cons (o := data198_6) data198_6_cert.property (
    valid_cons (o := data198_7) data198_7_cert.property (
    valid_cons (o := data198_8) data198_8_cert.property (
    valid_cons (o := data198_9) data198_9_cert.property (
    valid_cons (o := data198_10) data198_10_cert.property (
    valid_cons (o := data198_11) data198_11_cert.property (
    valid_cons (o := data198_12) data198_12_cert.property (
    valid_cons (o := data198_13) data198_13_cert.property (
    valid_cons (o := data198_14) data198_14_cert.property (
    valid_cons (o := data198_15) data198_15_cert.property (
    valid_cons (o := data198_16) data198_16_cert.property (
    valid_cons (o := data198_17) data198_17_cert.property (
    valid_cons (o := data198_18) data198_18_cert.property (
    valid_cons (o := data198_19) data198_19_cert.property (
    valid_cons (o := data198_20) data198_20_cert.property (
    valid_cons (o := data198_21) data198_21_cert.property (
    valid_cons (o := data198_22) data198_22_cert.property (
    valid_cons (o := data198_23) data198_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row198 : Covered 198 25 17325 :=
  col25 198 (by decide) runs198 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert198 (by decide +kernel)

private def data220_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data220_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data220_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data220_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 319499609 1381504617206400992 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 319499609 1381504617206400992 0 (by decide +kernel)⟩

private def data220_0 : Record := (3698160658676859375, 1, 6761950553, 1381504617206400992, 0)

private def data220_0_cert : {o : Record // Valid o} :=
  ⟨data220_0, finish data220_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_0_s0.property data220_0_s1.property) data220_0_s2.property) data220_0_s3.property) (by decide +kernel)⟩

private def data220_1_s0 : {v : ℕ // Piece 3698160658676859375 213992011282098782 2147483648 1466628710378988617 v} :=
  ⟨0, certify 3698160658676859375 213992011282098782 2147483648 1466628710378988617 0 (by decide +kernel)⟩

private def data220_1_s1 : {v : ℕ // Piece 3698160658676859375 1466628710378988617 2147483648 2937718067279224127 v} :=
  ⟨1, certify 3698160658676859375 1466628710378988617 2147483648 2937718067279224127 1 (by decide +kernel)⟩

private def data220_1_s2 : {v : ℕ // Piece 3698160658676859375 2937718067279224127 2147483648 3019497460776194312 v} :=
  ⟨1, certify 3698160658676859375 2937718067279224127 2147483648 3019497460776194312 1 (by decide +kernel)⟩

private def data220_1_s3 : {v : ℕ // Piece 3698160658676859375 3019497460776194312 319499609 334575117343994869 v} :=
  ⟨0, certify 3698160658676859375 3019497460776194312 319499609 334575117343994869 0 (by decide +kernel)⟩

private def data220_1 : Record := (3698160658676859375, 213992011282098782, 6761950553, 334575117343994869, 0)

private def data220_1_cert : {o : Record // Valid o} :=
  ⟨data220_1, finish data220_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_1_s0.property data220_1_s1.property) data220_1_s2.property) data220_1_s3.property) (by decide +kernel)⟩

private def data220_2_s0 : {v : ℕ // Piece 3698160658676859375 2186326239252013799 2147483648 715258227667096769 v} :=
  ⟨0, certify 3698160658676859375 2186326239252013799 2147483648 715258227667096769 0 (by decide +kernel)⟩

private def data220_2_s1 : {v : ℕ // Piece 3698160658676859375 715258227667096769 2147483648 703413282036410714 v} :=
  ⟨0, certify 3698160658676859375 715258227667096769 2147483648 703413282036410714 0 (by decide +kernel)⟩

private def data220_2_s2 : {v : ℕ // Piece 3698160658676859375 703413282036410714 2147483648 1917141678923813009 v} :=
  ⟨0, certify 3698160658676859375 703413282036410714 2147483648 1917141678923813009 0 (by decide +kernel)⟩

private def data220_2_s3 : {v : ℕ // Piece 3698160658676859375 1917141678923813009 319499609 3407399075792101108 v} :=
  ⟨1, certify 3698160658676859375 1917141678923813009 319499609 3407399075792101108 1 (by decide +kernel)⟩

private def data220_2 : Record := (3698160658676859375, 2186326239252013799, 6761950553, 3407399075792101108, 1)

private def data220_2_cert : {o : Record // Valid o} :=
  ⟨data220_2, finish data220_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_2_s0.property data220_2_s1.property) data220_2_s2.property) data220_2_s3.property) (by decide +kernel)⟩

private def data220_3_s0 : {v : ℕ // Piece 3698160658676859375 3072890010217046893 2147483648 1601535302688358558 v} :=
  ⟨0, certify 3698160658676859375 3072890010217046893 2147483648 1601535302688358558 0 (by decide +kernel)⟩

private def data220_3_s1 : {v : ℕ // Piece 3698160658676859375 1601535302688358558 2147483648 2943530579506947673 v} :=
  ⟨1, certify 3698160658676859375 1601535302688358558 2147483648 2943530579506947673 1 (by decide +kernel)⟩

private def data220_3_s2 : {v : ℕ // Piece 3698160658676859375 2943530579506947673 2147483648 1931476443032353363 v} :=
  ⟨0, certify 3698160658676859375 2943530579506947673 2147483648 1931476443032353363 0 (by decide +kernel)⟩

private def data220_3_s3 : {v : ℕ // Piece 3698160658676859375 1931476443032353363 319499609 585438678928155356 v} :=
  ⟨1, certify 3698160658676859375 1931476443032353363 319499609 585438678928155356 1 (by decide +kernel)⟩

private def data220_3 : Record := (3698160658676859375, 3072890010217046893, 6761950553, 585438678928155356, 0)

private def data220_3_cert : {o : Record // Valid o} :=
  ⟨data220_3, finish data220_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_3_s0.property data220_3_s1.property) data220_3_s2.property) data220_3_s3.property) (by decide +kernel)⟩

private def data220_4_s0 : {v : ℕ // Piece 3698160658676859375 919468927832312721 2147483648 3340275074471848476 v} :=
  ⟨1, certify 3698160658676859375 919468927832312721 2147483648 3340275074471848476 1 (by decide +kernel)⟩

private def data220_4_s1 : {v : ℕ // Piece 3698160658676859375 3340275074471848476 2147483648 2161506750624690006 v} :=
  ⟨0, certify 3698160658676859375 3340275074471848476 2147483648 2161506750624690006 0 (by decide +kernel)⟩

private def data220_4_s2 : {v : ℕ // Piece 3698160658676859375 2161506750624690006 2147483648 3563788164094879311 v} :=
  ⟨0, certify 3698160658676859375 2161506750624690006 2147483648 3563788164094879311 0 (by decide +kernel)⟩

private def data220_4_s3 : {v : ℕ // Piece 3698160658676859375 3563788164094879311 319499609 2787249738135587982 v} :=
  ⟨0, certify 3698160658676859375 3563788164094879311 319499609 2787249738135587982 0 (by decide +kernel)⟩

private def data220_4 : Record := (3698160658676859375, 919468927832312721, 6761950553, 2787249738135587982, 1)

private def data220_4_cert : {o : Record // Valid o} :=
  ⟨data220_4, finish data220_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_4_s0.property data220_4_s1.property) data220_4_s2.property) data220_4_s3.property) (by decide +kernel)⟩

private def data220_5_s0 : {v : ℕ // Piece 3698160658676859375 597425230203601497 2147483648 84169677995175282 v} :=
  ⟨1, certify 3698160658676859375 597425230203601497 2147483648 84169677995175282 1 (by decide +kernel)⟩

private def data220_5_s1 : {v : ℕ // Piece 3698160658676859375 84169677995175282 2147483648 3297986583798969492 v} :=
  ⟨1, certify 3698160658676859375 84169677995175282 2147483648 3297986583798969492 1 (by decide +kernel)⟩

private def data220_5_s2 : {v : ℕ // Piece 3698160658676859375 3297986583798969492 2147483648 3624819942937225002 v} :=
  ⟨1, certify 3698160658676859375 3297986583798969492 2147483648 3624819942937225002 1 (by decide +kernel)⟩

private def data220_5_s3 : {v : ℕ // Piece 3698160658676859375 3624819942937225002 319499609 179653922711610024 v} :=
  ⟨1, certify 3698160658676859375 3624819942937225002 319499609 179653922711610024 1 (by decide +kernel)⟩

private def data220_5 : Record := (3698160658676859375, 597425230203601497, 6761950553, 179653922711610024, 0)

private def data220_5_cert : {o : Record // Valid o} :=
  ⟨data220_5, finish data220_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_5_s0.property data220_5_s1.property) data220_5_s2.property) data220_5_s3.property) (by decide +kernel)⟩

private def data220_6_s0 : {v : ℕ // Piece 3698160658676859375 369570877051711429 2147483648 1133481246282268924 v} :=
  ⟨1, certify 3698160658676859375 369570877051711429 2147483648 1133481246282268924 1 (by decide +kernel)⟩

private def data220_6_s1 : {v : ℕ // Piece 3698160658676859375 1133481246282268924 2147483648 2056485216408286894 v} :=
  ⟨1, certify 3698160658676859375 1133481246282268924 2147483648 2056485216408286894 1 (by decide +kernel)⟩

private def data220_6_s2 : {v : ℕ // Piece 3698160658676859375 2056485216408286894 2147483648 1386047322556038964 v} :=
  ⟨1, certify 3698160658676859375 2056485216408286894 2147483648 1386047322556038964 1 (by decide +kernel)⟩

private def data220_6_s3 : {v : ℕ // Piece 3698160658676859375 1386047322556038964 319499609 2797543300791290693 v} :=
  ⟨1, certify 3698160658676859375 1386047322556038964 319499609 2797543300791290693 1 (by decide +kernel)⟩

private def data220_6 : Record := (3698160658676859375, 369570877051711429, 6761950553, 2797543300791290693, 0)

private def data220_6_cert : {o : Record // Valid o} :=
  ⟨data220_6, finish data220_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_6_s0.property data220_6_s1.property) data220_6_s2.property) data220_6_s3.property) (by decide +kernel)⟩

private def data220_7_s0 : {v : ℕ // Piece 3698160658676859375 1339284830363343803 2147483648 1890461773714257143 v} :=
  ⟨0, certify 3698160658676859375 1339284830363343803 2147483648 1890461773714257143 0 (by decide +kernel)⟩

private def data220_7_s1 : {v : ℕ // Piece 3698160658676859375 1890461773714257143 2147483648 3614187434661313808 v} :=
  ⟨1, certify 3698160658676859375 1890461773714257143 2147483648 3614187434661313808 1 (by decide +kernel)⟩

private def data220_7_s2 : {v : ℕ // Piece 3698160658676859375 3614187434661313808 2147483648 887510039515310423 v} :=
  ⟨0, certify 3698160658676859375 3614187434661313808 2147483648 887510039515310423 0 (by decide +kernel)⟩

private def data220_7_s3 : {v : ℕ // Piece 3698160658676859375 887510039515310423 319499609 2295191551258393201 v} :=
  ⟨1, certify 3698160658676859375 887510039515310423 319499609 2295191551258393201 1 (by decide +kernel)⟩

private def data220_7 : Record := (3698160658676859375, 1339284830363343803, 6761950553, 2295191551258393201, 0)

private def data220_7_cert : {o : Record // Valid o} :=
  ⟨data220_7, finish data220_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_7_s0.property data220_7_s1.property) data220_7_s2.property) data220_7_s3.property) (by decide +kernel)⟩

private def data220_8_s0 : {v : ℕ // Piece 3698160658676859375 1776734470956774731 2147483648 1803543041804480786 v} :=
  ⟨0, certify 3698160658676859375 1776734470956774731 2147483648 1803543041804480786 0 (by decide +kernel)⟩

private def data220_8_s1 : {v : ℕ // Piece 3698160658676859375 1803543041804480786 2147483648 530523214612979741 v} :=
  ⟨1, certify 3698160658676859375 1803543041804480786 2147483648 530523214612979741 1 (by decide +kernel)⟩

private def data220_8_s2 : {v : ℕ // Piece 3698160658676859375 530523214612979741 2147483648 524368960169021096 v} :=
  ⟨0, certify 3698160658676859375 530523214612979741 2147483648 524368960169021096 0 (by decide +kernel)⟩

private def data220_8_s3 : {v : ℕ // Piece 3698160658676859375 524368960169021096 319499609 1446194427415151902 v} :=
  ⟨1, certify 3698160658676859375 524368960169021096 319499609 1446194427415151902 1 (by decide +kernel)⟩

private def data220_8 : Record := (3698160658676859375, 1776734470956774731, 6761950553, 1446194427415151902, 0)

private def data220_8_cert : {o : Record // Valid o} :=
  ⟨data220_8, finish data220_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_8_s0.property data220_8_s1.property) data220_8_s2.property) data220_8_s3.property) (by decide +kernel)⟩

private def data220_9_s0 : {v : ℕ // Piece 3698160658676859375 3071323802125360567 2147483648 2449729143691892077 v} :=
  ⟨1, certify 3698160658676859375 3071323802125360567 2147483648 2449729143691892077 1 (by decide +kernel)⟩

private def data220_9_s1 : {v : ℕ // Piece 3698160658676859375 2449729143691892077 2147483648 2516902605564147637 v} :=
  ⟨1, certify 3698160658676859375 2449729143691892077 2147483648 2516902605564147637 1 (by decide +kernel)⟩

private def data220_9_s2 : {v : ℕ // Piece 3698160658676859375 2516902605564147637 2147483648 2126730020093117497 v} :=
  ⟨1, certify 3698160658676859375 2516902605564147637 2147483648 2126730020093117497 1 (by decide +kernel)⟩

private def data220_9_s3 : {v : ℕ // Piece 3698160658676859375 2126730020093117497 319499609 2950879981699248089 v} :=
  ⟨1, certify 3698160658676859375 2126730020093117497 319499609 2950879981699248089 1 (by decide +kernel)⟩

private def data220_9 : Record := (3698160658676859375, 3071323802125360567, 6761950553, 2950879981699248089, 0)

private def data220_9_cert : {o : Record // Valid o} :=
  ⟨data220_9, finish data220_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_9_s0.property data220_9_s1.property) data220_9_s2.property) data220_9_s3.property) (by decide +kernel)⟩

private def data220_10_s0 : {v : ℕ // Piece 3698160658676859375 1497832901951482419 2147483648 1373384065420000239 v} :=
  ⟨1, certify 3698160658676859375 1497832901951482419 2147483648 1373384065420000239 1 (by decide +kernel)⟩

private def data220_10_s1 : {v : ℕ // Piece 3698160658676859375 1373384065420000239 2147483648 1138427667734535159 v} :=
  ⟨0, certify 3698160658676859375 1373384065420000239 2147483648 1138427667734535159 0 (by decide +kernel)⟩

private def data220_10_s2 : {v : ℕ // Piece 3698160658676859375 1138427667734535159 2147483648 1365149099507481429 v} :=
  ⟨0, certify 3698160658676859375 1138427667734535159 2147483648 1365149099507481429 0 (by decide +kernel)⟩

private def data220_10_s3 : {v : ℕ // Piece 3698160658676859375 1365149099507481429 319499609 1107092968190690898 v} :=
  ⟨1, certify 3698160658676859375 1365149099507481429 319499609 1107092968190690898 1 (by decide +kernel)⟩

private def data220_10 : Record := (3698160658676859375, 1497832901951482419, 6761950553, 1107092968190690898, 0)

private def data220_10_cert : {o : Record // Valid o} :=
  ⟨data220_10, finish data220_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_10_s0.property data220_10_s1.property) data220_10_s2.property) data220_10_s3.property) (by decide +kernel)⟩

private def data220_11_s0 : {v : ℕ // Piece 3698160658676859375 2706249318745621233 2147483648 425089338529968723 v} :=
  ⟨0, certify 3698160658676859375 2706249318745621233 2147483648 425089338529968723 0 (by decide +kernel)⟩

private def data220_11_s1 : {v : ℕ // Piece 3698160658676859375 425089338529968723 2147483648 757210474892274663 v} :=
  ⟨0, certify 3698160658676859375 425089338529968723 2147483648 757210474892274663 0 (by decide +kernel)⟩

private def data220_11_s2 : {v : ℕ // Piece 3698160658676859375 757210474892274663 2147483648 2134614194161133178 v} :=
  ⟨1, certify 3698160658676859375 757210474892274663 2147483648 2134614194161133178 1 (by decide +kernel)⟩

private def data220_11_s3 : {v : ℕ // Piece 3698160658676859375 2134614194161133178 319499609 2718799324799822511 v} :=
  ⟨1, certify 3698160658676859375 2134614194161133178 319499609 2718799324799822511 1 (by decide +kernel)⟩

private def data220_11 : Record := (3698160658676859375, 2706249318745621233, 6761950553, 2718799324799822511, 0)

private def data220_11_cert : {o : Record // Valid o} :=
  ⟨data220_11, finish data220_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_11_s0.property data220_11_s1.property) data220_11_s2.property) data220_11_s3.property) (by decide +kernel)⟩

private def data220_12_s0 : {v : ℕ // Piece 3698160658676859375 3335066210258161846 2147483648 1543924090336546351 v} :=
  ⟨1, certify 3698160658676859375 3335066210258161846 2147483648 1543924090336546351 1 (by decide +kernel)⟩

private def data220_12_s1 : {v : ℕ // Piece 3698160658676859375 1543924090336546351 2147483648 2947983386450371006 v} :=
  ⟨1, certify 3698160658676859375 1543924090336546351 2147483648 2947983386450371006 1 (by decide +kernel)⟩

private def data220_12_s2 : {v : ℕ // Piece 3698160658676859375 2947983386450371006 2147483648 869598422329959061 v} :=
  ⟨0, certify 3698160658676859375 2947983386450371006 2147483648 869598422329959061 0 (by decide +kernel)⟩

private def data220_12_s3 : {v : ℕ // Piece 3698160658676859375 869598422329959061 319499609 648459880705576232 v} :=
  ⟨0, certify 3698160658676859375 869598422329959061 319499609 648459880705576232 0 (by decide +kernel)⟩

private def data220_12 : Record := (3698160658676859375, 3335066210258161846, 6761950553, 648459880705576232, 0)

private def data220_12_cert : {o : Record // Valid o} :=
  ⟨data220_12, finish data220_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_12_s0.property data220_12_s1.property) data220_12_s2.property) data220_12_s3.property) (by decide +kernel)⟩

private def data220_13_s0 : {v : ℕ // Piece 3698160658676859375 2979632206685386247 2147483648 2909842177027346282 v} :=
  ⟨1, certify 3698160658676859375 2979632206685386247 2147483648 2909842177027346282 1 (by decide +kernel)⟩

private def data220_13_s1 : {v : ℕ // Piece 3698160658676859375 2909842177027346282 2147483648 2557286824815442367 v} :=
  ⟨0, certify 3698160658676859375 2909842177027346282 2147483648 2557286824815442367 0 (by decide +kernel)⟩

private def data220_13_s2 : {v : ℕ // Piece 3698160658676859375 2557286824815442367 2147483648 1123490058717306002 v} :=
  ⟨0, certify 3698160658676859375 2557286824815442367 2147483648 1123490058717306002 0 (by decide +kernel)⟩

private def data220_13_s3 : {v : ℕ // Piece 3698160658676859375 1123490058717306002 319499609 927522133228488274 v} :=
  ⟨0, certify 3698160658676859375 1123490058717306002 319499609 927522133228488274 0 (by decide +kernel)⟩

private def data220_13 : Record := (3698160658676859375, 2979632206685386247, 6761950553, 927522133228488274, 1)

private def data220_13_cert : {o : Record // Valid o} :=
  ⟨data220_13, finish data220_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_13_s0.property data220_13_s1.property) data220_13_s2.property) data220_13_s3.property) (by decide +kernel)⟩

private def data220_14_s0 : {v : ℕ // Piece 3698160658676859375 284953159641340679 2147483648 735601366222838174 v} :=
  ⟨1, certify 3698160658676859375 284953159641340679 2147483648 735601366222838174 1 (by decide +kernel)⟩

private def data220_14_s1 : {v : ℕ // Piece 3698160658676859375 735601366222838174 2147483648 2406703906501074269 v} :=
  ⟨1, certify 3698160658676859375 735601366222838174 2147483648 2406703906501074269 1 (by decide +kernel)⟩

private def data220_14_s2 : {v : ℕ // Piece 3698160658676859375 2406703906501074269 2147483648 47712619120869464 v} :=
  ⟨1, certify 3698160658676859375 2406703906501074269 2147483648 47712619120869464 1 (by decide +kernel)⟩

private def data220_14_s3 : {v : ℕ // Piece 3698160658676859375 47712619120869464 319499609 1162126419451194193 v} :=
  ⟨1, certify 3698160658676859375 47712619120869464 319499609 1162126419451194193 1 (by decide +kernel)⟩

private def data220_14 : Record := (3698160658676859375, 284953159641340679, 6761950553, 1162126419451194193, 0)

private def data220_14_cert : {o : Record // Valid o} :=
  ⟨data220_14, finish data220_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_14_s0.property data220_14_s1.property) data220_14_s2.property) data220_14_s3.property) (by decide +kernel)⟩

private def data220_15_s0 : {v : ℕ // Piece 3698160658676859375 180691900184525428 2147483648 2610572454624887518 v} :=
  ⟨1, certify 3698160658676859375 180691900184525428 2147483648 2610572454624887518 1 (by decide +kernel)⟩

private def data220_15_s1 : {v : ℕ // Piece 3698160658676859375 2610572454624887518 2147483648 2008379839554246058 v} :=
  ⟨1, certify 3698160658676859375 2610572454624887518 2147483648 2008379839554246058 1 (by decide +kernel)⟩

private def data220_15_s2 : {v : ℕ // Piece 3698160658676859375 2008379839554246058 2147483648 894176563008100798 v} :=
  ⟨1, certify 3698160658676859375 2008379839554246058 2147483648 894176563008100798 1 (by decide +kernel)⟩

private def data220_15_s3 : {v : ℕ // Piece 3698160658676859375 894176563008100798 319499609 3390006560927830826 v} :=
  ⟨1, certify 3698160658676859375 894176563008100798 319499609 3390006560927830826 1 (by decide +kernel)⟩

private def data220_15 : Record := (3698160658676859375, 180691900184525428, 6761950553, 3390006560927830826, 0)

private def data220_15_cert : {o : Record // Valid o} :=
  ⟨data220_15, finish data220_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_15_s0.property data220_15_s1.property) data220_15_s2.property) data220_15_s3.property) (by decide +kernel)⟩

private def data220_16_s0 : {v : ℕ // Piece 3698160658676859375 627534576064949976 2147483648 1272810689707758381 v} :=
  ⟨1, certify 3698160658676859375 627534576064949976 2147483648 1272810689707758381 1 (by decide +kernel)⟩

private def data220_16_s1 : {v : ℕ // Piece 3698160658676859375 1272810689707758381 2147483648 856217238927077061 v} :=
  ⟨0, certify 3698160658676859375 1272810689707758381 2147483648 856217238927077061 0 (by decide +kernel)⟩

private def data220_16_s2 : {v : ℕ // Piece 3698160658676859375 856217238927077061 2147483648 372616108455036141 v} :=
  ⟨0, certify 3698160658676859375 856217238927077061 2147483648 372616108455036141 0 (by decide +kernel)⟩

private def data220_16_s3 : {v : ℕ // Piece 3698160658676859375 372616108455036141 319499609 1490563783006729317 v} :=
  ⟨0, certify 3698160658676859375 372616108455036141 319499609 1490563783006729317 0 (by decide +kernel)⟩

private def data220_16 : Record := (3698160658676859375, 627534576064949976, 6761950553, 1490563783006729317, 1)

private def data220_16_cert : {o : Record // Valid o} :=
  ⟨data220_16, finish data220_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_16_s0.property data220_16_s1.property) data220_16_s2.property) data220_16_s3.property) (by decide +kernel)⟩

private def data220_17_s0 : {v : ℕ // Piece 3698160658676859375 535605839087780907 2147483648 3547017731352150117 v} :=
  ⟨0, certify 3698160658676859375 535605839087780907 2147483648 3547017731352150117 0 (by decide +kernel)⟩

private def data220_17_s1 : {v : ℕ // Piece 3698160658676859375 3547017731352150117 2147483648 1813780972619636877 v} :=
  ⟨0, certify 3698160658676859375 3547017731352150117 2147483648 1813780972619636877 0 (by decide +kernel)⟩

private def data220_17_s2 : {v : ℕ // Piece 3698160658676859375 1813780972619636877 2147483648 958372938623489562 v} :=
  ⟨1, certify 3698160658676859375 1813780972619636877 2147483648 958372938623489562 1 (by decide +kernel)⟩

private def data220_17_s3 : {v : ℕ // Piece 3698160658676859375 958372938623489562 319499609 1694486515691194119 v} :=
  ⟨0, certify 3698160658676859375 958372938623489562 319499609 1694486515691194119 0 (by decide +kernel)⟩

private def data220_17 : Record := (3698160658676859375, 535605839087780907, 6761950553, 1694486515691194119, 1)

private def data220_17_cert : {o : Record // Valid o} :=
  ⟨data220_17, finish data220_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_17_s0.property data220_17_s1.property) data220_17_s2.property) data220_17_s3.property) (by decide +kernel)⟩

private def data220_18_s0 : {v : ℕ // Piece 3698160658676859375 1016934446623023549 2147483648 1424263296418789644 v} :=
  ⟨0, certify 3698160658676859375 1016934446623023549 2147483648 1424263296418789644 0 (by decide +kernel)⟩

private def data220_18_s1 : {v : ℕ // Piece 3698160658676859375 1424263296418789644 2147483648 578841313675264839 v} :=
  ⟨0, certify 3698160658676859375 1424263296418789644 2147483648 578841313675264839 0 (by decide +kernel)⟩

private def data220_18_s2 : {v : ℕ // Piece 3698160658676859375 578841313675264839 2147483648 573715318069634634 v} :=
  ⟨1, certify 3698160658676859375 578841313675264839 2147483648 573715318069634634 1 (by decide +kernel)⟩

private def data220_18_s3 : {v : ℕ // Piece 3698160658676859375 573715318069634634 319499609 3367328089506273108 v} :=
  ⟨0, certify 3698160658676859375 573715318069634634 319499609 3367328089506273108 0 (by decide +kernel)⟩

private def data220_18 : Record := (3698160658676859375, 1016934446623023549, 6761950553, 3367328089506273108, 1)

private def data220_18_cert : {o : Record // Valid o} :=
  ⟨data220_18, finish data220_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_18_s0.property data220_18_s1.property) data220_18_s2.property) data220_18_s3.property) (by decide +kernel)⟩

private def data220_19_s0 : {v : ℕ // Piece 3698160658676859375 3079204312139537643 2147483648 3501763779518837433 v} :=
  ⟨0, certify 3698160658676859375 3079204312139537643 2147483648 3501763779518837433 0 (by decide +kernel)⟩

private def data220_19_s1 : {v : ℕ // Piece 3698160658676859375 3501763779518837433 2147483648 3537615639802214673 v} :=
  ⟨1, certify 3698160658676859375 3501763779518837433 2147483648 3537615639802214673 1 (by decide +kernel)⟩

private def data220_19_s2 : {v : ℕ // Piece 3698160658676859375 3537615639802214673 2147483648 1544112380741505363 v} :=
  ⟨0, certify 3698160658676859375 3537615639802214673 2147483648 1544112380741505363 0 (by decide +kernel)⟩

private def data220_19_s3 : {v : ℕ // Piece 3698160658676859375 1544112380741505363 319499609 445911448755041856 v} :=
  ⟨0, certify 3698160658676859375 1544112380741505363 319499609 445911448755041856 0 (by decide +kernel)⟩

private def data220_19 : Record := (3698160658676859375, 3079204312139537643, 6761950553, 445911448755041856, 1)

private def data220_19_cert : {o : Record // Valid o} :=
  ⟨data220_19, finish data220_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_19_s0.property data220_19_s1.property) data220_19_s2.property) data220_19_s3.property) (by decide +kernel)⟩

private def data220_20_s0 : {v : ℕ // Piece 3698160658676859375 2591192295856981350 2147483648 1801384324635428100 v} :=
  ⟨0, certify 3698160658676859375 2591192295856981350 2147483648 1801384324635428100 0 (by decide +kernel)⟩

private def data220_20_s1 : {v : ℕ // Piece 3698160658676859375 1801384324635428100 2147483648 1761926279522246100 v} :=
  ⟨1, certify 3698160658676859375 1801384324635428100 2147483648 1761926279522246100 1 (by decide +kernel)⟩

private def data220_20_s2 : {v : ℕ // Piece 3698160658676859375 1761926279522246100 2147483648 253187682105947850 v} :=
  ⟨1, certify 3698160658676859375 1761926279522246100 2147483648 253187682105947850 1 (by decide +kernel)⟩

private def data220_20_s3 : {v : ℕ // Piece 3698160658676859375 253187682105947850 319499609 351035527114389825 v} :=
  ⟨1, certify 3698160658676859375 253187682105947850 319499609 351035527114389825 1 (by decide +kernel)⟩

private def data220_20 : Record := (3698160658676859375, 2591192295856981350, 6761950553, 351035527114389825, 1)

private def data220_20_cert : {o : Record // Valid o} :=
  ⟨data220_20, finish data220_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_20_s0.property data220_20_s1.property) data220_20_s2.property) data220_20_s3.property) (by decide +kernel)⟩

private def data220_21_s0 : {v : ℕ // Piece 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 v} :=
  ⟨0, certify 3698160658676859375 1727575721878442625 2147483648 2177311474442018250 0 (by decide +kernel)⟩

private def data220_21_s1 : {v : ℕ // Piece 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 v} :=
  ⟨1, certify 3698160658676859375 2177311474442018250 2147483648 3201733157681378250 1 (by decide +kernel)⟩

private def data220_21_s2 : {v : ℕ // Piece 3698160658676859375 3201733157681378250 2147483648 1662510849526303875 v} :=
  ⟨1, certify 3698160658676859375 3201733157681378250 2147483648 1662510849526303875 1 (by decide +kernel)⟩

private def data220_21_s3 : {v : ℕ // Piece 3698160658676859375 1662510849526303875 319499609 3380739004220240250 v} :=
  ⟨1, certify 3698160658676859375 1662510849526303875 319499609 3380739004220240250 1 (by decide +kernel)⟩

private def data220_21 : Record := (3698160658676859375, 1727575721878442625, 6761950553, 3380739004220240250, 1)

private def data220_21_cert : {o : Record // Valid o} :=
  ⟨data220_21, finish data220_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_21_s0.property data220_21_s1.property) data220_21_s2.property) data220_21_s3.property) (by decide +kernel)⟩

private def data220_22_s0 : {v : ℕ // Piece 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 v} :=
  ⟨0, certify 3698160658676859375 2428338019325872500 2147483648 1903737346642766250 0 (by decide +kernel)⟩

private def data220_22_s1 : {v : ℕ // Piece 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 v} :=
  ⟨1, certify 3698160658676859375 1903737346642766250 2147483648 1662173364252988125 1 (by decide +kernel)⟩

private def data220_22_s2 : {v : ℕ // Piece 3698160658676859375 1662173364252988125 2147483648 2682062459773475625 v} :=
  ⟨1, certify 3698160658676859375 1662173364252988125 2147483648 2682062459773475625 1 (by decide +kernel)⟩

private def data220_22_s3 : {v : ℕ // Piece 3698160658676859375 2682062459773475625 319499609 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 2682062459773475625 319499609 1682138752218973125 1 (by decide +kernel)⟩

private def data220_22 : Record := (3698160658676859375, 2428338019325872500, 6761950553, 1682138752218973125, 1)

private def data220_22_cert : {o : Record // Valid o} :=
  ⟨data220_22, finish data220_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_22_s0.property data220_22_s1.property) data220_22_s2.property) data220_22_s3.property) (by decide +kernel)⟩

private def data220_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data220_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data220_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data220_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 319499609 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 3402307805982710625 319499609 147926426347074375 1 (by decide +kernel)⟩

private def data220_23 : Record := (3698160658676859375, 443779279041223125, 6761950553, 147926426347074375, 0)

private def data220_23_cert : {o : Record // Valid o} :=
  ⟨data220_23, finish data220_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data220_23_s0.property data220_23_s1.property) data220_23_s2.property) data220_23_s3.property) (by decide +kernel)⟩


private def runs220 : List Record := [data220_0, data220_1, data220_2, data220_3, data220_4, data220_5, data220_6, data220_7, data220_8, data220_9, data220_10, data220_11, data220_12, data220_13, data220_14, data220_15, data220_16, data220_17, data220_18, data220_19, data220_20, data220_21, data220_22, data220_23]

private lemma cert220 : ∀ o ∈ runs220, Valid o :=
  valid_cons (o := data220_0) data220_0_cert.property (
    valid_cons (o := data220_1) data220_1_cert.property (
    valid_cons (o := data220_2) data220_2_cert.property (
    valid_cons (o := data220_3) data220_3_cert.property (
    valid_cons (o := data220_4) data220_4_cert.property (
    valid_cons (o := data220_5) data220_5_cert.property (
    valid_cons (o := data220_6) data220_6_cert.property (
    valid_cons (o := data220_7) data220_7_cert.property (
    valid_cons (o := data220_8) data220_8_cert.property (
    valid_cons (o := data220_9) data220_9_cert.property (
    valid_cons (o := data220_10) data220_10_cert.property (
    valid_cons (o := data220_11) data220_11_cert.property (
    valid_cons (o := data220_12) data220_12_cert.property (
    valid_cons (o := data220_13) data220_13_cert.property (
    valid_cons (o := data220_14) data220_14_cert.property (
    valid_cons (o := data220_15) data220_15_cert.property (
    valid_cons (o := data220_16) data220_16_cert.property (
    valid_cons (o := data220_17) data220_17_cert.property (
    valid_cons (o := data220_18) data220_18_cert.property (
    valid_cons (o := data220_19) data220_19_cert.property (
    valid_cons (o := data220_20) data220_20_cert.property (
    valid_cons (o := data220_21) data220_21_cert.property (
    valid_cons (o := data220_22) data220_22_cert.property (
    valid_cons (o := data220_23) data220_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row220 : Covered 220 25 17325 :=
  col25 220 (by decide) runs220 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert220 (by decide +kernel)

private def data240_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data240_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data240_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data240_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 931859609 2543180430360507242 v} :=
  ⟨1, certify 3698160658676859375 116600054547687166 931859609 2543180430360507242 1 (by decide +kernel)⟩

private def data240_0 : Record := (3698160658676859375, 1, 7374310553, 2543180430360507242, 1)

private def data240_0_cert : {o : Record // Valid o} :=
  ⟨data240_0, finish data240_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_0_s0.property data240_0_s1.property) data240_0_s2.property) data240_0_s3.property) (by decide +kernel)⟩

private def data240_1_s0 : {v : ℕ // Piece 3698160658676859375 2121146850493595657 2147483648 2505798166309844867 v} :=
  ⟨0, certify 3698160658676859375 2121146850493595657 2147483648 2505798166309844867 0 (by decide +kernel)⟩

private def data240_1_s1 : {v : ℕ // Piece 3698160658676859375 2505798166309844867 2147483648 2858320954700064752 v} :=
  ⟨1, certify 3698160658676859375 2505798166309844867 2147483648 2858320954700064752 1 (by decide +kernel)⟩

private def data240_1_s2 : {v : ℕ // Piece 3698160658676859375 2858320954700064752 2147483648 1827798309317753687 v} :=
  ⟨1, certify 3698160658676859375 2858320954700064752 2147483648 1827798309317753687 1 (by decide +kernel)⟩

private def data240_1_s3 : {v : ℕ // Piece 3698160658676859375 1827798309317753687 931859609 1772447081328701119 v} :=
  ⟨1, certify 3698160658676859375 1827798309317753687 931859609 1772447081328701119 1 (by decide +kernel)⟩

private def data240_1 : Record := (3698160658676859375, 2121146850493595657, 7374310553, 1772447081328701119, 1)

private def data240_1_cert : {o : Record // Valid o} :=
  ⟨data240_1, finish data240_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_1_s0.property data240_1_s1.property) data240_1_s2.property) data240_1_s3.property) (by decide +kernel)⟩

private def data240_2_s0 : {v : ℕ // Piece 3698160658676859375 2147857386926985674 2147483648 2444082790057021769 v} :=
  ⟨0, certify 3698160658676859375 2147857386926985674 2147483648 2444082790057021769 0 (by decide +kernel)⟩

private def data240_2_s1 : {v : ℕ // Piece 3698160658676859375 2444082790057021769 2147483648 1432697338900273214 v} :=
  ⟨0, certify 3698160658676859375 2444082790057021769 2147483648 1432697338900273214 0 (by decide +kernel)⟩

private def data240_2_s2 : {v : ℕ // Piece 3698160658676859375 1432697338900273214 2147483648 329245831263816134 v} :=
  ⟨1, certify 3698160658676859375 1432697338900273214 2147483648 329245831263816134 1 (by decide +kernel)⟩

private def data240_2_s3 : {v : ℕ // Piece 3698160658676859375 329245831263816134 931859609 1185950464810501108 v} :=
  ⟨0, certify 3698160658676859375 329245831263816134 931859609 1185950464810501108 0 (by decide +kernel)⟩

private def data240_2 : Record := (3698160658676859375, 2147857386926985674, 7374310553, 1185950464810501108, 1)

private def data240_2_cert : {o : Record // Valid o} :=
  ⟨data240_2, finish data240_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_2_s0.property data240_2_s1.property) data240_2_s2.property) data240_2_s3.property) (by decide +kernel)⟩

private def data240_3_s0 : {v : ℕ // Piece 3698160658676859375 2298547743935087518 2147483648 1462694764502008558 v} :=
  ⟨1, certify 3698160658676859375 2298547743935087518 2147483648 1462694764502008558 1 (by decide +kernel)⟩

private def data240_3_s1 : {v : ℕ // Piece 3698160658676859375 1462694764502008558 2147483648 1648536295026175798 v} :=
  ⟨0, certify 3698160658676859375 1462694764502008558 2147483648 1648536295026175798 0 (by decide +kernel)⟩

private def data240_3_s2 : {v : ℕ // Piece 3698160658676859375 1648536295026175798 2147483648 3408188490727612738 v} :=
  ⟨1, certify 3698160658676859375 1648536295026175798 2147483648 3408188490727612738 1 (by decide +kernel)⟩

private def data240_3_s3 : {v : ℕ // Piece 3698160658676859375 3408188490727612738 931859609 1729898636578539731 v} :=
  ⟨1, certify 3698160658676859375 3408188490727612738 931859609 1729898636578539731 1 (by decide +kernel)⟩

private def data240_3 : Record := (3698160658676859375, 2298547743935087518, 7374310553, 1729898636578539731, 1)

private def data240_3_cert : {o : Record // Valid o} :=
  ⟨data240_3, finish data240_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_3_s0.property data240_3_s1.property) data240_3_s2.property) data240_3_s3.property) (by decide +kernel)⟩

private def data240_4_s0 : {v : ℕ // Piece 3698160658676859375 1610794575526243971 2147483648 2003981298351420351 v} :=
  ⟨0, certify 3698160658676859375 1610794575526243971 2147483648 2003981298351420351 0 (by decide +kernel)⟩

private def data240_4_s1 : {v : ℕ // Piece 3698160658676859375 2003981298351420351 2147483648 783449443632699381 v} :=
  ⟨0, certify 3698160658676859375 2003981298351420351 2147483648 783449443632699381 0 (by decide +kernel)⟩

private def data240_4_s2 : {v : ℕ // Piece 3698160658676859375 783449443632699381 2147483648 337694616036248061 v} :=
  ⟨0, certify 3698160658676859375 783449443632699381 2147483648 337694616036248061 0 (by decide +kernel)⟩

private def data240_4_s3 : {v : ℕ // Piece 3698160658676859375 337694616036248061 931859609 34336994851759857 v} :=
  ⟨1, certify 3698160658676859375 337694616036248061 931859609 34336994851759857 1 (by decide +kernel)⟩

private def data240_4 : Record := (3698160658676859375, 1610794575526243971, 7374310553, 34336994851759857, 1)

private def data240_4_cert : {o : Record // Valid o} :=
  ⟨data240_4, finish data240_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_4_s0.property data240_4_s1.property) data240_4_s2.property) data240_4_s3.property) (by decide +kernel)⟩

private def data240_5_s0 : {v : ℕ // Piece 3698160658676859375 1484204202376445247 2147483648 2958892719654394032 v} :=
  ⟨0, certify 3698160658676859375 1484204202376445247 2147483648 2958892719654394032 0 (by decide +kernel)⟩

private def data240_5_s1 : {v : ℕ // Piece 3698160658676859375 2958892719654394032 2147483648 1685218233308797617 v} :=
  ⟨0, certify 3698160658676859375 2958892719654394032 2147483648 1685218233308797617 0 (by decide +kernel)⟩

private def data240_5_s2 : {v : ℕ // Piece 3698160658676859375 1685218233308797617 2147483648 2216692893717709377 v} :=
  ⟨0, certify 3698160658676859375 1685218233308797617 2147483648 2216692893717709377 0 (by decide +kernel)⟩

private def data240_5_s3 : {v : ℕ // Piece 3698160658676859375 2216692893717709377 931859609 1090934166329103774 v} :=
  ⟨0, certify 3698160658676859375 2216692893717709377 931859609 1090934166329103774 0 (by decide +kernel)⟩

private def data240_5 : Record := (3698160658676859375, 1484204202376445247, 7374310553, 1090934166329103774, 0)

private def data240_5_cert : {o : Record // Valid o} :=
  ⟨data240_5, finish data240_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_5_s0.property data240_5_s1.property) data240_5_s2.property) data240_5_s3.property) (by decide +kernel)⟩

private def data240_6_s0 : {v : ℕ // Piece 3698160658676859375 243027378510877054 2147483648 896264390931793924 v} :=
  ⟨0, certify 3698160658676859375 243027378510877054 2147483648 896264390931793924 0 (by decide +kernel)⟩

private def data240_6_s1 : {v : ℕ // Piece 3698160658676859375 896264390931793924 2147483648 3393753474915718144 v} :=
  ⟨1, certify 3698160658676859375 896264390931793924 2147483648 3393753474915718144 1 (by decide +kernel)⟩

private def data240_6_s2 : {v : ℕ // Piece 3698160658676859375 3393753474915718144 2147483648 280149025077063964 v} :=
  ⟨0, certify 3698160658676859375 3393753474915718144 2147483648 280149025077063964 0 (by decide +kernel)⟩

private def data240_6_s3 : {v : ℕ // Piece 3698160658676859375 280149025077063964 931859609 36370659179531318 v} :=
  ⟨1, certify 3698160658676859375 280149025077063964 931859609 36370659179531318 1 (by decide +kernel)⟩

private def data240_6 : Record := (3698160658676859375, 243027378510877054, 7374310553, 36370659179531318, 0)

private def data240_6_cert : {o : Record // Valid o} :=
  ⟨data240_6, finish data240_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_6_s0.property data240_6_s1.property) data240_6_s2.property) data240_6_s3.property) (by decide +kernel)⟩

private def data240_7_s0 : {v : ℕ // Piece 3698160658676859375 3606441305687709428 2147483648 2957612795329060268 v} :=
  ⟨0, certify 3698160658676859375 3606441305687709428 2147483648 2957612795329060268 0 (by decide +kernel)⟩

private def data240_7_s1 : {v : ℕ // Piece 3698160658676859375 2957612795329060268 2147483648 889905911986101308 v} :=
  ⟨0, certify 3698160658676859375 2957612795329060268 2147483648 889905911986101308 0 (by decide +kernel)⟩

private def data240_7_s2 : {v : ℕ // Piece 3698160658676859375 889905911986101308 2147483648 815908786032176048 v} :=
  ⟨0, certify 3698160658676859375 889905911986101308 2147483648 815908786032176048 0 (by decide +kernel)⟩

private def data240_7_s3 : {v : ℕ // Piece 3698160658676859375 815908786032176048 931859609 2160666577928771326 v} :=
  ⟨0, certify 3698160658676859375 815908786032176048 931859609 2160666577928771326 0 (by decide +kernel)⟩

private def data240_7 : Record := (3698160658676859375, 3606441305687709428, 7374310553, 2160666577928771326, 0)

private def data240_7_cert : {o : Record // Valid o} :=
  ⟨data240_7, finish data240_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_7_s0.property data240_7_s1.property) data240_7_s2.property) data240_7_s3.property) (by decide +kernel)⟩

private def data240_8_s0 : {v : ℕ // Piece 3698160658676859375 1466802667966590356 2147483648 765533683953390161 v} :=
  ⟨0, certify 3698160658676859375 1466802667966590356 2147483648 765533683953390161 0 (by decide +kernel)⟩

private def data240_8_s1 : {v : ℕ // Piece 3698160658676859375 765533683953390161 2147483648 3640328531155904741 v} :=
  ⟨0, certify 3698160658676859375 765533683953390161 2147483648 3640328531155904741 0 (by decide +kernel)⟩

private def data240_8_s2 : {v : ℕ // Piece 3698160658676859375 3640328531155904741 2147483648 726040410355477346 v} :=
  ⟨1, certify 3698160658676859375 3640328531155904741 2147483648 726040410355477346 1 (by decide +kernel)⟩

private def data240_8_s3 : {v : ℕ // Piece 3698160658676859375 726040410355477346 931859609 2215153838606998777 v} :=
  ⟨0, certify 3698160658676859375 726040410355477346 931859609 2215153838606998777 0 (by decide +kernel)⟩

private def data240_8 : Record := (3698160658676859375, 1466802667966590356, 7374310553, 2215153838606998777, 1)

private def data240_8_cert : {o : Record // Valid o} :=
  ⟨data240_8, finish data240_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_8_s0.property data240_8_s1.property) data240_8_s2.property) data240_8_s3.property) (by decide +kernel)⟩

private def data240_9_s0 : {v : ℕ // Piece 3698160658676859375 1735401257390457442 2147483648 1005917477538785827 v} :=
  ⟨0, certify 3698160658676859375 1735401257390457442 2147483648 1005917477538785827 0 (by decide +kernel)⟩

private def data240_9_s1 : {v : ℕ // Piece 3698160658676859375 1005917477538785827 2147483648 305338030222150762 v} :=
  ⟨0, certify 3698160658676859375 1005917477538785827 2147483648 305338030222150762 0 (by decide +kernel)⟩

private def data240_9_s2 : {v : ℕ // Piece 3698160658676859375 305338030222150762 2147483648 3231885854801042497 v} :=
  ⟨0, certify 3698160658676859375 305338030222150762 2147483648 3231885854801042497 0 (by decide +kernel)⟩

private def data240_9_s3 : {v : ℕ // Piece 3698160658676859375 3231885854801042497 931859609 2130922658920904339 v} :=
  ⟨0, certify 3698160658676859375 3231885854801042497 931859609 2130922658920904339 0 (by decide +kernel)⟩

private def data240_9 : Record := (3698160658676859375, 1735401257390457442, 7374310553, 2130922658920904339, 0)

private def data240_9_cert : {o : Record // Valid o} :=
  ⟨data240_9, finish data240_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_9_s0.property data240_9_s1.property) data240_9_s2.property) data240_9_s3.property) (by decide +kernel)⟩

private def data240_10_s0 : {v : ℕ // Piece 3698160658676859375 2651202412854466794 2147483648 943915756290765864 v} :=
  ⟨1, certify 3698160658676859375 2651202412854466794 2147483648 943915756290765864 1 (by decide +kernel)⟩

private def data240_10_s1 : {v : ℕ // Piece 3698160658676859375 943915756290765864 2147483648 2782518666378378909 v} :=
  ⟨1, certify 3698160658676859375 943915756290765864 2147483648 2782518666378378909 1 (by decide +kernel)⟩

private def data240_10_s2 : {v : ℕ // Piece 3698160658676859375 2782518666378378909 2147483648 3234763164857762679 v} :=
  ⟨0, certify 3698160658676859375 2782518666378378909 2147483648 3234763164857762679 0 (by decide +kernel)⟩

private def data240_10_s3 : {v : ℕ // Piece 3698160658676859375 3234763164857762679 931859609 2326866493179459648 v} :=
  ⟨0, certify 3698160658676859375 3234763164857762679 931859609 2326866493179459648 0 (by decide +kernel)⟩

private def data240_10 : Record := (3698160658676859375, 2651202412854466794, 7374310553, 2326866493179459648, 0)

private def data240_10_cert : {o : Record // Valid o} :=
  ⟨data240_10, finish data240_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_10_s0.property data240_10_s1.property) data240_10_s2.property) data240_10_s3.property) (by decide +kernel)⟩

private def data240_11_s0 : {v : ℕ // Piece 3698160658676859375 1718820237172311858 2147483648 1047644372055393723 v} :=
  ⟨1, certify 3698160658676859375 1718820237172311858 2147483648 1047644372055393723 1 (by decide +kernel)⟩

private def data240_11_s1 : {v : ℕ // Piece 3698160658676859375 1047644372055393723 2147483648 1431969922007152788 v} :=
  ⟨0, certify 3698160658676859375 1047644372055393723 2147483648 1431969922007152788 0 (by decide +kernel)⟩

private def data240_11_s2 : {v : ℕ // Piece 3698160658676859375 1431969922007152788 2147483648 2345798448601667553 v} :=
  ⟨0, certify 3698160658676859375 1431969922007152788 2147483648 2345798448601667553 0 (by decide +kernel)⟩

private def data240_11_s3 : {v : ℕ // Piece 3698160658676859375 2345798448601667553 931859609 747978302970788136 v} :=
  ⟨0, certify 3698160658676859375 2345798448601667553 931859609 747978302970788136 0 (by decide +kernel)⟩

private def data240_11 : Record := (3698160658676859375, 1718820237172311858, 7374310553, 747978302970788136, 1)

private def data240_11_cert : {o : Record // Valid o} :=
  ⟨data240_11, finish data240_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_11_s0.property data240_11_s1.property) data240_11_s2.property) data240_11_s3.property) (by decide +kernel)⟩

private def data240_12_s0 : {v : ℕ // Piece 3698160658676859375 3454509908550830596 2147483648 3500963146977965101 v} :=
  ⟨1, certify 3698160658676859375 3454509908550830596 2147483648 3500963146977965101 1 (by decide +kernel)⟩

private def data240_12_s1 : {v : ℕ // Piece 3698160658676859375 3500963146977965101 2147483648 1160921900456211631 v} :=
  ⟨0, certify 3698160658676859375 3500963146977965101 2147483648 1160921900456211631 0 (by decide +kernel)⟩

private def data240_12_s2 : {v : ℕ // Piece 3698160658676859375 1160921900456211631 2147483648 2596938059177784061 v} :=
  ⟨0, certify 3698160658676859375 1160921900456211631 2147483648 2596938059177784061 0 (by decide +kernel)⟩

private def data240_12_s3 : {v : ℕ // Piece 3698160658676859375 2596938059177784061 931859609 1442755833959504357 v} :=
  ⟨1, certify 3698160658676859375 2596938059177784061 931859609 1442755833959504357 1 (by decide +kernel)⟩

private def data240_12 : Record := (3698160658676859375, 3454509908550830596, 7374310553, 1442755833959504357, 0)

private def data240_12_cert : {o : Record // Valid o} :=
  ⟨data240_12, finish data240_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_12_s0.property data240_12_s1.property) data240_12_s2.property) data240_12_s3.property) (by decide +kernel)⟩

private def data240_13_s0 : {v : ℕ // Piece 3698160658676859375 3642373037693892497 2147483648 2938473397635961907 v} :=
  ⟨0, certify 3698160658676859375 3642373037693892497 2147483648 2938473397635961907 0 (by decide +kernel)⟩

private def data240_13_s1 : {v : ℕ // Piece 3698160658676859375 2938473397635961907 2147483648 721872450856651742 v} :=
  ⟨0, certify 3698160658676859375 2938473397635961907 2147483648 721872450856651742 0 (by decide +kernel)⟩

private def data240_13_s2 : {v : ℕ // Piece 3698160658676859375 721872450856651742 2147483648 1245393164939077877 v} :=
  ⟨1, certify 3698160658676859375 721872450856651742 2147483648 1245393164939077877 1 (by decide +kernel)⟩

private def data240_13_s3 : {v : ℕ // Piece 3698160658676859375 1245393164939077877 931859609 3400015968671369524 v} :=
  ⟨0, certify 3698160658676859375 1245393164939077877 931859609 3400015968671369524 0 (by decide +kernel)⟩

private def data240_13 : Record := (3698160658676859375, 3642373037693892497, 7374310553, 3400015968671369524, 1)

private def data240_13_cert : {o : Record // Valid o} :=
  ⟨data240_13, finish data240_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_13_s0.property data240_13_s1.property) data240_13_s2.property) data240_13_s3.property) (by decide +kernel)⟩

private def data240_14_s0 : {v : ℕ // Piece 3698160658676859375 2859767645719550054 2147483648 7616619208313174 v} :=
  ⟨0, certify 3698160658676859375 2859767645719550054 2147483648 7616619208313174 0 (by decide +kernel)⟩

private def data240_14_s1 : {v : ℕ // Piece 3698160658676859375 7616619208313174 2147483648 1915379167758736769 v} :=
  ⟨1, certify 3698160658676859375 7616619208313174 2147483648 1915379167758736769 1 (by decide +kernel)⟩

private def data240_14_s2 : {v : ℕ // Piece 3698160658676859375 1915379167758736769 2147483648 166831489951203839 v} :=
  ⟨0, certify 3698160658676859375 1915379167758736769 2147483648 166831489951203839 0 (by decide +kernel)⟩

private def data240_14_s3 : {v : ℕ // Piece 3698160658676859375 166831489951203839 931859609 2038696528522100443 v} :=
  ⟨1, certify 3698160658676859375 166831489951203839 931859609 2038696528522100443 1 (by decide +kernel)⟩

private def data240_14 : Record := (3698160658676859375, 2859767645719550054, 7374310553, 2038696528522100443, 0)

private def data240_14_cert : {o : Record // Valid o} :=
  ⟨data240_14, finish data240_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_14_s0.property data240_14_s1.property) data240_14_s2.property) data240_14_s3.property) (by decide +kernel)⟩

private def data240_15_s0 : {v : ℕ // Piece 3698160658676859375 1948913393363291053 2147483648 3295726380534465643 v} :=
  ⟨0, certify 3698160658676859375 1948913393363291053 2147483648 3295726380534465643 0 (by decide +kernel)⟩

private def data240_15_s1 : {v : ℕ // Piece 3698160658676859375 3295726380534465643 2147483648 378442037483542933 v} :=
  ⟨0, certify 3698160658676859375 3295726380534465643 2147483648 378442037483542933 0 (by decide +kernel)⟩

private def data240_15_s2 : {v : ℕ // Piece 3698160658676859375 378442037483542933 2147483648 3451728789659397673 v} :=
  ⟨1, certify 3698160658676859375 378442037483542933 2147483648 3451728789659397673 1 (by decide +kernel)⟩

private def data240_15_s3 : {v : ℕ // Piece 3698160658676859375 3451728789659397673 931859609 2407728314828680826 v} :=
  ⟨0, certify 3698160658676859375 3451728789659397673 931859609 2407728314828680826 0 (by decide +kernel)⟩

private def data240_15 : Record := (3698160658676859375, 1948913393363291053, 7374310553, 2407728314828680826, 1)

private def data240_15_cert : {o : Record // Valid o} :=
  ⟨data240_15, finish data240_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_15_s0.property data240_15_s1.property) data240_15_s2.property) data240_15_s3.property) (by decide +kernel)⟩

private def data240_16_s0 : {v : ℕ // Piece 3698160658676859375 1940162351358159351 2147483648 2220007569874795881 v} :=
  ⟨1, certify 3698160658676859375 1940162351358159351 2147483648 2220007569874795881 1 (by decide +kernel)⟩

private def data240_16_s1 : {v : ℕ // Piece 3698160658676859375 2220007569874795881 2147483648 1350279809137661436 v} :=
  ⟨1, certify 3698160658676859375 2220007569874795881 2147483648 1350279809137661436 1 (by decide +kernel)⟩

private def data240_16_s2 : {v : ℕ // Piece 3698160658676859375 1350279809137661436 2147483648 2079909250484511141 v} :=
  ⟨1, certify 3698160658676859375 1350279809137661436 2147483648 2079909250484511141 1 (by decide +kernel)⟩

private def data240_16_s3 : {v : ℕ // Piece 3698160658676859375 2079909250484511141 931859609 912974151053019942 v} :=
  ⟨1, certify 3698160658676859375 2079909250484511141 931859609 912974151053019942 1 (by decide +kernel)⟩

private def data240_16 : Record := (3698160658676859375, 1940162351358159351, 7374310553, 912974151053019942, 0)

private def data240_16_cert : {o : Record // Valid o} :=
  ⟨data240_16, finish data240_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_16_s0.property data240_16_s1.property) data240_16_s2.property) data240_16_s3.property) (by decide +kernel)⟩

private def data240_17_s0 : {v : ℕ // Piece 3698160658676859375 264978159040055907 2147483648 3405856997006268867 v} :=
  ⟨0, certify 3698160658676859375 264978159040055907 2147483648 3405856997006268867 0 (by decide +kernel)⟩

private def data240_17_s1 : {v : ℕ // Piece 3698160658676859375 3405856997006268867 2147483648 1854291597565052502 v} :=
  ⟨1, certify 3698160658676859375 3405856997006268867 2147483648 1854291597565052502 1 (by decide +kernel)⟩

private def data240_17_s2 : {v : ℕ // Piece 3698160658676859375 1854291597565052502 2147483648 716979730185858312 v} :=
  ⟨1, certify 3698160658676859375 1854291597565052502 2147483648 716979730185858312 1 (by decide +kernel)⟩

private def data240_17_s3 : {v : ℕ // Piece 3698160658676859375 716979730185858312 931859609 3110687847545878494 v} :=
  ⟨0, certify 3698160658676859375 716979730185858312 931859609 3110687847545878494 0 (by decide +kernel)⟩

private def data240_17 : Record := (3698160658676859375, 264978159040055907, 7374310553, 3110687847545878494, 0)

private def data240_17_cert : {o : Record // Valid o} :=
  ⟨data240_17, finish data240_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_17_s0.property data240_17_s1.property) data240_17_s2.property) data240_17_s3.property) (by decide +kernel)⟩

private def data240_18_s0 : {v : ℕ // Piece 3698160658676859375 2418518542672661049 2147483648 2794524744314755269 v} :=
  ⟨1, certify 3698160658676859375 2418518542672661049 2147483648 2794524744314755269 1 (by decide +kernel)⟩

private def data240_18_s1 : {v : ℕ // Piece 3698160658676859375 2794524744314755269 2147483648 1487615745440464839 v} :=
  ⟨1, certify 3698160658676859375 2794524744314755269 2147483648 1487615745440464839 1 (by decide +kernel)⟩

private def data240_18_s2 : {v : ℕ // Piece 3698160658676859375 1487615745440464839 2147483648 2326113073440397134 v} :=
  ⟨1, certify 3698160658676859375 1487615745440464839 2147483648 2326113073440397134 1 (by decide +kernel)⟩

private def data240_18_s3 : {v : ℕ // Piece 3698160658676859375 2326113073440397134 931859609 2283982098697941858 v} :=
  ⟨0, certify 3698160658676859375 2326113073440397134 931859609 2283982098697941858 0 (by decide +kernel)⟩

private def data240_18 : Record := (3698160658676859375, 2418518542672661049, 7374310553, 2283982098697941858, 1)

private def data240_18_cert : {o : Record // Valid o} :=
  ⟨data240_18, finish data240_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_18_s0.property data240_18_s1.property) data240_18_s2.property) data240_18_s3.property) (by decide +kernel)⟩

private def data240_19_s0 : {v : ℕ // Piece 3698160658676859375 3165237185734956393 2147483648 282213184630084308 v} :=
  ⟨1, certify 3698160658676859375 3165237185734956393 2147483648 282213184630084308 1 (by decide +kernel)⟩

private def data240_19_s1 : {v : ℕ // Piece 3698160658676859375 282213184630084308 2147483648 2896963076232445923 v} :=
  ⟨0, certify 3698160658676859375 282213184630084308 2147483648 2896963076232445923 0 (by decide +kernel)⟩

private def data240_19_s2 : {v : ℕ // Piece 3698160658676859375 2896963076232445923 2147483648 3150337778061799113 v} :=
  ⟨1, certify 3698160658676859375 2896963076232445923 2147483648 3150337778061799113 1 (by decide +kernel)⟩

private def data240_19_s3 : {v : ℕ // Piece 3698160658676859375 3150337778061799113 931859609 567025688282573106 v} :=
  ⟨0, certify 3698160658676859375 3150337778061799113 931859609 567025688282573106 0 (by decide +kernel)⟩

private def data240_19 : Record := (3698160658676859375, 3165237185734956393, 7374310553, 567025688282573106, 0)

private def data240_19_cert : {o : Record // Valid o} :=
  ⟨data240_19, finish data240_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_19_s0.property data240_19_s1.property) data240_19_s2.property) data240_19_s3.property) (by decide +kernel)⟩

private def data240_20_s0 : {v : ℕ // Piece 3698160658676859375 2960799544070309475 2147483648 590241929360115600 v} :=
  ⟨1, certify 3698160658676859375 2960799544070309475 2147483648 590241929360115600 1 (by decide +kernel)⟩

private def data240_20_s1 : {v : ℕ // Piece 3698160658676859375 590241929360115600 2147483648 3641285168742558600 v} :=
  ⟨1, certify 3698160658676859375 590241929360115600 2147483648 3641285168742558600 1 (by decide +kernel)⟩

private def data240_20_s2 : {v : ℕ // Piece 3698160658676859375 3641285168742558600 2147483648 2055284039213869725 v} :=
  ⟨1, certify 3698160658676859375 3641285168742558600 2147483648 2055284039213869725 1 (by decide +kernel)⟩

private def data240_20_s3 : {v : ℕ // Piece 3698160658676859375 2055284039213869725 931859609 3581444640029749200 v} :=
  ⟨1, certify 3698160658676859375 2055284039213869725 931859609 3581444640029749200 1 (by decide +kernel)⟩

private def data240_20 : Record := (3698160658676859375, 2960799544070309475, 7374310553, 3581444640029749200, 0)

private def data240_20_cert : {o : Record // Valid o} :=
  ⟨data240_20, finish data240_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_20_s0.property data240_20_s1.property) data240_20_s2.property) data240_20_s3.property) (by decide +kernel)⟩

private def data240_21_s0 : {v : ℕ // Piece 3698160658676859375 3233151009798270750 2147483648 3156666273380158875 v} :=
  ⟨1, certify 3698160658676859375 3233151009798270750 2147483648 3156666273380158875 1 (by decide +kernel)⟩

private def data240_21_s1 : {v : ℕ // Piece 3698160658676859375 3156666273380158875 2147483648 3084795271241003250 v} :=
  ⟨0, certify 3698160658676859375 3156666273380158875 2147483648 3084795271241003250 0 (by decide +kernel)⟩

private def data240_21_s2 : {v : ℕ // Piece 3698160658676859375 3084795271241003250 2147483648 186170033216569500 v} :=
  ⟨0, certify 3698160658676859375 3084795271241003250 2147483648 186170033216569500 0 (by decide +kernel)⟩

private def data240_21_s3 : {v : ℕ // Piece 3698160658676859375 186170033216569500 931859609 1129684690243021500 v} :=
  ⟨1, certify 3698160658676859375 186170033216569500 931859609 1129684690243021500 1 (by decide +kernel)⟩

private def data240_21 : Record := (3698160658676859375, 3233151009798270750, 7374310553, 1129684690243021500, 0)

private def data240_21_cert : {o : Record // Valid o} :=
  ⟨data240_21, finish data240_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_21_s0.property data240_21_s1.property) data240_21_s2.property) data240_21_s3.property) (by decide +kernel)⟩

private def data240_22_s0 : {v : ℕ // Piece 3698160658676859375 659652486915200625 2147483648 2225316534353797500 v} :=
  ⟨1, certify 3698160658676859375 659652486915200625 2147483648 2225316534353797500 1 (by decide +kernel)⟩

private def data240_22_s1 : {v : ℕ // Piece 3698160658676859375 2225316534353797500 2147483648 2948490115097113125 v} :=
  ⟨0, certify 3698160658676859375 2225316534353797500 2147483648 2948490115097113125 0 (by decide +kernel)⟩

private def data240_22_s2 : {v : ℕ // Piece 3698160658676859375 2948490115097113125 2147483648 431008145796256875 v} :=
  ⟨1, certify 3698160658676859375 2948490115097113125 2147483648 431008145796256875 1 (by decide +kernel)⟩

private def data240_22_s3 : {v : ℕ // Piece 3698160658676859375 431008145796256875 931859609 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 431008145796256875 931859609 1682138752218973125 1 (by decide +kernel)⟩

private def data240_22 : Record := (3698160658676859375, 659652486915200625, 7374310553, 1682138752218973125, 1)

private def data240_22_cert : {o : Record // Valid o} :=
  ⟨data240_22, finish data240_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_22_s0.property data240_22_s1.property) data240_22_s2.property) data240_22_s3.property) (by decide +kernel)⟩

private def data240_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data240_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data240_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data240_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 931859609 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 3402307805982710625 931859609 147926426347074375 1 (by decide +kernel)⟩

private def data240_23 : Record := (3698160658676859375, 443779279041223125, 7374310553, 147926426347074375, 0)

private def data240_23_cert : {o : Record // Valid o} :=
  ⟨data240_23, finish data240_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data240_23_s0.property data240_23_s1.property) data240_23_s2.property) data240_23_s3.property) (by decide +kernel)⟩


private def runs240 : List Record := [data240_0, data240_1, data240_2, data240_3, data240_4, data240_5, data240_6, data240_7, data240_8, data240_9, data240_10, data240_11, data240_12, data240_13, data240_14, data240_15, data240_16, data240_17, data240_18, data240_19, data240_20, data240_21, data240_22, data240_23]

private lemma cert240 : ∀ o ∈ runs240, Valid o :=
  valid_cons (o := data240_0) data240_0_cert.property (
    valid_cons (o := data240_1) data240_1_cert.property (
    valid_cons (o := data240_2) data240_2_cert.property (
    valid_cons (o := data240_3) data240_3_cert.property (
    valid_cons (o := data240_4) data240_4_cert.property (
    valid_cons (o := data240_5) data240_5_cert.property (
    valid_cons (o := data240_6) data240_6_cert.property (
    valid_cons (o := data240_7) data240_7_cert.property (
    valid_cons (o := data240_8) data240_8_cert.property (
    valid_cons (o := data240_9) data240_9_cert.property (
    valid_cons (o := data240_10) data240_10_cert.property (
    valid_cons (o := data240_11) data240_11_cert.property (
    valid_cons (o := data240_12) data240_12_cert.property (
    valid_cons (o := data240_13) data240_13_cert.property (
    valid_cons (o := data240_14) data240_14_cert.property (
    valid_cons (o := data240_15) data240_15_cert.property (
    valid_cons (o := data240_16) data240_16_cert.property (
    valid_cons (o := data240_17) data240_17_cert.property (
    valid_cons (o := data240_18) data240_18_cert.property (
    valid_cons (o := data240_19) data240_19_cert.property (
    valid_cons (o := data240_20) data240_20_cert.property (
    valid_cons (o := data240_21) data240_21_cert.property (
    valid_cons (o := data240_22) data240_22_cert.property (
    valid_cons (o := data240_23) data240_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row240 : Covered 240 25 17325 :=
  col25 240 (by decide) runs240 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert240 (by decide +kernel)

private def data241_0_s0 : {v : ℕ // Piece 263505041412702261046875 1 2147483648 152458676621849829006031 v} :=
  ⟨1, certify 263505041412702261046875 1 2147483648 152458676621849829006031 1 (by decide +kernel)⟩

private def data241_0_s1 : {v : ℕ // Piece 263505041412702261046875 152458676621849829006031 2147483648 15651518050871569732336 v} :=
  ⟨1, certify 263505041412702261046875 152458676621849829006031 2147483648 15651518050871569732336 1 (by decide +kernel)⟩

private def data241_0_s2 : {v : ℕ // Piece 263505041412702261046875 15651518050871569732336 2147483648 234777846016154965109041 v} :=
  ⟨1, certify 263505041412702261046875 15651518050871569732336 2147483648 234777846016154965109041 1 (by decide +kernel)⟩

private def data241_0_s3 : {v : ℕ // Piece 263505041412702261046875 234777846016154965109041 962477609 11001815405892203329742 v} :=
  ⟨0, certify 263505041412702261046875 234777846016154965109041 962477609 11001815405892203329742 0 (by decide +kernel)⟩

private def data241_0 : Record := (263505041412702261046875, 1, 7404928553, 11001815405892203329742, 1)

private def data241_0_cert : {o : Record // Valid o} :=
  ⟨data241_0, finish data241_0 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_0_s0.property data241_0_s1.property) data241_0_s2.property) data241_0_s3.property) (by decide +kernel)⟩

private def data241_1_s0 : {v : ℕ // Piece 263505041412702261046875 173837964465836598727426 2147483648 44540555000001014934331 v} :=
  ⟨0, certify 263505041412702261046875 173837964465836598727426 2147483648 44540555000001014934331 0 (by decide +kernel)⟩

private def data241_1_s1 : {v : ℕ // Piece 263505041412702261046875 44540555000001014934331 2147483648 97831876408826693247136 v} :=
  ⟨0, certify 263505041412702261046875 44540555000001014934331 2147483648 97831876408826693247136 0 (by decide +kernel)⟩

private def data241_1_s2 : {v : ℕ // Piece 263505041412702261046875 97831876408826693247136 2147483648 190151378191796408977216 v} :=
  ⟨0, certify 263505041412702261046875 97831876408826693247136 2147483648 190151378191796408977216 0 (by decide +kernel)⟩

private def data241_1_s3 : {v : ℕ // Piece 263505041412702261046875 190151378191796408977216 962477609 222322146776548596700967 v} :=
  ⟨1, certify 263505041412702261046875 190151378191796408977216 962477609 222322146776548596700967 1 (by decide +kernel)⟩

private def data241_1 : Record := (263505041412702261046875, 173837964465836598727426, 7404928553, 222322146776548596700967, 1)

private def data241_1_cert : {o : Record // Valid o} :=
  ⟨data241_1, finish data241_1 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_1_s0.property data241_1_s1.property) data241_1_s2.property) data241_1_s3.property) (by decide +kernel)⟩

private def data241_2_s0 : {v : ℕ // Piece 263505041412702261046875 51030609089461533998993 2147483648 84405850873571179208033 v} :=
  ⟨1, certify 263505041412702261046875 51030609089461533998993 2147483648 84405850873571179208033 1 (by decide +kernel)⟩

private def data241_2_s1 : {v : ℕ // Piece 263505041412702261046875 84405850873571179208033 2147483648 167278194292551059772023 v} :=
  ⟨1, certify 263505041412702261046875 84405850873571179208033 2147483648 167278194292551059772023 1 (by decide +kernel)⟩

private def data241_2_s2 : {v : ℕ // Piece 263505041412702261046875 167278194292551059772023 2147483648 220698158560607970383213 v} :=
  ⟨1, certify 263505041412702261046875 167278194292551059772023 2147483648 220698158560607970383213 1 (by decide +kernel)⟩

private def data241_2_s3 : {v : ℕ // Piece 263505041412702261046875 220698158560607970383213 962477609 166963067539239987121681 v} :=
  ⟨0, certify 263505041412702261046875 220698158560607970383213 962477609 166963067539239987121681 0 (by decide +kernel)⟩

private def data241_2 : Record := (263505041412702261046875, 51030609089461533998993, 7404928553, 166963067539239987121681, 1)

private def data241_2_cert : {o : Record // Valid o} :=
  ⟨data241_2, finish data241_2 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_2_s0.property data241_2_s1.property) data241_2_s2.property) data241_2_s3.property) (by decide +kernel)⟩

private def data241_3_s0 : {v : ℕ // Piece 263505041412702261046875 27812694913707532274020 2147483648 74341788648545919192745 v} :=
  ⟨1, certify 263505041412702261046875 27812694913707532274020 2147483648 74341788648545919192745 1 (by decide +kernel)⟩

private def data241_3_s1 : {v : ℕ // Piece 263505041412702261046875 74341788648545919192745 2147483648 117341437699488954366970 v} :=
  ⟨0, certify 263505041412702261046875 74341788648545919192745 2147483648 117341437699488954366970 0 (by decide +kernel)⟩

private def data241_3_s2 : {v : ℕ // Piece 263505041412702261046875 117341437699488954366970 2147483648 12657207577591234539820 v} :=
  ⟨0, certify 263505041412702261046875 117341437699488954366970 2147483648 12657207577591234539820 0 (by decide +kernel)⟩

private def data241_3_s3 : {v : ℕ // Piece 263505041412702261046875 12657207577591234539820 962477609 131321372608558613871590 v} :=
  ⟨1, certify 263505041412702261046875 12657207577591234539820 962477609 131321372608558613871590 1 (by decide +kernel)⟩

private def data241_3 : Record := (263505041412702261046875, 27812694913707532274020, 7404928553, 131321372608558613871590, 0)

private def data241_3_cert : {o : Record // Valid o} :=
  ⟨data241_3, finish data241_3 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_3_s0.property data241_3_s1.property) data241_3_s2.property) data241_3_s3.property) (by decide +kernel)⟩

private def data241_4_s0 : {v : ℕ // Piece 263505041412702261046875 26963960668724390894510 2147483648 157071394733253060539810 v} :=
  ⟨1, certify 263505041412702261046875 26963960668724390894510 2147483648 157071394733253060539810 1 (by decide +kernel)⟩

private def data241_4_s1 : {v : ℕ // Piece 263505041412702261046875 157071394733253060539810 2147483648 75331354418503850375360 v} :=
  ⟨1, certify 263505041412702261046875 157071394733253060539810 2147483648 75331354418503850375360 1 (by decide +kernel)⟩

private def data241_4_s2 : {v : ℕ // Piece 263505041412702261046875 75331354418503850375360 2147483648 207859423594325712749285 v} :=
  ⟨1, certify 263505041412702261046875 75331354418503850375360 2147483648 207859423594325712749285 1 (by decide +kernel)⟩

private def data241_4_s3 : {v : ℕ // Piece 263505041412702261046875 207859423594325712749285 962477609 156261518931365279219545 v} :=
  ⟨1, certify 263505041412702261046875 207859423594325712749285 962477609 156261518931365279219545 1 (by decide +kernel)⟩

private def data241_4 : Record := (263505041412702261046875, 26963960668724390894510, 7404928553, 156261518931365279219545, 0)

private def data241_4_cert : {o : Record // Valid o} :=
  ⟨data241_4, finish data241_4 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_4_s0.property data241_4_s1.property) data241_4_s2.property) data241_4_s3.property) (by decide +kernel)⟩

private def data241_5_s0 : {v : ℕ // Piece 263505041412702261046875 110690391166346906377675 2147483648 110815965482527261914175 v} :=
  ⟨0, certify 263505041412702261046875 110690391166346906377675 2147483648 110815965482527261914175 0 (by decide +kernel)⟩

private def data241_5_s1 : {v : ℕ // Piece 263505041412702261046875 110815965482527261914175 2147483648 153935757459763683576925 v} :=
  ⟨1, certify 263505041412702261046875 110815965482527261914175 2147483648 153935757459763683576925 1 (by decide +kernel)⟩

private def data241_5_s2 : {v : ℕ // Piece 263505041412702261046875 153935757459763683576925 2147483648 100135941293035436012800 v} :=
  ⟨1, certify 263505041412702261046875 153935757459763683576925 2147483648 100135941293035436012800 1 (by decide +kernel)⟩

private def data241_5_s3 : {v : ℕ // Piece 263505041412702261046875 100135941293035436012800 962477609 109527325379808532075475 v} :=
  ⟨1, certify 263505041412702261046875 100135941293035436012800 962477609 109527325379808532075475 1 (by decide +kernel)⟩

private def data241_5 : Record := (263505041412702261046875, 110690391166346906377675, 7404928553, 109527325379808532075475, 1)

private def data241_5_cert : {o : Record // Valid o} :=
  ⟨data241_5, finish data241_5 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_5_s0.property data241_5_s1.property) data241_5_s2.property) data241_5_s3.property) (by decide +kernel)⟩

private def data241_6_s0 : {v : ℕ // Piece 263505041412702261046875 208066976931635209119470 2147483648 24477749458728655289195 v} :=
  ⟨0, certify 263505041412702261046875 208066976931635209119470 2147483648 24477749458728655289195 0 (by decide +kernel)⟩

private def data241_6_s1 : {v : ℕ // Piece 263505041412702261046875 24477749458728655289195 2147483648 166446375911044790885045 v} :=
  ⟨1, certify 263505041412702261046875 24477749458728655289195 2147483648 166446375911044790885045 1 (by decide +kernel)⟩

private def data241_6_s2 : {v : ℕ // Piece 263505041412702261046875 166446375911044790885045 2147483648 225220567124910941331395 v} :=
  ⟨0, certify 263505041412702261046875 166446375911044790885045 2147483648 225220567124910941331395 0 (by decide +kernel)⟩

private def data241_6_s3 : {v : ℕ // Piece 263505041412702261046875 225220567124910941331395 962477609 256442197290494984839240 v} :=
  ⟨0, certify 263505041412702261046875 225220567124910941331395 962477609 256442197290494984839240 0 (by decide +kernel)⟩

private def data241_6 : Record := (263505041412702261046875, 208066976931635209119470, 7404928553, 256442197290494984839240, 1)

private def data241_6_cert : {o : Record // Valid o} :=
  ⟨data241_6, finish data241_6 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_6_s0.property data241_6_s1.property) data241_6_s2.property) data241_6_s3.property) (by decide +kernel)⟩

private def data241_7_s0 : {v : ℕ // Piece 263505041412702261046875 232171618505318130159145 2147483648 32631364019214828272245 v} :=
  ⟨1, certify 263505041412702261046875 232171618505318130159145 2147483648 32631364019214828272245 1 (by decide +kernel)⟩

private def data241_7_s1 : {v : ℕ // Piece 263505041412702261046875 32631364019214828272245 2147483648 222187739924637085237720 v} :=
  ⟨1, certify 263505041412702261046875 32631364019214828272245 2147483648 222187739924637085237720 1 (by decide +kernel)⟩

private def data241_7_s2 : {v : ℕ // Piece 263505041412702261046875 222187739924637085237720 2147483648 204394259649322827689320 v} :=
  ⟨1, certify 263505041412702261046875 222187739924637085237720 2147483648 204394259649322827689320 1 (by decide +kernel)⟩

private def data241_7_s3 : {v : ℕ // Piece 263505041412702261046875 204394259649322827689320 962477609 159256119662122242915590 v} :=
  ⟨0, certify 263505041412702261046875 204394259649322827689320 962477609 159256119662122242915590 0 (by decide +kernel)⟩

private def data241_7 : Record := (263505041412702261046875, 232171618505318130159145, 7404928553, 159256119662122242915590, 1)

private def data241_7_cert : {o : Record // Valid o} :=
  ⟨data241_7, finish data241_7 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_7_s0.property data241_7_s1.property) data241_7_s2.property) data241_7_s3.property) (by decide +kernel)⟩

private def data241_8_s0 : {v : ℕ // Piece 263505041412702261046875 70281655906669608621200 2147483648 257111758850320078519700 v} :=
  ⟨1, certify 263505041412702261046875 70281655906669608621200 2147483648 257111758850320078519700 1 (by decide +kernel)⟩

private def data241_8_s1 : {v : ℕ // Piece 263505041412702261046875 257111758850320078519700 2147483648 160100097006688789060700 v} :=
  ⟨0, certify 263505041412702261046875 257111758850320078519700 2147483648 160100097006688789060700 0 (by decide +kernel)⟩

private def data241_8_s2 : {v : ℕ // Piece 263505041412702261046875 160100097006688789060700 2147483648 129024029693339066722325 v} :=
  ⟨0, certify 263505041412702261046875 160100097006688789060700 2147483648 129024029693339066722325 0 (by decide +kernel)⟩

private def data241_8_s3 : {v : ℕ // Piece 263505041412702261046875 129024029693339066722325 962477609 157417267164087761074150 v} :=
  ⟨1, certify 263505041412702261046875 129024029693339066722325 962477609 157417267164087761074150 1 (by decide +kernel)⟩

private def data241_8 : Record := (263505041412702261046875, 70281655906669608621200, 7404928553, 157417267164087761074150, 0)

private def data241_8_cert : {o : Record // Valid o} :=
  ⟨data241_8, finish data241_8 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_8_s0.property data241_8_s1.property) data241_8_s2.property) data241_8_s3.property) (by decide +kernel)⟩

private def data241_9_s0 : {v : ℕ // Piece 263505041412702261046875 154526043472414877192290 2147483648 249028219311598104794740 v} :=
  ⟨0, certify 263505041412702261046875 154526043472414877192290 2147483648 249028219311598104794740 0 (by decide +kernel)⟩

private def data241_9_s1 : {v : ℕ // Piece 263505041412702261046875 249028219311598104794740 2147483648 177403262655132277467565 v} :=
  ⟨0, certify 263505041412702261046875 249028219311598104794740 2147483648 177403262655132277467565 0 (by decide +kernel)⟩

private def data241_9_s2 : {v : ℕ // Piece 263505041412702261046875 177403262655132277467565 2147483648 255593732073380631368890 v} :=
  ⟨1, certify 263505041412702261046875 177403262655132277467565 2147483648 255593732073380631368890 1 (by decide +kernel)⟩

private def data241_9_s3 : {v : ℕ // Piece 263505041412702261046875 255593732073380631368890 962477609 225239407897868221167305 v} :=
  ⟨0, certify 263505041412702261046875 255593732073380631368890 962477609 225239407897868221167305 0 (by decide +kernel)⟩

private def data241_9 : Record := (263505041412702261046875, 154526043472414877192290, 7404928553, 225239407897868221167305, 1)

private def data241_9_cert : {o : Record // Valid o} :=
  ⟨data241_9, finish data241_9 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_9_s0.property data241_9_s1.property) data241_9_s2.property) data241_9_s3.property) (by decide +kernel)⟩

private def data241_10_s0 : {v : ℕ // Piece 263505041412702261046875 245164714227502367550065 2147483648 163017913204075125785765 v} :=
  ⟨1, certify 263505041412702261046875 245164714227502367550065 2147483648 163017913204075125785765 1 (by decide +kernel)⟩

private def data241_10_s1 : {v : ℕ // Piece 263505041412702261046875 163017913204075125785765 2147483648 179774366645778524323715 v} :=
  ⟨0, certify 263505041412702261046875 163017913204075125785765 2147483648 179774366645778524323715 0 (by decide +kernel)⟩

private def data241_10_s2 : {v : ℕ // Piece 263505041412702261046875 179774366645778524323715 2147483648 200566268775832745637665 v} :=
  ⟨0, certify 263505041412702261046875 179774366645778524323715 2147483648 200566268775832745637665 0 (by decide +kernel)⟩

private def data241_10_s3 : {v : ℕ // Piece 263505041412702261046875 200566268775832745637665 962477609 86939526872041184173855 v} :=
  ⟨1, certify 263505041412702261046875 200566268775832745637665 962477609 86939526872041184173855 1 (by decide +kernel)⟩

private def data241_10 : Record := (263505041412702261046875, 245164714227502367550065, 7404928553, 86939526872041184173855, 0)

private def data241_10_cert : {o : Record // Valid o} :=
  ⟨data241_10, finish data241_10 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_10_s0.property data241_10_s1.property) data241_10_s2.property) data241_10_s3.property) (by decide +kernel)⟩

private def data241_11_s0 : {v : ℕ // Piece 263505041412702261046875 140300655430624584195595 2147483648 13001361839333047055320 v} :=
  ⟨0, certify 263505041412702261046875 140300655430624584195595 2147483648 13001361839333047055320 0 (by decide +kernel)⟩

private def data241_11_s1 : {v : ℕ // Piece 263505041412702261046875 13001361839333047055320 2147483648 78496948404741888134920 v} :=
  ⟨1, certify 263505041412702261046875 13001361839333047055320 2147483648 78496948404741888134920 1 (by decide +kernel)⟩

private def data241_11_s2 : {v : ℕ // Piece 263505041412702261046875 78496948404741888134920 2147483648 211280880111768801093145 v} :=
  ⟨0, certify 263505041412702261046875 78496948404741888134920 2147483648 211280880111768801093145 0 (by decide +kernel)⟩

private def data241_11_s3 : {v : ℕ // Piece 263505041412702261046875 211280880111768801093145 962477609 187441719453428487277115 v} :=
  ⟨0, certify 263505041412702261046875 211280880111768801093145 962477609 187441719453428487277115 0 (by decide +kernel)⟩

private def data241_11 : Record := (263505041412702261046875, 140300655430624584195595, 7404928553, 187441719453428487277115, 1)

private def data241_11_cert : {o : Record // Valid o} :=
  ⟨data241_11, finish data241_11 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_11_s0.property data241_11_s1.property) data241_11_s2.property) data241_11_s3.property) (by decide +kernel)⟩

private def data241_12_s0 : {v : ℕ // Piece 263505041412702261046875 26100495443909924520080 2147483648 107777494890905178133730 v} :=
  ⟨0, certify 263505041412702261046875 26100495443909924520080 2147483648 107777494890905178133730 0 (by decide +kernel)⟩

private def data241_12_s1 : {v : ℕ // Piece 263505041412702261046875 107777494890905178133730 2147483648 122783161101907359556880 v} :=
  ⟨1, certify 263505041412702261046875 107777494890905178133730 2147483648 122783161101907359556880 1 (by decide +kernel)⟩

private def data241_12_s2 : {v : ℕ // Piece 263505041412702261046875 122783161101907359556880 2147483648 102693243941730808730780 v} :=
  ⟨0, certify 263505041412702261046875 122783161101907359556880 2147483648 102693243941730808730780 0 (by decide +kernel)⟩

private def data241_12_s3 : {v : ℕ // Piece 263505041412702261046875 102693243941730808730780 962477609 255532103170389252984985 v} :=
  ⟨0, certify 263505041412702261046875 102693243941730808730780 962477609 255532103170389252984985 0 (by decide +kernel)⟩

private def data241_12 : Record := (263505041412702261046875, 26100495443909924520080, 7404928553, 255532103170389252984985, 1)

private def data241_12_cert : {o : Record // Valid o} :=
  ⟨data241_12, finish data241_12 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_12_s0.property data241_12_s1.property) data241_12_s2.property) data241_12_s3.property) (by decide +kernel)⟩

private def data241_13_s0 : {v : ℕ // Piece 263505041412702261046875 238246327378994806615945 2147483648 22234450644860202639295 v} :=
  ⟨0, certify 263505041412702261046875 238246327378994806615945 2147483648 22234450644860202639295 0 (by decide +kernel)⟩

private def data241_13_s1 : {v : ℕ // Piece 263505041412702261046875 22234450644860202639295 2147483648 64879138345739049400645 v} :=
  ⟨1, certify 263505041412702261046875 22234450644860202639295 2147483648 64879138345739049400645 1 (by decide +kernel)⟩

private def data241_13_s2 : {v : ℕ // Piece 263505041412702261046875 64879138345739049400645 2147483648 260136178427024305711870 v} :=
  ⟨1, certify 263505041412702261046875 64879138345739049400645 2147483648 260136178427024305711870 1 (by decide +kernel)⟩

private def data241_13_s3 : {v : ℕ // Piece 263505041412702261046875 260136178427024305711870 962477609 240395360492709020920565 v} :=
  ⟨0, certify 263505041412702261046875 260136178427024305711870 962477609 240395360492709020920565 0 (by decide +kernel)⟩

private def data241_13 : Record := (263505041412702261046875, 238246327378994806615945, 7404928553, 240395360492709020920565, 0)

private def data241_13_cert : {o : Record // Valid o} :=
  ⟨data241_13, finish data241_13 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_13_s0.property data241_13_s1.property) data241_13_s2.property) data241_13_s3.property) (by decide +kernel)⟩

private def data241_14_s0 : {v : ℕ // Piece 263505041412702261046875 2696197693018692149930 2147483648 131885184616044904555955 v} :=
  ⟨1, certify 263505041412702261046875 2696197693018692149930 2147483648 131885184616044904555955 1 (by decide +kernel)⟩

private def data241_14_s1 : {v : ℕ // Piece 263505041412702261046875 131885184616044904555955 2147483648 187754961224373406042730 v} :=
  ⟨1, certify 263505041412702261046875 131885184616044904555955 2147483648 187754961224373406042730 1 (by decide +kernel)⟩

private def data241_14_s2 : {v : ℕ // Piece 263505041412702261046875 187754961224373406042730 2147483648 92352276990308731360880 v} :=
  ⟨1, certify 263505041412702261046875 187754961224373406042730 2147483648 92352276990308731360880 1 (by decide +kernel)⟩

private def data241_14_s3 : {v : ℕ // Piece 263505041412702261046875 92352276990308731360880 962477609 66087537033633770921185 v} :=
  ⟨0, certify 263505041412702261046875 92352276990308731360880 962477609 66087537033633770921185 0 (by decide +kernel)⟩

private def data241_14 : Record := (263505041412702261046875, 2696197693018692149930, 7404928553, 66087537033633770921185, 1)

private def data241_14_cert : {o : Record // Valid o} :=
  ⟨data241_14, finish data241_14 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_14_s0.property data241_14_s1.property) data241_14_s2.property) data241_14_s3.property) (by decide +kernel)⟩

private def data241_15_s0 : {v : ℕ // Piece 263505041412702261046875 132942464150890314100645 2147483648 114010829925980982193120 v} :=
  ⟨0, certify 263505041412702261046875 132942464150890314100645 2147483648 114010829925980982193120 0 (by decide +kernel)⟩

private def data241_15_s1 : {v : ℕ // Piece 263505041412702261046875 114010829925980982193120 2147483648 131626769249289190550470 v} :=
  ⟨0, certify 263505041412702261046875 114010829925980982193120 2147483648 131626769249289190550470 0 (by decide +kernel)⟩

private def data241_15_s2 : {v : ℕ // Piece 263505041412702261046875 131626769249289190550470 2147483648 34321146319056677322070 v} :=
  ⟨0, certify 263505041412702261046875 131626769249289190550470 2147483648 34321146319056677322070 0 (by decide +kernel)⟩

private def data241_15_s3 : {v : ℕ // Piece 263505041412702261046875 34321146319056677322070 962477609 150369546189248769539840 v} :=
  ⟨1, certify 263505041412702261046875 34321146319056677322070 962477609 150369546189248769539840 1 (by decide +kernel)⟩

private def data241_15 : Record := (263505041412702261046875, 132942464150890314100645, 7404928553, 150369546189248769539840, 1)

private def data241_15_cert : {o : Record // Valid o} :=
  ⟨data241_15, finish data241_15 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_15_s0.property data241_15_s1.property) data241_15_s2.property) data241_15_s3.property) (by decide +kernel)⟩

private def data241_16_s0 : {v : ℕ // Piece 263505041412702261046875 96793820785922101057445 2147483648 41438734672927047060170 v} :=
  ⟨1, certify 263505041412702261046875 96793820785922101057445 2147483648 41438734672927047060170 1 (by decide +kernel)⟩

private def data241_16_s1 : {v : ℕ // Piece 263505041412702261046875 41438734672927047060170 2147483648 125938492592261684604020 v} :=
  ⟨1, certify 263505041412702261046875 41438734672927047060170 2147483648 125938492592261684604020 1 (by decide +kernel)⟩

private def data241_16_s2 : {v : ℕ // Piece 263505041412702261046875 125938492592261684604020 2147483648 161919611593454962672745 v} :=
  ⟨1, certify 263505041412702261046875 125938492592261684604020 2147483648 161919611593454962672745 1 (by decide +kernel)⟩

private def data241_16_s3 : {v : ℕ // Piece 263505041412702261046875 161919611593454962672745 962477609 99943338261200720576065 v} :=
  ⟨1, certify 263505041412702261046875 161919611593454962672745 962477609 99943338261200720576065 1 (by decide +kernel)⟩

private def data241_16 : Record := (263505041412702261046875, 96793820785922101057445, 7404928553, 99943338261200720576065, 0)

private def data241_16_cert : {o : Record // Valid o} :=
  ⟨data241_16, finish data241_16 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_16_s0.property data241_16_s1.property) data241_16_s2.property) data241_16_s3.property) (by decide +kernel)⟩

private def data241_17_s0 : {v : ℕ // Piece 263505041412702261046875 262792101289128211765285 2147483648 129865539847644903418210 v} :=
  ⟨1, certify 263505041412702261046875 262792101289128211765285 2147483648 129865539847644903418210 1 (by decide +kernel)⟩

private def data241_17_s1 : {v : ℕ // Piece 263505041412702261046875 129865539847644903418210 2147483648 253830440581745250443260 v} :=
  ⟨1, certify 263505041412702261046875 129865539847644903418210 2147483648 253830440581745250443260 1 (by decide +kernel)⟩

private def data241_17_s2 : {v : ℕ // Piece 263505041412702261046875 253830440581745250443260 2147483648 156394778532303391285435 v} :=
  ⟨0, certify 263505041412702261046875 253830440581745250443260 2147483648 156394778532303391285435 0 (by decide +kernel)⟩

private def data241_17_s3 : {v : ℕ // Piece 263505041412702261046875 156394778532303391285435 962477609 205954004790136233793970 v} :=
  ⟨1, certify 263505041412702261046875 156394778532303391285435 962477609 205954004790136233793970 1 (by decide +kernel)⟩

private def data241_17 : Record := (263505041412702261046875, 262792101289128211765285, 7404928553, 205954004790136233793970, 1)

private def data241_17_cert : {o : Record // Valid o} :=
  ⟨data241_17, finish data241_17 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_17_s0.property data241_17_s1.property) data241_17_s2.property) data241_17_s3.property) (by decide +kernel)⟩

private def data241_18_s0 : {v : ℕ // Piece 263505041412702261046875 89943274537500615927100 2147483648 9011367408951286402600 v} :=
  ⟨1, certify 263505041412702261046875 89943274537500615927100 2147483648 9011367408951286402600 1 (by decide +kernel)⟩

private def data241_18_s1 : {v : ℕ // Piece 263505041412702261046875 9011367408951286402600 2147483648 252383201301394818064975 v} :=
  ⟨1, certify 263505041412702261046875 9011367408951286402600 2147483648 252383201301394818064975 1 (by decide +kernel)⟩

private def data241_18_s2 : {v : ℕ // Piece 263505041412702261046875 252383201301394818064975 2147483648 62526598661147708942350 v} :=
  ⟨0, certify 263505041412702261046875 252383201301394818064975 2147483648 62526598661147708942350 0 (by decide +kernel)⟩

private def data241_18_s3 : {v : ℕ // Piece 263505041412702261046875 62526598661147708942350 962477609 155848368884112867886325 v} :=
  ⟨0, certify 263505041412702261046875 62526598661147708942350 962477609 155848368884112867886325 0 (by decide +kernel)⟩

private def data241_18 : Record := (263505041412702261046875, 89943274537500615927100, 7404928553, 155848368884112867886325, 0)

private def data241_18_cert : {o : Record // Valid o} :=
  ⟨data241_18, finish data241_18 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_18_s0.property data241_18_s1.property) data241_18_s2.property) data241_18_s3.property) (by decide +kernel)⟩

private def data241_19_s0 : {v : ℕ // Piece 263505041412702261046875 83390502101136496939620 2147483648 57495875476535303957595 v} :=
  ⟨1, certify 263505041412702261046875 83390502101136496939620 2147483648 57495875476535303957595 1 (by decide +kernel)⟩

private def data241_19_s1 : {v : ℕ // Piece 263505041412702261046875 57495875476535303957595 2147483648 104920708668412243364820 v} :=
  ⟨1, certify 263505041412702261046875 57495875476535303957595 2147483648 104920708668412243364820 1 (by decide +kernel)⟩

private def data241_19_s2 : {v : ℕ // Piece 263505041412702261046875 104920708668412243364820 2147483648 224013257659542845182545 v} :=
  ⟨1, certify 263505041412702261046875 104920708668412243364820 2147483648 224013257659542845182545 1 (by decide +kernel)⟩

private def data241_19_s3 : {v : ℕ // Piece 263505041412702261046875 224013257659542845182545 962477609 95663846385774014912415 v} :=
  ⟨0, certify 263505041412702261046875 224013257659542845182545 962477609 95663846385774014912415 0 (by decide +kernel)⟩

private def data241_19 : Record := (263505041412702261046875, 83390502101136496939620, 7404928553, 95663846385774014912415, 1)

private def data241_19_cert : {o : Record // Valid o} :=
  ⟨data241_19, finish data241_19 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_19_s0.property data241_19_s1.property) data241_19_s2.property) data241_19_s3.property) (by decide +kernel)⟩

private def data241_20_s0 : {v : ℕ // Piece 263505041412702261046875 219032254285430026410639 2147483648 228424390353154067282559 v} :=
  ⟨0, certify 263505041412702261046875 219032254285430026410639 2147483648 228424390353154067282559 0 (by decide +kernel)⟩

private def data241_20_s1 : {v : ℕ // Piece 263505041412702261046875 228424390353154067282559 2147483648 234047676220520904941454 v} :=
  ⟨1, certify 263505041412702261046875 228424390353154067282559 2147483648 234047676220520904941454 1 (by decide +kernel)⟩

private def data241_20_s2 : {v : ℕ // Piece 263505041412702261046875 234047676220520904941454 2147483648 14337691230132272987199 v} :=
  ⟨1, certify 263505041412702261046875 234047676220520904941454 2147483648 14337691230132272987199 1 (by decide +kernel)⟩

private def data241_20_s3 : {v : ℕ // Piece 263505041412702261046875 14337691230132272987199 962477609 238333427776372987050138 v} :=
  ⟨0, certify 263505041412702261046875 14337691230132272987199 962477609 238333427776372987050138 0 (by decide +kernel)⟩

private def data241_20 : Record := (263505041412702261046875, 219032254285430026410639, 7404928553, 238333427776372987050138, 0)

private def data241_20_cert : {o : Record // Valid o} :=
  ⟨data241_20, finish data241_20 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_20_s0.property data241_20_s1.property) data241_20_s2.property) data241_20_s3.property) (by decide +kernel)⟩

private def data241_21_s0 : {v : ℕ // Piece 263505041412702261046875 145362744569967376548879 2147483648 251499353095191739539249 v} :=
  ⟨0, certify 263505041412702261046875 145362744569967376548879 2147483648 251499353095191739539249 0 (by decide +kernel)⟩

private def data241_21_s1 : {v : ℕ // Piece 263505041412702261046875 251499353095191739539249 2147483648 25185634034460425195094 v} :=
  ⟨1, certify 263505041412702261046875 251499353095191739539249 2147483648 25185634034460425195094 1 (by decide +kernel)⟩

private def data241_21_s2 : {v : ℕ // Piece 263505041412702261046875 25185634034460425195094 2147483648 198380909160954315268164 v} :=
  ⟨0, certify 263505041412702261046875 25185634034460425195094 2147483648 198380909160954315268164 0 (by decide +kernel)⟩

private def data241_21_s3 : {v : ℕ // Piece 263505041412702261046875 198380909160954315268164 962477609 162636673130489860318593 v} :=
  ⟨1, certify 263505041412702261046875 198380909160954315268164 962477609 162636673130489860318593 1 (by decide +kernel)⟩

private def data241_21 : Record := (263505041412702261046875, 145362744569967376548879, 7404928553, 162636673130489860318593, 0)

private def data241_21_cert : {o : Record // Valid o} :=
  ⟨data241_21, finish data241_21 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_21_s0.property data241_21_s1.property) data241_21_s2.property) data241_21_s3.property) (by decide +kernel)⟩

private def data241_22_s0 : {v : ℕ // Piece 263505041412702261046875 71194043579079483336942 2147483648 75721609877349293222202 v} :=
  ⟨0, certify 263505041412702261046875 71194043579079483336942 2147483648 75721609877349293222202 0 (by decide +kernel)⟩

private def data241_22_s1 : {v : ℕ // Piece 263505041412702261046875 75721609877349293222202 2147483648 247321172760632779006512 v} :=
  ⟨0, certify 263505041412702261046875 75721609877349293222202 2147483648 247321172760632779006512 0 (by decide +kernel)⟩

private def data241_22_s2 : {v : ℕ // Piece 263505041412702261046875 247321172760632779006512 2147483648 142943657802223280445747 v} :=
  ⟨1, certify 263505041412702261046875 247321172760632779006512 2147483648 142943657802223280445747 1 (by decide +kernel)⟩

private def data241_22_s3 : {v : ℕ // Piece 263505041412702261046875 142943657802223280445747 962477609 38079085350768056772714 v} :=
  ⟨0, certify 263505041412702261046875 142943657802223280445747 962477609 38079085350768056772714 0 (by decide +kernel)⟩

private def data241_22 : Record := (263505041412702261046875, 71194043579079483336942, 7404928553, 38079085350768056772714, 1)

private def data241_22_cert : {o : Record // Valid o} :=
  ⟨data241_22, finish data241_22 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_22_s0.property data241_22_s1.property) data241_22_s2.property) data241_22_s3.property) (by decide +kernel)⟩

private def data241_23_s0 : {v : ℕ // Piece 263505041412702261046875 211602131846918738318475 2147483648 223005104882419531550850 v} :=
  ⟨0, certify 263505041412702261046875 211602131846918738318475 2147483648 223005104882419531550850 0 (by decide +kernel)⟩

private def data241_23_s1 : {v : ℕ // Piece 263505041412702261046875 223005104882419531550850 2147483648 233984885721064684848225 v} :=
  ⟨1, certify 263505041412702261046875 223005104882419531550850 2147483648 233984885721064684848225 1 (by decide +kernel)⟩

private def data241_23_s2 : {v : ℕ // Piece 263505041412702261046875 233984885721064684848225 2147483648 200052744590075542410600 v} :=
  ⟨1, certify 263505041412702261046875 233984885721064684848225 2147483648 200052744590075542410600 1 (by decide +kernel)⟩

private def data241_23_s3 : {v : ℕ // Piece 263505041412702261046875 200052744590075542410600 962477609 83858139809027655661575 v} :=
  ⟨1, certify 263505041412702261046875 200052744590075542410600 962477609 83858139809027655661575 1 (by decide +kernel)⟩

private def data241_23 : Record := (263505041412702261046875, 211602131846918738318475, 7404928553, 83858139809027655661575, 1)

private def data241_23_cert : {o : Record // Valid o} :=
  ⟨data241_23, finish data241_23 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_23_s0.property data241_23_s1.property) data241_23_s2.property) data241_23_s3.property) (by decide +kernel)⟩

private def data241_24_s0 : {v : ℕ // Piece 263505041412702261046875 103489180935449615877375 2147483648 221275211110954307433000 v} :=
  ⟨0, certify 263505041412702261046875 103489180935449615877375 2147483648 221275211110954307433000 0 (by decide +kernel)⟩

private def data241_24_s1 : {v : ℕ // Piece 263505041412702261046875 221275211110954307433000 2147483648 114454768993910591344875 v} :=
  ⟨0, certify 263505041412702261046875 221275211110954307433000 2147483648 114454768993910591344875 0 (by decide +kernel)⟩

private def data241_24_s2 : {v : ℕ // Piece 263505041412702261046875 114454768993910591344875 2147483648 41192259679468082847375 v} :=
  ⟨0, certify 263505041412702261046875 114454768993910591344875 2147483648 41192259679468082847375 0 (by decide +kernel)⟩

private def data241_24_s3 : {v : ℕ // Piece 263505041412702261046875 41192259679468082847375 962477609 197719010919468220777875 v} :=
  ⟨1, certify 263505041412702261046875 41192259679468082847375 962477609 197719010919468220777875 1 (by decide +kernel)⟩

private def data241_24 : Record := (263505041412702261046875, 103489180935449615877375, 7404928553, 197719010919468220777875, 1)

private def data241_24_cert : {o : Record // Valid o} :=
  ⟨data241_24, finish data241_24 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_24_s0.property data241_24_s1.property) data241_24_s2.property) data241_24_s3.property) (by decide +kernel)⟩

private def data241_25_s0 : {v : ℕ // Piece 263505041412702261046875 115616058944468471628750 2147483648 134379303544650465866250 v} :=
  ⟨0, certify 263505041412702261046875 115616058944468471628750 2147483648 134379303544650465866250 0 (by decide +kernel)⟩

private def data241_25_s1 : {v : ℕ // Piece 263505041412702261046875 134379303544650465866250 2147483648 240457768745285010228750 v} :=
  ⟨0, certify 263505041412702261046875 134379303544650465866250 2147483648 240457768745285010228750 0 (by decide +kernel)⟩

private def data241_25_s2 : {v : ℕ // Piece 263505041412702261046875 240457768745285010228750 2147483648 181679660894019584638125 v} :=
  ⟨1, certify 263505041412702261046875 240457768745285010228750 2147483648 181679660894019584638125 1 (by decide +kernel)⟩

private def data241_25_s3 : {v : ℕ // Piece 263505041412702261046875 181679660894019584638125 962477609 240062444006870013204375 v} :=
  ⟨1, certify 263505041412702261046875 181679660894019584638125 962477609 240062444006870013204375 1 (by decide +kernel)⟩

private def data241_25 : Record := (263505041412702261046875, 115616058944468471628750, 7404928553, 240062444006870013204375, 0)

private def data241_25_cert : {o : Record // Valid o} :=
  ⟨data241_25, finish data241_25 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_25_s0.property data241_25_s1.property) data241_25_s2.property) data241_25_s3.property) (by decide +kernel)⟩

private def data241_26_s0 : {v : ℕ // Piece 263505041412702261046875 194603036783441822786250 2147483648 14787925608363640858125 v} :=
  ⟨1, certify 263505041412702261046875 194603036783441822786250 2147483648 14787925608363640858125 1 (by decide +kernel)⟩

private def data241_26_s1 : {v : ℕ // Piece 263505041412702261046875 14787925608363640858125 2147483648 146610004585412047680000 v} :=
  ⟨1, certify 263505041412702261046875 14787925608363640858125 2147483648 146610004585412047680000 1 (by decide +kernel)⟩

private def data241_26_s2 : {v : ℕ // Piece 263505041412702261046875 146610004585412047680000 2147483648 96258670029512664423750 v} :=
  ⟨0, certify 263505041412702261046875 146610004585412047680000 2147483648 96258670029512664423750 0 (by decide +kernel)⟩

private def data241_26_s3 : {v : ℕ // Piece 263505041412702261046875 96258670029512664423750 962477609 133637052898316724631875 v} :=
  ⟨0, certify 263505041412702261046875 96258670029512664423750 962477609 133637052898316724631875 0 (by decide +kernel)⟩

private def data241_26 : Record := (263505041412702261046875, 194603036783441822786250, 7404928553, 133637052898316724631875, 0)

private def data241_26_cert : {o : Record // Valid o} :=
  ⟨data241_26, finish data241_26 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_26_s0.property data241_26_s1.property) data241_26_s2.property) data241_26_s3.property) (by decide +kernel)⟩

private def data241_27_s0 : {v : ℕ // Piece 263505041412702261046875 254418660674333217562500 2147483648 36345522953476173937500 v} :=
  ⟨0, certify 263505041412702261046875 254418660674333217562500 2147483648 36345522953476173937500 0 (by decide +kernel)⟩

private def data241_27_s1 : {v : ℕ // Piece 263505041412702261046875 36345522953476173937500 2147483648 118122949598797565296875 v} :=
  ⟨0, certify 263505041412702261046875 36345522953476173937500 2147483648 118122949598797565296875 0 (by decide +kernel)⟩

private def data241_27_s2 : {v : ℕ // Piece 263505041412702261046875 118122949598797565296875 2147483648 54518284430214260906250 v} :=
  ⟨1, certify 263505041412702261046875 118122949598797565296875 2147483648 54518284430214260906250 1 (by decide +kernel)⟩

private def data241_27_s3 : {v : ℕ // Piece 263505041412702261046875 54518284430214260906250 962477609 245332279935964174078125 v} :=
  ⟨0, certify 263505041412702261046875 54518284430214260906250 962477609 245332279935964174078125 0 (by decide +kernel)⟩

private def data241_27 : Record := (263505041412702261046875, 254418660674333217562500, 7404928553, 245332279935964174078125, 1)

private def data241_27_cert : {o : Record // Valid o} :=
  ⟨data241_27, finish data241_27 (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) (join (d := 263505041412702261046875) (by decide) data241_27_s0.property data241_27_s1.property) data241_27_s2.property) data241_27_s3.property) (by decide +kernel)⟩


private def runs241 : List Record := [data241_0, data241_1, data241_2, data241_3, data241_4, data241_5, data241_6, data241_7, data241_8, data241_9, data241_10, data241_11, data241_12, data241_13, data241_14, data241_15, data241_16, data241_17, data241_18, data241_19, data241_20, data241_21, data241_22, data241_23, data241_24, data241_25, data241_26, data241_27]

private lemma cert241 : ∀ o ∈ runs241, Valid o :=
  valid_cons (o := data241_0) data241_0_cert.property (
    valid_cons (o := data241_1) data241_1_cert.property (
    valid_cons (o := data241_2) data241_2_cert.property (
    valid_cons (o := data241_3) data241_3_cert.property (
    valid_cons (o := data241_4) data241_4_cert.property (
    valid_cons (o := data241_5) data241_5_cert.property (
    valid_cons (o := data241_6) data241_6_cert.property (
    valid_cons (o := data241_7) data241_7_cert.property (
    valid_cons (o := data241_8) data241_8_cert.property (
    valid_cons (o := data241_9) data241_9_cert.property (
    valid_cons (o := data241_10) data241_10_cert.property (
    valid_cons (o := data241_11) data241_11_cert.property (
    valid_cons (o := data241_12) data241_12_cert.property (
    valid_cons (o := data241_13) data241_13_cert.property (
    valid_cons (o := data241_14) data241_14_cert.property (
    valid_cons (o := data241_15) data241_15_cert.property (
    valid_cons (o := data241_16) data241_16_cert.property (
    valid_cons (o := data241_17) data241_17_cert.property (
    valid_cons (o := data241_18) data241_18_cert.property (
    valid_cons (o := data241_19) data241_19_cert.property (
    valid_cons (o := data241_20) data241_20_cert.property (
    valid_cons (o := data241_21) data241_21_cert.property (
    valid_cons (o := data241_22) data241_22_cert.property (
    valid_cons (o := data241_23) data241_23_cert.property (
    valid_cons (o := data241_24) data241_24_cert.property (
    valid_cons (o := data241_25) data241_25_cert.property (
    valid_cons (o := data241_26) data241_26_cert.property (
    valid_cons (o := data241_27) data241_27_cert.property (
    valid_empty))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row241 : Covered 241 29 42567525 :=
  col29 241 (by decide) runs241 [0, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert241 (by decide +kernel)

private def data249_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data249_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 v} :=
  ⟨0, certify 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 0 (by decide +kernel)⟩

private def data249_0_s2 : {v : ℕ // Piece 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 v} :=
  ⟨0, certify 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 0 (by decide +kernel)⟩

private def data249_0_s3 : {v : ℕ // Piece 48076088562799171875 22305564006608843416 1207421609 32410035424911456617 v} :=
  ⟨0, certify 48076088562799171875 22305564006608843416 1207421609 32410035424911456617 0 (by decide +kernel)⟩

private def data249_0 : Record := (48076088562799171875, 1, 7649872553, 32410035424911456617, 1)

private def data249_0_cert : {o : Record // Valid o} :=
  ⟨data249_0, finish data249_0 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_0_s0.property data249_0_s1.property) data249_0_s2.property) data249_0_s3.property) (by decide +kernel)⟩

private def data249_1_s0 : {v : ℕ // Piece 48076088562799171875 43892278684674720007 2147483648 28891968029449174717 v} :=
  ⟨0, certify 48076088562799171875 43892278684674720007 2147483648 28891968029449174717 0 (by decide +kernel)⟩

private def data249_1_s1 : {v : ℕ // Piece 48076088562799171875 28891968029449174717 2147483648 7112831170696343227 v} :=
  ⟨0, certify 48076088562799171875 28891968029449174717 2147483648 7112831170696343227 0 (by decide +kernel)⟩

private def data249_1_s2 : {v : ℕ // Piece 48076088562799171875 7112831170696343227 2147483648 24207380580357861412 v} :=
  ⟨0, certify 48076088562799171875 7112831170696343227 2147483648 24207380580357861412 0 (by decide +kernel)⟩

private def data249_1_s3 : {v : ℕ // Piece 48076088562799171875 24207380580357861412 1207421609 45913110336966717569 v} :=
  ⟨1, certify 48076088562799171875 24207380580357861412 1207421609 45913110336966717569 1 (by decide +kernel)⟩

private def data249_1 : Record := (48076088562799171875, 43892278684674720007, 7649872553, 45913110336966717569, 1)

private def data249_1_cert : {o : Record // Valid o} :=
  ⟨data249_1, finish data249_1 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_1_s0.property data249_1_s1.property) data249_1_s2.property) data249_1_s3.property) (by decide +kernel)⟩

private def data249_2_s0 : {v : ℕ // Piece 48076088562799171875 11900130380201679249 2147483648 17015219698372347594 v} :=
  ⟨1, certify 48076088562799171875 11900130380201679249 2147483648 17015219698372347594 1 (by decide +kernel)⟩

private def data249_2_s1 : {v : ℕ // Piece 48076088562799171875 17015219698372347594 2147483648 40926927140199573789 v} :=
  ⟨1, certify 48076088562799171875 17015219698372347594 2147483648 40926927140199573789 1 (by decide +kernel)⟩

private def data249_2_s2 : {v : ℕ // Piece 48076088562799171875 40926927140199573789 2147483648 31626109003601130834 v} :=
  ⟨0, certify 48076088562799171875 40926927140199573789 2147483648 31626109003601130834 0 (by decide +kernel)⟩

private def data249_2_s3 : {v : ℕ // Piece 48076088562799171875 31626109003601130834 1207421609 5156505620403718758 v} :=
  ⟨1, certify 48076088562799171875 31626109003601130834 1207421609 5156505620403718758 1 (by decide +kernel)⟩

private def data249_2 : Record := (48076088562799171875, 11900130380201679249, 7649872553, 5156505620403718758, 1)

private def data249_2_cert : {o : Record // Valid o} :=
  ⟨data249_2, finish data249_2 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_2_s0.property data249_2_s1.property) data249_2_s2.property) data249_2_s3.property) (by decide +kernel)⟩

private def data249_3_s0 : {v : ℕ // Piece 48076088562799171875 10445716639493681918 2147483648 29574793809105616208 v} :=
  ⟨1, certify 48076088562799171875 10445716639493681918 2147483648 29574793809105616208 1 (by decide +kernel)⟩

private def data249_3_s1 : {v : ℕ // Piece 48076088562799171875 29574793809105616208 2147483648 28973134566049459823 v} :=
  ⟨1, certify 48076088562799171875 29574793809105616208 2147483648 28973134566049459823 1 (by decide +kernel)⟩

private def data249_3_s2 : {v : ℕ // Piece 48076088562799171875 28973134566049459823 2147483648 22211160931726817513 v} :=
  ⟨1, certify 48076088562799171875 28973134566049459823 2147483648 22211160931726817513 1 (by decide +kernel)⟩

private def data249_3_s3 : {v : ℕ // Piece 48076088562799171875 22211160931726817513 1207421609 31200505466297226406 v} :=
  ⟨1, certify 48076088562799171875 22211160931726817513 1207421609 31200505466297226406 1 (by decide +kernel)⟩

private def data249_3 : Record := (48076088562799171875, 10445716639493681918, 7649872553, 31200505466297226406, 0)

private def data249_3_cert : {o : Record // Valid o} :=
  ⟨data249_3, finish data249_3 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_3_s0.property data249_3_s1.property) data249_3_s2.property) data249_3_s3.property) (by decide +kernel)⟩

private def data249_4_s0 : {v : ℕ // Piece 48076088562799171875 17895399020821182896 2147483648 1746828250278561401 v} :=
  ⟨0, certify 48076088562799171875 17895399020821182896 2147483648 1746828250278561401 0 (by decide +kernel)⟩

private def data249_4_s1 : {v : ℕ // Piece 48076088562799171875 1746828250278561401 2147483648 8779759912755168806 v} :=
  ⟨1, certify 48076088562799171875 1746828250278561401 2147483648 8779759912755168806 1 (by decide +kernel)⟩

private def data249_4_s2 : {v : ℕ // Piece 48076088562799171875 8779759912755168806 2147483648 46803538992596803361 v} :=
  ⟨1, certify 48076088562799171875 8779759912755168806 2147483648 46803538992596803361 1 (by decide +kernel)⟩

private def data249_4_s3 : {v : ℕ // Piece 48076088562799171875 46803538992596803361 1207421609 32554268787576954082 v} :=
  ⟨0, certify 48076088562799171875 46803538992596803361 1207421609 32554268787576954082 0 (by decide +kernel)⟩

private def data249_4 : Record := (48076088562799171875, 17895399020821182896, 7649872553, 32554268787576954082, 0)

private def data249_4_cert : {o : Record // Valid o} :=
  ⟨data249_4, finish data249_4 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_4_s0.property data249_4_s1.property) data249_4_s2.property) data249_4_s3.property) (by decide +kernel)⟩

private def data249_5_s0 : {v : ℕ // Piece 48076088562799171875 20917395371662517847 2147483648 12478888756567932132 v} :=
  ⟨1, certify 48076088562799171875 20917395371662517847 2147483648 12478888756567932132 1 (by decide +kernel)⟩

private def data249_5_s1 : {v : ℕ // Piece 48076088562799171875 12478888756567932132 2147483648 19531634862672781842 v} :=
  ⟨0, certify 48076088562799171875 12478888756567932132 2147483648 19531634862672781842 0 (by decide +kernel)⟩

private def data249_5_s2 : {v : ℕ // Piece 48076088562799171875 19531634862672781842 2147483648 32223922189715523477 v} :=
  ⟨0, certify 48076088562799171875 19531634862672781842 2147483648 32223922189715523477 0 (by decide +kernel)⟩

private def data249_5_s3 : {v : ℕ // Piece 48076088562799171875 32223922189715523477 1207421609 7984822949538024849 v} :=
  ⟨1, certify 48076088562799171875 32223922189715523477 1207421609 7984822949538024849 1 (by decide +kernel)⟩

private def data249_5 : Record := (48076088562799171875, 20917395371662517847, 7649872553, 7984822949538024849, 0)

private def data249_5_cert : {o : Record // Valid o} :=
  ⟨data249_5, finish data249_5 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_5_s0.property data249_5_s1.property) data249_5_s2.property) data249_5_s3.property) (by decide +kernel)⟩

private def data249_6_s0 : {v : ℕ // Piece 48076088562799171875 3761475851992075879 2147483648 14634628084224844999 v} :=
  ⟨0, certify 48076088562799171875 3761475851992075879 2147483648 14634628084224844999 0 (by decide +kernel)⟩

private def data249_6_s1 : {v : ℕ // Piece 48076088562799171875 14634628084224844999 2147483648 31839237880864017094 v} :=
  ⟨0, certify 48076088562799171875 14634628084224844999 2147483648 31839237880864017094 0 (by decide +kernel)⟩

private def data249_6_s2 : {v : ℕ // Piece 48076088562799171875 31839237880864017094 2147483648 8692703779119078289 v} :=
  ⟨0, certify 48076088562799171875 31839237880864017094 2147483648 8692703779119078289 0 (by decide +kernel)⟩

private def data249_6_s3 : {v : ℕ // Piece 48076088562799171875 8692703779119078289 1207421609 33503311111120235093 v} :=
  ⟨1, certify 48076088562799171875 8692703779119078289 1207421609 33503311111120235093 1 (by decide +kernel)⟩

private def data249_6 : Record := (48076088562799171875, 3761475851992075879, 7649872553, 33503311111120235093, 1)

private def data249_6_cert : {o : Record // Valid o} :=
  ⟨data249_6, finish data249_6 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_6_s0.property data249_6_s1.property) data249_6_s2.property) data249_6_s3.property) (by decide +kernel)⟩

private def data249_7_s0 : {v : ℕ // Piece 48076088562799171875 17886552370900574953 2147483648 40740019024697885293 v} :=
  ⟨0, certify 48076088562799171875 17886552370900574953 2147483648 40740019024697885293 0 (by decide +kernel)⟩

private def data249_7_s1 : {v : ℕ // Piece 48076088562799171875 40740019024697885293 2147483648 31414314935191342708 v} :=
  ⟨0, certify 48076088562799171875 40740019024697885293 2147483648 31414314935191342708 0 (by decide +kernel)⟩

private def data249_7_s2 : {v : ℕ // Piece 48076088562799171875 31414314935191342708 2147483648 1164485714920668823 v} :=
  ⟨1, certify 48076088562799171875 31414314935191342708 2147483648 1164485714920668823 1 (by decide +kernel)⟩

private def data249_7_s3 : {v : ℕ // Piece 48076088562799171875 1164485714920668823 1207421609 28941790445150829626 v} :=
  ⟨0, certify 48076088562799171875 1164485714920668823 1207421609 28941790445150829626 0 (by decide +kernel)⟩

private def data249_7 : Record := (48076088562799171875, 17886552370900574953, 7649872553, 28941790445150829626, 1)

private def data249_7_cert : {o : Record // Valid o} :=
  ⟨data249_7, finish data249_7 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_7_s0.property data249_7_s1.property) data249_7_s2.property) data249_7_s3.property) (by decide +kernel)⟩

private def data249_8_s0 : {v : ℕ // Piece 48076088562799171875 31882847019235067781 2147483648 4796807140254896586 v} :=
  ⟨0, certify 48076088562799171875 31882847019235067781 2147483648 4796807140254896586 0 (by decide +kernel)⟩

private def data249_8_s1 : {v : ℕ // Piece 48076088562799171875 4796807140254896586 2147483648 17234894669033997666 v} :=
  ⟨0, certify 48076088562799171875 4796807140254896586 2147483648 17234894669033997666 0 (by decide +kernel)⟩

private def data249_8_s2 : {v : ℕ // Piece 48076088562799171875 17234894669033997666 2147483648 13599571736628314271 v} :=
  ⟨0, certify 48076088562799171875 17234894669033997666 2147483648 13599571736628314271 0 (by decide +kernel)⟩

private def data249_8_s3 : {v : ℕ // Piece 48076088562799171875 13599571736628314271 1207421609 11559946725117019377 v} :=
  ⟨0, certify 48076088562799171875 13599571736628314271 1207421609 11559946725117019377 0 (by decide +kernel)⟩

private def data249_8 : Record := (48076088562799171875, 31882847019235067781, 7649872553, 11559946725117019377, 0)

private def data249_8_cert : {o : Record // Valid o} :=
  ⟨data249_8, finish data249_8 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_8_s0.property data249_8_s1.property) data249_8_s2.property) data249_8_s3.property) (by decide +kernel)⟩

private def data249_9_s0 : {v : ℕ // Piece 48076088562799171875 6685115356528280417 2147483648 7856937113015632427 v} :=
  ⟨0, certify 48076088562799171875 6685115356528280417 2147483648 7856937113015632427 0 (by decide +kernel)⟩

private def data249_9_s1 : {v : ℕ // Piece 48076088562799171875 7856937113015632427 2147483648 34677007795015432862 v} :=
  ⟨1, certify 48076088562799171875 7856937113015632427 2147483648 34677007795015432862 1 (by decide +kernel)⟩

private def data249_9_s2 : {v : ℕ // Piece 48076088562799171875 34677007795015432862 2147483648 1912747916018200097 v} :=
  ⟨1, certify 48076088562799171875 34677007795015432862 2147483648 1912747916018200097 1 (by decide +kernel)⟩

private def data249_9_s3 : {v : ℕ // Piece 48076088562799171875 1912747916018200097 1207421609 24212985577776481789 v} :=
  ⟨0, certify 48076088562799171875 1912747916018200097 1207421609 24212985577776481789 0 (by decide +kernel)⟩

private def data249_9 : Record := (48076088562799171875, 6685115356528280417, 7649872553, 24212985577776481789, 0)

private def data249_9_cert : {o : Record // Valid o} :=
  ⟨data249_9, finish data249_9 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_9_s0.property data249_9_s1.property) data249_9_s2.property) data249_9_s3.property) (by decide +kernel)⟩

private def data249_10_s0 : {v : ℕ // Piece 48076088562799171875 1119493441029390119 2147483648 40669359497162729564 v} :=
  ⟨0, certify 48076088562799171875 1119493441029390119 2147483648 40669359497162729564 0 (by decide +kernel)⟩

private def data249_10_s1 : {v : ℕ // Piece 48076088562799171875 40669359497162729564 2147483648 46873200895254766109 v} :=
  ⟨0, certify 48076088562799171875 40669359497162729564 2147483648 46873200895254766109 0 (by decide +kernel)⟩

private def data249_10_s2 : {v : ℕ // Piece 48076088562799171875 46873200895254766109 2147483648 20070311089826934629 v} :=
  ⟨1, certify 48076088562799171875 46873200895254766109 2147483648 20070311089826934629 1 (by decide +kernel)⟩

private def data249_10_s3 : {v : ℕ // Piece 48076088562799171875 20070311089826934629 1207421609 47711705470987201798 v} :=
  ⟨0, certify 48076088562799171875 20070311089826934629 1207421609 47711705470987201798 0 (by decide +kernel)⟩

private def data249_10 : Record := (48076088562799171875, 1119493441029390119, 7649872553, 47711705470987201798, 1)

private def data249_10_cert : {o : Record // Valid o} :=
  ⟨data249_10, finish data249_10 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_10_s0.property data249_10_s1.property) data249_10_s2.property) data249_10_s3.property) (by decide +kernel)⟩

private def data249_11_s0 : {v : ℕ // Piece 48076088562799171875 5645677595697755133 2147483648 42479660857834472748 v} :=
  ⟨0, certify 48076088562799171875 5645677595697755133 2147483648 42479660857834472748 0 (by decide +kernel)⟩

private def data249_11_s1 : {v : ℕ // Piece 48076088562799171875 42479660857834472748 2147483648 5977887631764877563 v} :=
  ⟨1, certify 48076088562799171875 42479660857834472748 2147483648 5977887631764877563 1 (by decide +kernel)⟩

private def data249_11_s2 : {v : ℕ // Piece 48076088562799171875 5977887631764877563 2147483648 16974378396936816828 v} :=
  ⟨0, certify 48076088562799171875 5977887631764877563 2147483648 16974378396936816828 0 (by decide +kernel)⟩

private def data249_11_s3 : {v : ℕ // Piece 48076088562799171875 16974378396936816828 1207421609 15508888732173065061 v} :=
  ⟨0, certify 48076088562799171875 16974378396936816828 1207421609 15508888732173065061 0 (by decide +kernel)⟩

private def data249_11 : Record := (48076088562799171875, 5645677595697755133, 7649872553, 15508888732173065061, 1)

private def data249_11_cert : {o : Record // Valid o} :=
  ⟨data249_11, finish data249_11 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_11_s0.property data249_11_s1.property) data249_11_s2.property) data249_11_s3.property) (by decide +kernel)⟩

private def data249_12_s0 : {v : ℕ // Piece 48076088562799171875 15823271722977383521 2147483648 46934754959254140151 v} :=
  ⟨0, certify 48076088562799171875 15823271722977383521 2147483648 46934754959254140151 0 (by decide +kernel)⟩

private def data249_12_s1 : {v : ℕ // Piece 48076088562799171875 46934754959254140151 2147483648 12921231063257078806 v} :=
  ⟨0, certify 48076088562799171875 46934754959254140151 2147483648 12921231063257078806 0 (by decide +kernel)⟩

private def data249_12_s2 : {v : ℕ // Piece 48076088562799171875 12921231063257078806 2147483648 21389581677940310236 v} :=
  ⟨0, certify 48076088562799171875 12921231063257078806 2147483648 21389581677940310236 0 (by decide +kernel)⟩

private def data249_12_s3 : {v : ℕ // Piece 48076088562799171875 21389581677940310236 1207421609 19647057624913802207 v} :=
  ⟨1, certify 48076088562799171875 21389581677940310236 1207421609 19647057624913802207 1 (by decide +kernel)⟩

private def data249_12 : Record := (48076088562799171875, 15823271722977383521, 7649872553, 19647057624913802207, 1)

private def data249_12_cert : {o : Record // Valid o} :=
  ⟨data249_12, finish data249_12 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_12_s0.property data249_12_s1.property) data249_12_s2.property) data249_12_s3.property) (by decide +kernel)⟩

private def data249_13_s0 : {v : ℕ // Piece 48076088562799171875 44126160044761560097 2147483648 25362569582773648132 v} :=
  ⟨1, certify 48076088562799171875 44126160044761560097 2147483648 25362569582773648132 1 (by decide +kernel)⟩

private def data249_13_s1 : {v : ℕ // Piece 48076088562799171875 25362569582773648132 2147483648 37654549284860384092 v} :=
  ⟨0, certify 48076088562799171875 25362569582773648132 2147483648 37654549284860384092 0 (by decide +kernel)⟩

private def data249_13_s2 : {v : ℕ // Piece 48076088562799171875 37654549284860384092 2147483648 39859832191605161977 v} :=
  ⟨0, certify 48076088562799171875 37654549284860384092 2147483648 39859832191605161977 0 (by decide +kernel)⟩

private def data249_13_s3 : {v : ℕ // Piece 48076088562799171875 39859832191605161977 1207421609 9248173730730124349 v} :=
  ⟨0, certify 48076088562799171875 39859832191605161977 1207421609 9248173730730124349 0 (by decide +kernel)⟩

private def data249_13 : Record := (48076088562799171875, 44126160044761560097, 7649872553, 9248173730730124349, 1)

private def data249_13_cert : {o : Record // Valid o} :=
  ⟨data249_13, finish data249_13 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_13_s0.property data249_13_s1.property) data249_13_s2.property) data249_13_s3.property) (by decide +kernel)⟩

private def data249_14_s0 : {v : ℕ // Piece 48076088562799171875 35123804959885657629 2147483648 37395631169413113624 v} :=
  ⟨0, certify 48076088562799171875 35123804959885657629 2147483648 37395631169413113624 0 (by decide +kernel)⟩

private def data249_14_s1 : {v : ℕ // Piece 48076088562799171875 37395631169413113624 2147483648 20013066270321438219 v} :=
  ⟨0, certify 48076088562799171875 37395631169413113624 2147483648 20013066270321438219 0 (by decide +kernel)⟩

private def data249_14_s2 : {v : ℕ // Piece 48076088562799171875 20013066270321438219 2147483648 11352491685739914414 v} :=
  ⟨0, certify 48076088562799171875 20013066270321438219 2147483648 11352491685739914414 0 (by decide +kernel)⟩

private def data249_14_s3 : {v : ℕ // Piece 48076088562799171875 11352491685739914414 1207421609 5514337463143018593 v} :=
  ⟨1, certify 48076088562799171875 11352491685739914414 1207421609 5514337463143018593 1 (by decide +kernel)⟩

private def data249_14 : Record := (48076088562799171875, 35123804959885657629, 7649872553, 5514337463143018593, 1)

private def data249_14_cert : {o : Record // Valid o} :=
  ⟨data249_14, finish data249_14 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_14_s0.property data249_14_s1.property) data249_14_s2.property) data249_14_s3.property) (by decide +kernel)⟩

private def data249_15_s0 : {v : ℕ // Piece 48076088562799171875 14530974424460586578 2147483648 16997949444751901918 v} :=
  ⟨0, certify 48076088562799171875 14530974424460586578 2147483648 16997949444751901918 0 (by decide +kernel)⟩

private def data249_15_s1 : {v : ℕ // Piece 48076088562799171875 16997949444751901918 2147483648 6047338480119717458 v} :=
  ⟨1, certify 48076088562799171875 16997949444751901918 2147483648 6047338480119717458 1 (by decide +kernel)⟩

private def data249_15_s2 : {v : ℕ // Piece 48076088562799171875 6047338480119717458 2147483648 18836714871488442323 v} :=
  ⟨1, certify 48076088562799171875 6047338480119717458 2147483648 18836714871488442323 1 (by decide +kernel)⟩

private def data249_15_s3 : {v : ℕ // Piece 48076088562799171875 18836714871488442323 1207421609 11418007638229736626 v} :=
  ⟨1, certify 48076088562799171875 18836714871488442323 1207421609 11418007638229736626 1 (by decide +kernel)⟩

private def data249_15 : Record := (48076088562799171875, 14530974424460586578, 7649872553, 11418007638229736626, 1)

private def data249_15_cert : {o : Record // Valid o} :=
  ⟨data249_15, finish data249_15 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_15_s0.property data249_15_s1.property) data249_15_s2.property) data249_15_s3.property) (by decide +kernel)⟩

private def data249_16_s0 : {v : ℕ // Piece 48076088562799171875 15419763343257584276 2147483648 27582019910034221681 v} :=
  ⟨0, certify 48076088562799171875 15419763343257584276 2147483648 27582019910034221681 0 (by decide +kernel)⟩

private def data249_16_s1 : {v : ℕ // Piece 48076088562799171875 27582019910034221681 2147483648 18680784507341661236 v} :=
  ⟨1, certify 48076088562799171875 27582019910034221681 2147483648 18680784507341661236 1 (by decide +kernel)⟩

private def data249_16_s2 : {v : ℕ // Piece 48076088562799171875 18680784507341661236 2147483648 3735924481990836191 v} :=
  ⟨1, certify 48076088562799171875 18680784507341661236 2147483648 3735924481990836191 1 (by decide +kernel)⟩

private def data249_16_s3 : {v : ℕ // Piece 48076088562799171875 3735924481990836191 1207421609 46593407541031432417 v} :=
  ⟨0, certify 48076088562799171875 3735924481990836191 1207421609 46593407541031432417 0 (by decide +kernel)⟩

private def data249_16 : Record := (48076088562799171875, 15419763343257584276, 7649872553, 46593407541031432417, 0)

private def data249_16_cert : {o : Record // Valid o} :=
  ⟨data249_16, finish data249_16 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_16_s0.property data249_16_s1.property) data249_16_s2.property) data249_16_s3.property) (by decide +kernel)⟩

private def data249_17_s0 : {v : ℕ // Piece 48076088562799171875 29318051434244699007 2147483648 15924844628847554967 v} :=
  ⟨0, certify 48076088562799171875 29318051434244699007 2147483648 15924844628847554967 0 (by decide +kernel)⟩

private def data249_17_s1 : {v : ℕ // Piece 48076088562799171875 15924844628847554967 2147483648 30844662745917365352 v} :=
  ⟨1, certify 48076088562799171875 15924844628847554967 2147483648 30844662745917365352 1 (by decide +kernel)⟩

private def data249_17_s2 : {v : ℕ // Piece 48076088562799171875 30844662745917365352 2147483648 42422579197486484787 v} :=
  ⟨0, certify 48076088562799171875 30844662745917365352 2147483648 42422579197486484787 0 (by decide +kernel)⟩

private def data249_17_s3 : {v : ℕ // Piece 48076088562799171875 42422579197486484787 1207421609 17312293527774573069 v} :=
  ⟨0, certify 48076088562799171875 42422579197486484787 1207421609 17312293527774573069 0 (by decide +kernel)⟩

private def data249_17 : Record := (48076088562799171875, 29318051434244699007, 7649872553, 17312293527774573069, 1)

private def data249_17_cert : {o : Record // Valid o} :=
  ⟨data249_17, finish data249_17 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_17_s0.property data249_17_s1.property) data249_17_s2.property) data249_17_s3.property) (by decide +kernel)⟩

private def data249_18_s0 : {v : ℕ // Piece 48076088562799171875 25517253015024037749 2147483648 12765042541512086094 v} :=
  ⟨1, certify 48076088562799171875 25517253015024037749 2147483648 12765042541512086094 1 (by decide +kernel)⟩

private def data249_18_s1 : {v : ℕ // Piece 48076088562799171875 12765042541512086094 2147483648 29215572017058045414 v} :=
  ⟨0, certify 48076088562799171875 12765042541512086094 2147483648 29215572017058045414 0 (by decide +kernel)⟩

private def data249_18_s2 : {v : ℕ // Piece 48076088562799171875 29215572017058045414 2147483648 22234450691786719959 v} :=
  ⟨1, certify 48076088562799171875 29215572017058045414 2147483648 22234450691786719959 1 (by decide +kernel)⟩

private def data249_18_s3 : {v : ℕ // Piece 48076088562799171875 22234450691786719959 1207421609 12386558327538258 v} :=
  ⟨0, certify 48076088562799171875 22234450691786719959 1207421609 12386558327538258 0 (by decide +kernel)⟩

private def data249_18 : Record := (48076088562799171875, 25517253015024037749, 7649872553, 12386558327538258, 0)

private def data249_18_cert : {o : Record // Valid o} :=
  ⟨data249_18, finish data249_18 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_18_s0.property data249_18_s1.property) data249_18_s2.property) data249_18_s3.property) (by decide +kernel)⟩

private def data249_19_s0 : {v : ℕ // Piece 48076088562799171875 18832262301134023293 2147483648 42459872914198526958 v} :=
  ⟨1, certify 48076088562799171875 18832262301134023293 2147483648 42459872914198526958 1 (by decide +kernel)⟩

private def data249_19_s1 : {v : ℕ // Piece 48076088562799171875 42459872914198526958 2147483648 36280755610592458698 v} :=
  ⟨1, certify 48076088562799171875 42459872914198526958 2147483648 36280755610592458698 1 (by decide +kernel)⟩

private def data249_19_s2 : {v : ℕ // Piece 48076088562799171875 36280755610592458698 2147483648 34747839947410142013 v} :=
  ⟨1, certify 48076088562799171875 36280755610592458698 2147483648 34747839947410142013 1 (by decide +kernel)⟩

private def data249_19_s3 : {v : ℕ // Piece 48076088562799171875 34747839947410142013 1207421609 35332623902466479781 v} :=
  ⟨1, certify 48076088562799171875 34747839947410142013 1207421609 35332623902466479781 1 (by decide +kernel)⟩

private def data249_19 : Record := (48076088562799171875, 18832262301134023293, 7649872553, 35332623902466479781, 0)

private def data249_19_cert : {o : Record // Valid o} :=
  ⟨data249_19, finish data249_19 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_19_s0.property data249_19_s1.property) data249_19_s2.property) data249_19_s3.property) (by decide +kernel)⟩

private def data249_20_s0 : {v : ℕ // Piece 48076088562799171875 21118015066001243400 2147483648 47499658729297492275 v} :=
  ⟨1, certify 48076088562799171875 21118015066001243400 2147483648 47499658729297492275 1 (by decide +kernel)⟩

private def data249_20_s1 : {v : ℕ // Piece 48076088562799171875 47499658729297492275 2147483648 14278606636838488650 v} :=
  ⟨1, certify 48076088562799171875 47499658729297492275 2147483648 14278606636838488650 1 (by decide +kernel)⟩

private def data249_20_s2 : {v : ℕ // Piece 48076088562799171875 14278606636838488650 2147483648 27265061515880157525 v} :=
  ⟨1, certify 48076088562799171875 14278606636838488650 2147483648 27265061515880157525 1 (by decide +kernel)⟩

private def data249_20_s3 : {v : ℕ // Piece 48076088562799171875 27265061515880157525 1207421609 34928051082968546550 v} :=
  ⟨0, certify 48076088562799171875 27265061515880157525 1207421609 34928051082968546550 0 (by decide +kernel)⟩

private def data249_20 : Record := (48076088562799171875, 21118015066001243400, 7649872553, 34928051082968546550, 1)

private def data249_20_cert : {o : Record // Valid o} :=
  ⟨data249_20, finish data249_20 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_20_s0.property data249_20_s1.property) data249_20_s2.property) data249_20_s3.property) (by decide +kernel)⟩

private def data249_21_s0 : {v : ℕ // Piece 48076088562799171875 9729073575325877625 2147483648 10240856508660878250 v} :=
  ⟨1, certify 48076088562799171875 9729073575325877625 2147483648 10240856508660878250 1 (by decide +kernel)⟩

private def data249_21_s1 : {v : ℕ // Piece 48076088562799171875 10240856508660878250 2147483648 41774369292837319500 v} :=
  ⟨1, certify 48076088562799171875 10240856508660878250 2147483648 41774369292837319500 1 (by decide +kernel)⟩

private def data249_21_s2 : {v : ℕ // Piece 48076088562799171875 41774369292837319500 2147483648 32652709983705857625 v} :=
  ⟨0, certify 48076088562799171875 41774369292837319500 2147483648 32652709983705857625 0 (by decide +kernel)⟩

private def data249_21_s3 : {v : ℕ // Piece 48076088562799171875 32652709983705857625 1207421609 39859812878785619625 v} :=
  ⟨1, certify 48076088562799171875 32652709983705857625 1207421609 39859812878785619625 1 (by decide +kernel)⟩

private def data249_21 : Record := (48076088562799171875, 9729073575325877625, 7649872553, 39859812878785619625, 1)

private def data249_21_cert : {o : Record // Valid o} :=
  ⟨data249_21, finish data249_21 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_21_s0.property data249_21_s1.property) data249_21_s2.property) data249_21_s3.property) (by decide +kernel)⟩

private def data249_22_s0 : {v : ℕ // Piece 48076088562799171875 40086876210079072500 2147483648 8965661517424513125 v} :=
  ⟨0, certify 48076088562799171875 40086876210079072500 2147483648 8965661517424513125 0 (by decide +kernel)⟩

private def data249_22_s1 : {v : ℕ // Piece 48076088562799171875 8965661517424513125 2147483648 47575565354307453750 v} :=
  ⟨1, certify 48076088562799171875 8965661517424513125 2147483648 47575565354307453750 1 (by decide +kernel)⟩

private def data249_22_s2 : {v : ℕ // Piece 48076088562799171875 47575565354307453750 2147483648 12425788897330410000 v} :=
  ⟨1, certify 48076088562799171875 47575565354307453750 2147483648 12425788897330410000 1 (by decide +kernel)⟩

private def data249_22_s3 : {v : ℕ // Piece 48076088562799171875 12425788897330410000 1207421609 41614809290882060625 v} :=
  ⟨1, certify 48076088562799171875 12425788897330410000 1207421609 41614809290882060625 1 (by decide +kernel)⟩

private def data249_22 : Record := (48076088562799171875, 40086876210079072500, 7649872553, 41614809290882060625, 1)

private def data249_22_cert : {o : Record // Valid o} :=
  ⟨data249_22, finish data249_22 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_22_s0.property data249_22_s1.property) data249_22_s2.property) data249_22_s3.property) (by decide +kernel)⟩

private def data249_23_s0 : {v : ℕ // Piece 48076088562799171875 16914333846541910625 2147483648 27102980055449182500 v} :=
  ⟨0, certify 48076088562799171875 16914333846541910625 2147483648 27102980055449182500 0 (by decide +kernel)⟩

private def data249_23_s1 : {v : ℕ // Piece 48076088562799171875 27102980055449182500 2147483648 11081747338216891875 v} :=
  ⟨1, certify 48076088562799171875 27102980055449182500 2147483648 11081747338216891875 1 (by decide +kernel)⟩

private def data249_23_s2 : {v : ℕ // Piece 48076088562799171875 11081747338216891875 2147483648 46009249321107476250 v} :=
  ⟨0, certify 48076088562799171875 11081747338216891875 2147483648 46009249321107476250 0 (by decide +kernel)⟩

private def data249_23_s3 : {v : ℕ // Piece 48076088562799171875 46009249321107476250 1207421609 9868706842348777500 v} :=
  ⟨0, certify 48076088562799171875 46009249321107476250 1207421609 9868706842348777500 0 (by decide +kernel)⟩

private def data249_23 : Record := (48076088562799171875, 16914333846541910625, 7649872553, 9868706842348777500, 1)

private def data249_23_cert : {o : Record // Valid o} :=
  ⟨data249_23, finish data249_23 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_23_s0.property data249_23_s1.property) data249_23_s2.property) data249_23_s3.property) (by decide +kernel)⟩

private def data249_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data249_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 0 (by decide +kernel)⟩

private def data249_24_s2 : {v : ℕ // Piece 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 v} :=
  ⟨1, certify 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 1 (by decide +kernel)⟩

private def data249_24_s3 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 1207421609 36981606586768593750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 1207421609 36981606586768593750 1 (by decide +kernel)⟩

private def data249_24 : Record := (48076088562799171875, 22188963952061156250, 7649872553, 36981606586768593750, 1)

private def data249_24_cert : {o : Record // Valid o} :=
  ⟨data249_24, finish data249_24 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data249_24_s0.property data249_24_s1.property) data249_24_s2.property) data249_24_s3.property) (by decide +kernel)⟩


private def runs249 : List Record := [data249_0, data249_1, data249_2, data249_3, data249_4, data249_5, data249_6, data249_7, data249_8, data249_9, data249_10, data249_11, data249_12, data249_13, data249_14, data249_15, data249_16, data249_17, data249_18, data249_19, data249_20, data249_21, data249_22, data249_23, data249_24]

private lemma cert249 : ∀ o ∈ runs249, Valid o :=
  valid_cons (o := data249_0) data249_0_cert.property (
    valid_cons (o := data249_1) data249_1_cert.property (
    valid_cons (o := data249_2) data249_2_cert.property (
    valid_cons (o := data249_3) data249_3_cert.property (
    valid_cons (o := data249_4) data249_4_cert.property (
    valid_cons (o := data249_5) data249_5_cert.property (
    valid_cons (o := data249_6) data249_6_cert.property (
    valid_cons (o := data249_7) data249_7_cert.property (
    valid_cons (o := data249_8) data249_8_cert.property (
    valid_cons (o := data249_9) data249_9_cert.property (
    valid_cons (o := data249_10) data249_10_cert.property (
    valid_cons (o := data249_11) data249_11_cert.property (
    valid_cons (o := data249_12) data249_12_cert.property (
    valid_cons (o := data249_13) data249_13_cert.property (
    valid_cons (o := data249_14) data249_14_cert.property (
    valid_cons (o := data249_15) data249_15_cert.property (
    valid_cons (o := data249_16) data249_16_cert.property (
    valid_cons (o := data249_17) data249_17_cert.property (
    valid_cons (o := data249_18) data249_18_cert.property (
    valid_cons (o := data249_19) data249_19_cert.property (
    valid_cons (o := data249_20) data249_20_cert.property (
    valid_cons (o := data249_21) data249_21_cert.property (
    valid_cons (o := data249_22) data249_22_cert.property (
    valid_cons (o := data249_23) data249_23_cert.property (
    valid_cons (o := data249_24) data249_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row249 : Covered 249 26 225225 :=
  col26 249 (by decide) runs249 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert249 (by decide +kernel)

private def data253_0_s0 : {v : ℕ // Piece 9086380738369043484375 1 2147483648 7076584807945133256031 v} :=
  ⟨0, certify 9086380738369043484375 1 2147483648 7076584807945133256031 0 (by decide +kernel)⟩

private def data253_0_s1 : {v : ℕ // Piece 9086380738369043484375 7076584807945133256031 2147483648 6565137312502526247961 v} :=
  ⟨1, certify 9086380738369043484375 7076584807945133256031 2147483648 6565137312502526247961 1 (by decide +kernel)⟩

private def data253_0_s2 : {v : ℕ // Piece 9086380738369043484375 6565137312502526247961 2147483648 7618327556928877999666 v} :=
  ⟨0, certify 9086380738369043484375 6565137312502526247961 2147483648 7618327556928877999666 0 (by decide +kernel)⟩

private def data253_0_s3 : {v : ℕ // Piece 9086380738369043484375 7618327556928877999666 1329893609 2596271655019883402867 v} :=
  ⟨0, certify 9086380738369043484375 7618327556928877999666 1329893609 2596271655019883402867 0 (by decide +kernel)⟩

private def data253_0 : Record := (9086380738369043484375, 1, 7772344553, 2596271655019883402867, 1)

private def data253_0_cert : {o : Record // Valid o} :=
  ⟨data253_0, finish data253_0 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_0_s0.property data253_0_s1.property) data253_0_s2.property) data253_0_s3.property) (by decide +kernel)⟩

private def data253_1_s0 : {v : ℕ // Piece 9086380738369043484375 5992234523474522122454 2147483648 3281681987383304941949 v} :=
  ⟨0, certify 9086380738369043484375 5992234523474522122454 2147483648 3281681987383304941949 0 (by decide +kernel)⟩

private def data253_1_s1 : {v : ℕ // Piece 9086380738369043484375 3281681987383304941949 2147483648 1977385704539182785044 v} :=
  ⟨1, certify 9086380738369043484375 3281681987383304941949 2147483648 1977385704539182785044 1 (by decide +kernel)⟩

private def data253_1_s2 : {v : ℕ // Piece 9086380738369043484375 1977385704539182785044 2147483648 3974885458480820490989 v} :=
  ⟨1, certify 9086380738369043484375 1977385704539182785044 2147483648 3974885458480820490989 1 (by decide +kernel)⟩

private def data253_1_s3 : {v : ℕ // Piece 9086380738369043484375 3974885458480820490989 1329893609 7427470373238470472493 v} :=
  ⟨0, certify 9086380738369043484375 3974885458480820490989 1329893609 7427470373238470472493 0 (by decide +kernel)⟩

private def data253_1 : Record := (9086380738369043484375, 5992234523474522122454, 7772344553, 7427470373238470472493, 0)

private def data253_1_cert : {o : Record // Valid o} :=
  ⟨data253_1, finish data253_1 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_1_s0.property data253_1_s1.property) data253_1_s2.property) data253_1_s3.property) (by decide +kernel)⟩

private def data253_2_s0 : {v : ℕ // Piece 9086380738369043484375 5876925510906477759580 2147483648 4443056143425370198855 v} :=
  ⟨0, certify 9086380738369043484375 5876925510906477759580 2147483648 4443056143425370198855 0 (by decide +kernel)⟩

private def data253_2_s1 : {v : ℕ // Piece 9086380738369043484375 4443056143425370198855 2147483648 2176111730947016638255 v} :=
  ⟨0, certify 9086380738369043484375 4443056143425370198855 2147483648 2176111730947016638255 0 (by decide +kernel)⟩

private def data253_2_s2 : {v : ℕ // Piece 9086380738369043484375 2176111730947016638255 2147483648 7303914054941390784655 v} :=
  ⟨1, certify 9086380738369043484375 2176111730947016638255 2147483648 7303914054941390784655 1 (by decide +kernel)⟩

private def data253_2_s3 : {v : ℕ // Piece 9086380738369043484375 7303914054941390784655 1329893609 5667743519929611418985 v} :=
  ⟨0, certify 9086380738369043484375 7303914054941390784655 1329893609 5667743519929611418985 0 (by decide +kernel)⟩

private def data253_2 : Record := (9086380738369043484375, 5876925510906477759580, 7772344553, 5667743519929611418985, 1)

private def data253_2_cert : {o : Record // Valid o} :=
  ⟨data253_2, finish data253_2 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_2_s0.property data253_2_s1.property) data253_2_s2.property) data253_2_s3.property) (by decide +kernel)⟩

private def data253_3_s0 : {v : ℕ // Piece 9086380738369043484375 8305003640156573912885 2147483648 6640013786564594515685 v} :=
  ⟨1, certify 9086380738369043484375 8305003640156573912885 2147483648 6640013786564594515685 1 (by decide +kernel)⟩

private def data253_3_s1 : {v : ℕ // Piece 9086380738369043484375 6640013786564594515685 2147483648 5844519537428852033735 v} :=
  ⟨0, certify 9086380738369043484375 6640013786564594515685 2147483648 5844519537428852033735 0 (by decide +kernel)⟩

private def data253_3_s2 : {v : ℕ // Piece 9086380738369043484375 5844519537428852033735 2147483648 6870701087714369299535 v} :=
  ⟨0, certify 9086380738369043484375 5844519537428852033735 2147483648 6870701087714369299535 0 (by decide +kernel)⟩

private def data253_3_s3 : {v : ℕ // Piece 9086380738369043484375 6870701087714369299535 1329893609 1608768829876993538170 v} :=
  ⟨0, certify 9086380738369043484375 6870701087714369299535 1329893609 1608768829876993538170 0 (by decide +kernel)⟩

private def data253_3 : Record := (9086380738369043484375, 8305003640156573912885, 7772344553, 1608768829876993538170, 1)

private def data253_3_cert : {o : Record // Valid o} :=
  ⟨data253_3, finish data253_3 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_3_s0.property data253_3_s1.property) data253_3_s2.property) data253_3_s3.property) (by decide +kernel)⟩

private def data253_4_s0 : {v : ℕ // Piece 9086380738369043484375 7600011453743564934040 2147483648 5239661316925960382740 v} :=
  ⟨1, certify 9086380738369043484375 7600011453743564934040 2147483648 5239661316925960382740 1 (by decide +kernel)⟩

private def data253_4_s1 : {v : ℕ // Piece 9086380738369043484375 5239661316925960382740 2147483648 3536369321305274023690 v} :=
  ⟨0, certify 9086380738369043484375 5239661316925960382740 2147483648 3536369321305274023690 0 (by decide +kernel)⟩

private def data253_4_s2 : {v : ℕ // Piece 9086380738369043484375 3536369321305274023690 2147483648 3847240358765805827515 v} :=
  ⟨1, certify 9086380738369043484375 3536369321305274023690 2147483648 3847240358765805827515 1 (by decide +kernel)⟩

private def data253_4_s3 : {v : ℕ // Piece 9086380738369043484375 3847240358765805827515 1329893609 5919000426518579283305 v} :=
  ⟨1, certify 9086380738369043484375 3847240358765805827515 1329893609 5919000426518579283305 1 (by decide +kernel)⟩

private def data253_4 : Record := (9086380738369043484375, 7600011453743564934040, 7772344553, 5919000426518579283305, 1)

private def data253_4_cert : {o : Record // Valid o} :=
  ⟨data253_4, finish data253_4 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_4_s0.property data253_4_s1.property) data253_4_s2.property) data253_4_s3.property) (by decide +kernel)⟩

private def data253_5_s0 : {v : ℕ // Piece 9086380738369043484375 4750900331175653300795 2147483648 1433910380898285204020 v} :=
  ⟨0, certify 9086380738369043484375 4750900331175653300795 2147483648 1433910380898285204020 0 (by decide +kernel)⟩

private def data253_5_s1 : {v : ℕ // Piece 9086380738369043484375 1433910380898285204020 2147483648 6235669640618241960245 v} :=
  ⟨1, certify 9086380738369043484375 1433910380898285204020 2147483648 6235669640618241960245 1 (by decide +kernel)⟩

private def data253_5_s2 : {v : ℕ // Piece 9086380738369043484375 6235669640618241960245 2147483648 7774028799840571987595 v} :=
  ⟨0, certify 9086380738369043484375 6235669640618241960245 2147483648 7774028799840571987595 0 (by decide +kernel)⟩

private def data253_5_s3 : {v : ℕ // Piece 9086380738369043484375 7774028799840571987595 1329893609 5713475778191632816765 v} :=
  ⟨0, certify 9086380738369043484375 7774028799840571987595 1329893609 5713475778191632816765 0 (by decide +kernel)⟩

private def data253_5 : Record := (9086380738369043484375, 4750900331175653300795, 7772344553, 5713475778191632816765, 1)

private def data253_5_cert : {o : Record // Valid o} :=
  ⟨data253_5, finish data253_5 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_5_s0.property data253_5_s1.property) data253_5_s2.property) data253_5_s3.property) (by decide +kernel)⟩

private def data253_6_s0 : {v : ℕ // Piece 9086380738369043484375 5341332175188586150480 2147483648 1087050552266303544880 v} :=
  ⟨1, certify 9086380738369043484375 5341332175188586150480 2147483648 1087050552266303544880 1 (by decide +kernel)⟩

private def data253_6_s1 : {v : ℕ // Piece 9086380738369043484375 1087050552266303544880 2147483648 1840079925700271515030 v} :=
  ⟨0, certify 9086380738369043484375 1087050552266303544880 2147483648 1840079925700271515030 0 (by decide +kernel)⟩

private def data253_6_s2 : {v : ℕ // Piece 9086380738369043484375 1840079925700271515030 2147483648 3428258670653586520930 v} :=
  ⟨0, certify 9086380738369043484375 1840079925700271515030 2147483648 3428258670653586520930 0 (by decide +kernel)⟩

private def data253_6_s3 : {v : ℕ // Piece 9086380738369043484375 3428258670653586520930 1329893609 3333866660717999457410 v} :=
  ⟨1, certify 9086380738369043484375 3428258670653586520930 1329893609 3333866660717999457410 1 (by decide +kernel)⟩

private def data253_6 : Record := (9086380738369043484375, 5341332175188586150480, 7772344553, 3333866660717999457410, 0)

private def data253_6_cert : {o : Record // Valid o} :=
  ⟨data253_6, finish data253_6 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_6_s0.property data253_6_s1.property) data253_6_s2.property) data253_6_s3.property) (by decide +kernel)⟩

private def data253_7_s0 : {v : ℕ // Piece 9086380738369043484375 4237548804520271955710 2147483648 894586133072104762010 v} :=
  ⟨0, certify 9086380738369043484375 4237548804520271955710 2147483648 894586133072104762010 0 (by decide +kernel)⟩

private def data253_7_s1 : {v : ℕ // Piece 9086380738369043484375 894586133072104762010 2147483648 7940128022573860526060 v} :=
  ⟨1, certify 9086380738369043484375 894586133072104762010 2147483648 7940128022573860526060 1 (by decide +kernel)⟩

private def data253_7_s2 : {v : ℕ // Piece 9086380738369043484375 7940128022573860526060 2147483648 403655961321877777235 v} :=
  ⟨0, certify 9086380738369043484375 7940128022573860526060 2147483648 403655961321877777235 0 (by decide +kernel)⟩

private def data253_7_s3 : {v : ℕ // Piece 9086380738369043484375 403655961321877777235 1329893609 6113653453277860083070 v} :=
  ⟨0, certify 9086380738369043484375 403655961321877777235 1329893609 6113653453277860083070 0 (by decide +kernel)⟩

private def data253_7 : Record := (9086380738369043484375, 4237548804520271955710, 7772344553, 6113653453277860083070, 1)

private def data253_7_cert : {o : Record // Valid o} :=
  ⟨data253_7, finish data253_7 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_7_s0.property data253_7_s1.property) data253_7_s2.property) data253_7_s3.property) (by decide +kernel)⟩

private def data253_8_s0 : {v : ℕ // Piece 9086380738369043484375 6853835079652230659830 2147483648 4240699904422282575355 v} :=
  ⟨0, certify 9086380738369043484375 6853835079652230659830 2147483648 4240699904422282575355 0 (by decide +kernel)⟩

private def data253_8_s1 : {v : ℕ // Piece 9086380738369043484375 4240699904422282575355 2147483648 2274426916170522903505 v} :=
  ⟨1, certify 9086380738369043484375 4240699904422282575355 2147483648 2274426916170522903505 1 (by decide +kernel)⟩

private def data253_8_s2 : {v : ℕ // Piece 9086380738369043484375 2274426916170522903505 2147483648 1880991226736993913655 v} :=
  ⟨1, certify 9086380738369043484375 2274426916170522903505 2147483648 1880991226736993913655 1 (by decide +kernel)⟩

private def data253_8_s3 : {v : ℕ // Piece 9086380738369043484375 1880991226736993913655 1329893609 7494231124369079201360 v} :=
  ⟨1, certify 9086380738369043484375 1880991226736993913655 1329893609 7494231124369079201360 1 (by decide +kernel)⟩

private def data253_8 : Record := (9086380738369043484375, 6853835079652230659830, 7772344553, 7494231124369079201360, 1)

private def data253_8_cert : {o : Record // Valid o} :=
  ⟨data253_8, finish data253_8 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_8_s0.property data253_8_s1.property) data253_8_s2.property) data253_8_s3.property) (by decide +kernel)⟩

private def data253_9_s0 : {v : ℕ // Piece 9086380738369043484375 1205944038403906821905 2147483648 5377206017959907096555 v} :=
  ⟨1, certify 9086380738369043484375 1205944038403906821905 2147483648 5377206017959907096555 1 (by decide +kernel)⟩

private def data253_9_s1 : {v : ℕ // Piece 9086380738369043484375 5377206017959907096555 2147483648 7263030687129505854455 v} :=
  ⟨1, certify 9086380738369043484375 5377206017959907096555 2147483648 7263030687129505854455 1 (by decide +kernel)⟩

private def data253_9_s2 : {v : ℕ // Piece 9086380738369043484375 7263030687129505854455 2147483648 2205717632076121155605 v} :=
  ⟨1, certify 9086380738369043484375 7263030687129505854455 2147483648 2205717632076121155605 1 (by decide +kernel)⟩

private def data253_9_s3 : {v : ℕ // Piece 9086380738369043484375 2205717632076121155605 1329893609 580941355407342729760 v} :=
  ⟨1, certify 9086380738369043484375 2205717632076121155605 1329893609 580941355407342729760 1 (by decide +kernel)⟩

private def data253_9 : Record := (9086380738369043484375, 1205944038403906821905, 7772344553, 580941355407342729760, 0)

private def data253_9_cert : {o : Record // Valid o} :=
  ⟨data253_9, finish data253_9 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_9_s0.property data253_9_s1.property) data253_9_s2.property) data253_9_s3.property) (by decide +kernel)⟩

private def data253_10_s0 : {v : ℕ // Piece 9086380738369043484375 385211584239992944030 2147483648 5507443771251100304305 v} :=
  ⟨1, certify 9086380738369043484375 385211584239992944030 2147483648 5507443771251100304305 1 (by decide +kernel)⟩

private def data253_10_s1 : {v : ℕ // Piece 9086380738369043484375 5507443771251100304305 2147483648 8722378727865908279080 v} :=
  ⟨1, certify 9086380738369043484375 5507443771251100304305 2147483648 8722378727865908279080 1 (by decide +kernel)⟩

private def data253_10_s2 : {v : ℕ // Piece 9086380738369043484375 8722378727865908279080 2147483648 6929462448917651412730 v} :=
  ⟨1, certify 9086380738369043484375 8722378727865908279080 2147483648 6929462448917651412730 1 (by decide +kernel)⟩

private def data253_10_s3 : {v : ℕ // Piece 9086380738369043484375 6929462448917651412730 1329893609 3050382756688428643385 v} :=
  ⟨1, certify 9086380738369043484375 6929462448917651412730 1329893609 3050382756688428643385 1 (by decide +kernel)⟩

private def data253_10 : Record := (9086380738369043484375, 385211584239992944030, 7772344553, 3050382756688428643385, 0)

private def data253_10_cert : {o : Record // Valid o} :=
  ⟨data253_10, finish data253_10 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_10_s0.property data253_10_s1.property) data253_10_s2.property) data253_10_s3.property) (by decide +kernel)⟩

private def data253_11_s0 : {v : ℕ // Piece 9086380738369043484375 3902515823072581030310 2147483648 8408026724396610705860 v} :=
  ⟨0, certify 9086380738369043484375 3902515823072581030310 2147483648 8408026724396610705860 0 (by decide +kernel)⟩

private def data253_11_s1 : {v : ℕ // Piece 9086380738369043484375 8408026724396610705860 2147483648 5440711634525381947910 v} :=
  ⟨0, certify 9086380738369043484375 8408026724396610705860 2147483648 5440711634525381947910 0 (by decide +kernel)⟩

private def data253_11_s2 : {v : ℕ // Piece 9086380738369043484375 5440711634525381947910 2147483648 1263993141354548673335 v} :=
  ⟨1, certify 9086380738369043484375 5440711634525381947910 2147483648 1263993141354548673335 1 (by decide +kernel)⟩

private def data253_11_s3 : {v : ℕ // Piece 9086380738369043484375 1263993141354548673335 1329893609 8644367216219253867520 v} :=
  ⟨1, certify 9086380738369043484375 1263993141354548673335 1329893609 8644367216219253867520 1 (by decide +kernel)⟩

private def data253_11 : Record := (9086380738369043484375, 3902515823072581030310, 7772344553, 8644367216219253867520, 0)

private def data253_11_cert : {o : Record // Valid o} :=
  ⟨data253_11, finish data253_11 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_11_s0.property data253_11_s1.property) data253_11_s2.property) data253_11_s3.property) (by decide +kernel)⟩

private def data253_12_s0 : {v : ℕ // Piece 9086380738369043484375 3711723622954817675635 2147483648 6016210297308516645310 v} :=
  ⟨0, certify 9086380738369043484375 3711723622954817675635 2147483648 6016210297308516645310 0 (by decide +kernel)⟩

private def data253_12_s1 : {v : ℕ // Piece 9086380738369043484375 6016210297308516645310 2147483648 3969489173194893255235 v} :=
  ⟨1, certify 9086380738369043484375 6016210297308516645310 2147483648 3969489173194893255235 1 (by decide +kernel)⟩

private def data253_12_s2 : {v : ℕ // Piece 9086380738369043484375 3969489173194893255235 2147483648 8198077476829255166035 v} :=
  ⟨0, certify 9086380738369043484375 3969489173194893255235 2147483648 8198077476829255166035 0 (by decide +kernel)⟩

private def data253_12_s3 : {v : ℕ // Piece 9086380738369043484375 8198077476829255166035 1329893609 5538353152101726983045 v} :=
  ⟨0, certify 9086380738369043484375 8198077476829255166035 1329893609 5538353152101726983045 0 (by decide +kernel)⟩

private def data253_12 : Record := (9086380738369043484375, 3711723622954817675635, 7772344553, 5538353152101726983045, 1)

private def data253_12_cert : {o : Record // Valid o} :=
  ⟨data253_12, finish data253_12 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_12_s0.property data253_12_s1.property) data253_12_s2.property) data253_12_s3.property) (by decide +kernel)⟩

private def data253_13_s0 : {v : ℕ // Piece 9086380738369043484375 5636465673830198703725 2147483648 3565768054688986681100 v} :=
  ⟨1, certify 9086380738369043484375 5636465673830198703725 2147483648 3565768054688986681100 1 (by decide +kernel)⟩

private def data253_13_s1 : {v : ℕ // Piece 9086380738369043484375 3565768054688986681100 2147483648 4959856608273432214100 v} :=
  ⟨0, certify 9086380738369043484375 3565768054688986681100 2147483648 4959856608273432214100 0 (by decide +kernel)⟩

private def data253_13_s2 : {v : ℕ // Piece 9086380738369043484375 4959856608273432214100 2147483648 8959056399994032112100 v} :=
  ⟨1, certify 9086380738369043484375 4959856608273432214100 2147483648 8959056399994032112100 1 (by decide +kernel)⟩

private def data253_13_s3 : {v : ℕ // Piece 9086380738369043484375 8959056399994032112100 1329893609 4474754466424193626450 v} :=
  ⟨0, certify 9086380738369043484375 8959056399994032112100 1329893609 4474754466424193626450 0 (by decide +kernel)⟩

private def data253_13 : Record := (9086380738369043484375, 5636465673830198703725, 7772344553, 4474754466424193626450, 0)

private def data253_13_cert : {o : Record // Valid o} :=
  ⟨data253_13, finish data253_13 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_13_s0.property data253_13_s1.property) data253_13_s2.property) data253_13_s3.property) (by decide +kernel)⟩

private def data253_14_s0 : {v : ℕ // Piece 9086380738369043484375 5695444202708850897355 2147483648 3720679293461067416755 v} :=
  ⟨0, certify 9086380738369043484375 5695444202708850897355 2147483648 3720679293461067416755 0 (by decide +kernel)⟩

private def data253_14_s1 : {v : ℕ // Piece 9086380738369043484375 3720679293461067416755 2147483648 4936986598795944011905 v} :=
  ⟨0, certify 9086380738369043484375 3720679293461067416755 2147483648 4936986598795944011905 0 (by decide +kernel)⟩

private def data253_14_s2 : {v : ℕ // Piece 9086380738369043484375 4936986598795944011905 2147483648 1230615914339625127180 v} :=
  ⟨0, certify 9086380738369043484375 4936986598795944011905 2147483648 1230615914339625127180 0 (by decide +kernel)⟩

private def data253_14_s3 : {v : ℕ // Piece 9086380738369043484375 1230615914339625127180 1329893609 2755334984800220607410 v} :=
  ⟨1, certify 9086380738369043484375 1230615914339625127180 1329893609 2755334984800220607410 1 (by decide +kernel)⟩

private def data253_14 : Record := (9086380738369043484375, 5695444202708850897355, 7772344553, 2755334984800220607410, 1)

private def data253_14_cert : {o : Record // Valid o} :=
  ⟨data253_14, finish data253_14 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_14_s0.property data253_14_s1.property) data253_14_s2.property) data253_14_s3.property) (by decide +kernel)⟩

private def data253_15_s0 : {v : ℕ // Piece 9086380738369043484375 2336220228508532644085 2147483648 5754501366809412586010 v} :=
  ⟨0, certify 9086380738369043484375 2336220228508532644085 2147483648 5754501366809412586010 0 (by decide +kernel)⟩

private def data253_15_s1 : {v : ℕ // Piece 9086380738369043484375 5754501366809412586010 2147483648 6972417931826404304435 v} :=
  ⟨1, certify 9086380738369043484375 5754501366809412586010 2147483648 6972417931826404304435 1 (by decide +kernel)⟩

private def data253_15_s2 : {v : ℕ // Piece 9086380738369043484375 6972417931826404304435 2147483648 7378129141642370266235 v} :=
  ⟨0, certify 9086380738369043484375 6972417931826404304435 2147483648 7378129141642370266235 0 (by decide +kernel)⟩

private def data253_15_s3 : {v : ℕ // Piece 9086380738369043484375 7378129141642370266235 1329893609 5330691391808685904195 v} :=
  ⟨0, certify 9086380738369043484375 7378129141642370266235 1329893609 5330691391808685904195 0 (by decide +kernel)⟩

private def data253_15 : Record := (9086380738369043484375, 2336220228508532644085, 7772344553, 5330691391808685904195, 1)

private def data253_15_cert : {o : Record // Valid o} :=
  ⟨data253_15, finish data253_15 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_15_s0.property data253_15_s1.property) data253_15_s2.property) data253_15_s3.property) (by decide +kernel)⟩

private def data253_16_s0 : {v : ℕ // Piece 9086380738369043484375 3852674888335348820575 2147483648 4413778905174647184700 v} :=
  ⟨0, certify 9086380738369043484375 3852674888335348820575 2147483648 4413778905174647184700 0 (by decide +kernel)⟩

private def data253_16_s1 : {v : ℕ // Piece 9086380738369043484375 4413778905174647184700 2147483648 3952339396345685410075 v} :=
  ⟨0, certify 9086380738369043484375 4413778905174647184700 2147483648 3952339396345685410075 0 (by decide +kernel)⟩

private def data253_16_s2 : {v : ℕ // Piece 9086380738369043484375 3952339396345685410075 2147483648 5177212384929260693575 v} :=
  ⟨0, certify 9086380738369043484375 3952339396345685410075 2147483648 5177212384929260693575 0 (by decide +kernel)⟩

private def data253_16_s3 : {v : ℕ // Piece 9086380738369043484375 5177212384929260693575 1329893609 6839441666345756916650 v} :=
  ⟨1, certify 9086380738369043484375 5177212384929260693575 1329893609 6839441666345756916650 1 (by decide +kernel)⟩

private def data253_16 : Record := (9086380738369043484375, 3852674888335348820575, 7772344553, 6839441666345756916650, 1)

private def data253_16_cert : {o : Record // Valid o} :=
  ⟨data253_16, finish data253_16 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_16_s0.property data253_16_s1.property) data253_16_s2.property) data253_16_s3.property) (by decide +kernel)⟩

private def data253_17_s0 : {v : ℕ // Piece 9086380738369043484375 6130316028383501273885 2147483648 7056730990007409144185 v} :=
  ⟨1, certify 9086380738369043484375 6130316028383501273885 2147483648 7056730990007409144185 1 (by decide +kernel)⟩

private def data253_17_s1 : {v : ℕ // Piece 9086380738369043484375 7056730990007409144185 2147483648 5379579404268796642235 v} :=
  ⟨0, certify 9086380738369043484375 7056730990007409144185 2147483648 5379579404268796642235 0 (by decide +kernel)⟩

private def data253_17_s2 : {v : ℕ // Piece 9086380738369043484375 5379579404268796642235 2147483648 368613240646069741160 v} :=
  ⟨0, certify 9086380738369043484375 5379579404268796642235 2147483648 368613240646069741160 0 (by decide +kernel)⟩

private def data253_17_s3 : {v : ℕ // Piece 9086380738369043484375 368613240646069741160 1329893609 5687376325107226962670 v} :=
  ⟨0, certify 9086380738369043484375 368613240646069741160 1329893609 5687376325107226962670 0 (by decide +kernel)⟩

private def data253_17 : Record := (9086380738369043484375, 6130316028383501273885, 7772344553, 5687376325107226962670, 1)

private def data253_17_cert : {o : Record // Valid o} :=
  ⟨data253_17, finish data253_17 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_17_s0.property data253_17_s1.property) data253_17_s2.property) data253_17_s3.property) (by decide +kernel)⟩

private def data253_18_s0 : {v : ℕ // Piece 9086380738369043484375 3815799871527946320255 2147483648 3358291022815330395405 v} :=
  ⟨0, certify 9086380738369043484375 3815799871527946320255 2147483648 3358291022815330395405 0 (by decide +kernel)⟩

private def data253_18_s1 : {v : ℕ // Piece 9086380738369043484375 3358291022815330395405 2147483648 1307972246432921984430 v} :=
  ⟨0, certify 9086380738369043484375 3358291022815330395405 2147483648 1307972246432921984430 0 (by decide +kernel)⟩

private def data253_18_s2 : {v : ℕ // Piece 9086380738369043484375 1307972246432921984430 2147483648 996046230220554128580 v} :=
  ⟨0, certify 9086380738369043484375 1307972246432921984430 2147483648 996046230220554128580 0 (by decide +kernel)⟩

private def data253_18_s3 : {v : ℕ // Piece 9086380738369043484375 996046230220554128580 1329893609 2524316693435398233585 v} :=
  ⟨0, certify 9086380738369043484375 996046230220554128580 1329893609 2524316693435398233585 0 (by decide +kernel)⟩

private def data253_18 : Record := (9086380738369043484375, 3815799871527946320255, 7772344553, 2524316693435398233585, 0)

private def data253_18_cert : {o : Record // Valid o} :=
  ⟨data253_18, finish data253_18 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_18_s0.property data253_18_s1.property) data253_18_s2.property) data253_18_s3.property) (by decide +kernel)⟩

private def data253_19_s0 : {v : ℕ // Piece 9086380738369043484375 2382248280180109024260 2147483648 4836134172437321749560 v} :=
  ⟨0, certify 9086380738369043484375 2382248280180109024260 2147483648 4836134172437321749560 0 (by decide +kernel)⟩

private def data253_19_s1 : {v : ℕ // Piece 9086380738369043484375 4836134172437321749560 2147483648 1282392102760813408860 v} :=
  ⟨0, certify 9086380738369043484375 4836134172437321749560 2147483648 1282392102760813408860 0 (by decide +kernel)⟩

private def data253_19_s2 : {v : ℕ // Piece 9086380738369043484375 1282392102760813408860 2147483648 7751229722510892178410 v} :=
  ⟨1, certify 9086380738369043484375 1282392102760813408860 2147483648 7751229722510892178410 1 (by decide +kernel)⟩

private def data253_19_s3 : {v : ℕ // Piece 9086380738369043484375 7751229722510892178410 1329893609 7304145213175362537795 v} :=
  ⟨1, certify 9086380738369043484375 7751229722510892178410 1329893609 7304145213175362537795 1 (by decide +kernel)⟩

private def data253_19 : Record := (9086380738369043484375, 2382248280180109024260, 7772344553, 7304145213175362537795, 0)

private def data253_19_cert : {o : Record // Valid o} :=
  ⟨data253_19, finish data253_19 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_19_s0.property data253_19_s1.property) data253_19_s2.property) data253_19_s3.property) (by decide +kernel)⟩

private def data253_20_s0 : {v : ℕ // Piece 9086380738369043484375 7620465475977963468669 2147483648 5297704641794631027114 v} :=
  ⟨0, certify 9086380738369043484375 7620465475977963468669 2147483648 5297704641794631027114 0 (by decide +kernel)⟩

private def data253_20_s1 : {v : ℕ // Piece 9086380738369043484375 5297704641794631027114 2147483648 7783876556420271212034 v} :=
  ⟨1, certify 9086380738369043484375 5297704641794631027114 2147483648 7783876556420271212034 1 (by decide +kernel)⟩

private def data253_20_s2 : {v : ℕ // Piece 9086380738369043484375 7783876556420271212034 2147483648 4903529496269899808304 v} :=
  ⟨0, certify 9086380738369043484375 7783876556420271212034 2147483648 4903529496269899808304 0 (by decide +kernel)⟩

private def data253_20_s3 : {v : ℕ // Piece 9086380738369043484375 4903529496269899808304 1329893609 140903003931791195898 v} :=
  ⟨1, certify 9086380738369043484375 4903529496269899808304 1329893609 140903003931791195898 1 (by decide +kernel)⟩

private def data253_20 : Record := (9086380738369043484375, 7620465475977963468669, 7772344553, 140903003931791195898, 0)

private def data253_20_cert : {o : Record // Valid o} :=
  ⟨data253_20, finish data253_20 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_20_s0.property data253_20_s1.property) data253_20_s2.property) data253_20_s3.property) (by decide +kernel)⟩

private def data253_21_s0 : {v : ℕ // Piece 9086380738369043484375 8620023511361021305986 2147483648 4668897254940797542191 v} :=
  ⟨0, certify 9086380738369043484375 8620023511361021305986 2147483648 4668897254940797542191 0 (by decide +kernel)⟩

private def data253_21_s1 : {v : ℕ // Piece 9086380738369043484375 4668897254940797542191 2147483648 594673850976349157046 v} :=
  ⟨0, certify 9086380738369043484375 4668897254940797542191 2147483648 594673850976349157046 0 (by decide +kernel)⟩

private def data253_21_s2 : {v : ℕ // Piece 9086380738369043484375 594673850976349157046 2147483648 5075841736596413769426 v} :=
  ⟨0, certify 9086380738369043484375 594673850976349157046 2147483648 5075841736596413769426 0 (by decide +kernel)⟩

private def data253_21_s3 : {v : ℕ // Piece 9086380738369043484375 5075841736596413769426 1329893609 1958668124339479849362 v} :=
  ⟨0, certify 9086380738369043484375 5075841736596413769426 1329893609 1958668124339479849362 0 (by decide +kernel)⟩

private def data253_21 : Record := (9086380738369043484375, 8620023511361021305986, 7772344553, 1958668124339479849362, 0)

private def data253_21_cert : {o : Record // Valid o} :=
  ⟨data253_21, finish data253_21 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_21_s0.property data253_21_s1.property) data253_21_s2.property) data253_21_s3.property) (by decide +kernel)⟩

private def data253_22_s0 : {v : ℕ // Piece 9086380738369043484375 3666776486419912690800 2147483648 7473346005759436246050 v} :=
  ⟨1, certify 9086380738369043484375 3666776486419912690800 2147483648 7473346005759436246050 1 (by decide +kernel)⟩

private def data253_22_s1 : {v : ℕ // Piece 9086380738369043484375 7473346005759436246050 2147483648 8520418866432509224425 v} :=
  ⟨0, certify 9086380738369043484375 7473346005759436246050 2147483648 8520418866432509224425 0 (by decide +kernel)⟩

private def data253_22_s2 : {v : ℕ // Piece 9086380738369043484375 8520418866432509224425 2147483648 7253594398427961772800 v} :=
  ⟨1, certify 9086380738369043484375 8520418866432509224425 2147483648 7253594398427961772800 1 (by decide +kernel)⟩

private def data253_22_s3 : {v : ℕ // Piece 9086380738369043484375 7253594398427961772800 1329893609 1330842700754826601725 v} :=
  ⟨1, certify 9086380738369043484375 7253594398427961772800 1329893609 1330842700754826601725 1 (by decide +kernel)⟩

private def data253_22 : Record := (9086380738369043484375, 3666776486419912690800, 7772344553, 1330842700754826601725, 1)

private def data253_22_cert : {o : Record // Valid o} :=
  ⟨data253_22, finish data253_22 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_22_s0.property data253_22_s1.property) data253_22_s2.property) data253_22_s3.property) (by decide +kernel)⟩

private def data253_23_s0 : {v : ℕ // Piece 9086380738369043484375 349346307216277989000 2147483648 5780353187074575159000 v} :=
  ⟨0, certify 9086380738369043484375 349346307216277989000 2147483648 5780353187074575159000 0 (by decide +kernel)⟩

private def data253_23_s1 : {v : ℕ // Piece 9086380738369043484375 5780353187074575159000 2147483648 4551033190442489913375 v} :=
  ⟨0, certify 9086380738369043484375 5780353187074575159000 2147483648 4551033190442489913375 0 (by decide +kernel)⟩

private def data253_23_s2 : {v : ℕ // Piece 9086380738369043484375 4551033190442489913375 2147483648 1917462842067467095875 v} :=
  ⟨1, certify 9086380738369043484375 4551033190442489913375 2147483648 1917462842067467095875 1 (by decide +kernel)⟩

private def data253_23_s3 : {v : ℕ // Piece 9086380738369043484375 1917462842067467095875 1329893609 8027611934318731806750 v} :=
  ⟨0, certify 9086380738369043484375 1917462842067467095875 1329893609 8027611934318731806750 0 (by decide +kernel)⟩

private def data253_23 : Record := (9086380738369043484375, 349346307216277989000, 7772344553, 8027611934318731806750, 1)

private def data253_23_cert : {o : Record // Valid o} :=
  ⟨data253_23, finish data253_23 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_23_s0.property data253_23_s1.property) data253_23_s2.property) data253_23_s3.property) (by decide +kernel)⟩

private def data253_24_s0 : {v : ℕ // Piece 9086380738369043484375 3480892491977346678750 2147483648 8522942196181586197500 v} :=
  ⟨1, certify 9086380738369043484375 3480892491977346678750 2147483648 8522942196181586197500 1 (by decide +kernel)⟩

private def data253_24_s1 : {v : ℕ // Piece 9086380738369043484375 8522942196181586197500 2147483648 5147624743218736419375 v} :=
  ⟨0, certify 9086380738369043484375 8522942196181586197500 2147483648 5147624743218736419375 0 (by decide +kernel)⟩

private def data253_24_s2 : {v : ℕ // Piece 9086380738369043484375 5147624743218736419375 2147483648 5742099526304207469375 v} :=
  ⟨0, certify 9086380738369043484375 5147624743218736419375 2147483648 5742099526304207469375 0 (by decide +kernel)⟩

private def data253_24_s3 : {v : ℕ // Piece 9086380738369043484375 5742099526304207469375 1329893609 3236758004257320335625 v} :=
  ⟨1, certify 9086380738369043484375 5742099526304207469375 1329893609 3236758004257320335625 1 (by decide +kernel)⟩

private def data253_24 : Record := (9086380738369043484375, 3480892491977346678750, 7772344553, 3236758004257320335625, 0)

private def data253_24_cert : {o : Record // Valid o} :=
  ⟨data253_24, finish data253_24 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_24_s0.property data253_24_s1.property) data253_24_s2.property) data253_24_s3.property) (by decide +kernel)⟩

private def data253_25_s0 : {v : ℕ // Piece 9086380738369043484375 5075035173685798571250 2147483648 7008234595788666240000 v} :=
  ⟨0, certify 9086380738369043484375 5075035173685798571250 2147483648 7008234595788666240000 0 (by decide +kernel)⟩

private def data253_25_s1 : {v : ℕ // Piece 9086380738369043484375 7008234595788666240000 2147483648 5438611724079661627500 v} :=
  ⟨0, certify 9086380738369043484375 7008234595788666240000 2147483648 5438611724079661627500 0 (by decide +kernel)⟩

private def data253_25_s2 : {v : ℕ // Piece 9086380738369043484375 5438611724079661627500 2147483648 7458591037460405968125 v} :=
  ⟨1, certify 9086380738369043484375 5438611724079661627500 2147483648 7458591037460405968125 1 (by decide +kernel)⟩

private def data253_25_s3 : {v : ℕ // Piece 9086380738369043484375 7458591037460405968125 1329893609 8717741962128441742500 v} :=
  ⟨0, certify 9086380738369043484375 7458591037460405968125 1329893609 8717741962128441742500 0 (by decide +kernel)⟩

private def data253_25 : Record := (9086380738369043484375, 5075035173685798571250, 7772344553, 8717741962128441742500, 1)

private def data253_25_cert : {o : Record // Valid o} :=
  ⟨data253_25, finish data253_25 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_25_s0.property data253_25_s1.property) data253_25_s2.property) data253_25_s3.property) (by decide +kernel)⟩

private def data253_26_s0 : {v : ℕ // Piece 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 v} :=
  ⟨0, certify 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 0 (by decide +kernel)⟩

private def data253_26_s1 : {v : ℕ // Piece 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 v} :=
  ⟨1, certify 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 1 (by decide +kernel)⟩

private def data253_26_s2 : {v : ℕ // Piece 9086380738369043484375 2596108782391155281250 2147483648 1298054391195577640625 v} :=
  ⟨1, certify 9086380738369043484375 2596108782391155281250 2147483648 1298054391195577640625 1 (by decide +kernel)⟩

private def data253_26_s3 : {v : ℕ // Piece 9086380738369043484375 1298054391195577640625 1329893609 5192217564782310562500 v} :=
  ⟨1, certify 9086380738369043484375 1298054391195577640625 1329893609 5192217564782310562500 1 (by decide +kernel)⟩

private def data253_26 : Record := (9086380738369043484375, 1298054391195577640625, 7772344553, 5192217564782310562500, 1)

private def data253_26_cert : {o : Record // Valid o} :=
  ⟨data253_26, finish data253_26 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data253_26_s0.property data253_26_s1.property) data253_26_s2.property) data253_26_s3.property) (by decide +kernel)⟩


private def runs253 : List Record := [data253_0, data253_1, data253_2, data253_3, data253_4, data253_5, data253_6, data253_7, data253_8, data253_9, data253_10, data253_11, data253_12, data253_13, data253_14, data253_15, data253_16, data253_17, data253_18, data253_19, data253_20, data253_21, data253_22, data253_23, data253_24, data253_25, data253_26]

private lemma cert253 : ∀ o ∈ runs253, Valid o :=
  valid_cons (o := data253_0) data253_0_cert.property (
    valid_cons (o := data253_1) data253_1_cert.property (
    valid_cons (o := data253_2) data253_2_cert.property (
    valid_cons (o := data253_3) data253_3_cert.property (
    valid_cons (o := data253_4) data253_4_cert.property (
    valid_cons (o := data253_5) data253_5_cert.property (
    valid_cons (o := data253_6) data253_6_cert.property (
    valid_cons (o := data253_7) data253_7_cert.property (
    valid_cons (o := data253_8) data253_8_cert.property (
    valid_cons (o := data253_9) data253_9_cert.property (
    valid_cons (o := data253_10) data253_10_cert.property (
    valid_cons (o := data253_11) data253_11_cert.property (
    valid_cons (o := data253_12) data253_12_cert.property (
    valid_cons (o := data253_13) data253_13_cert.property (
    valid_cons (o := data253_14) data253_14_cert.property (
    valid_cons (o := data253_15) data253_15_cert.property (
    valid_cons (o := data253_16) data253_16_cert.property (
    valid_cons (o := data253_17) data253_17_cert.property (
    valid_cons (o := data253_18) data253_18_cert.property (
    valid_cons (o := data253_19) data253_19_cert.property (
    valid_cons (o := data253_20) data253_20_cert.property (
    valid_cons (o := data253_21) data253_21_cert.property (
    valid_cons (o := data253_22) data253_22_cert.property (
    valid_cons (o := data253_23) data253_23_cert.property (
    valid_cons (o := data253_24) data253_24_cert.property (
    valid_cons (o := data253_25) data253_25_cert.property (
    valid_cons (o := data253_26) data253_26_cert.property (
    valid_empty)))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row253 : Covered 253 28 42567525 :=
  col28 253 (by decide) runs253 [0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert253 (by decide +kernel)

private def data261_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data261_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data261_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data261_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 1574837609 3039386861822498492 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 1574837609 3039386861822498492 0 (by decide +kernel)⟩

private def data261_0 : Record := (3698160658676859375, 1, 8017288553, 3039386861822498492, 0)

private def data261_0_cert : {o : Record // Valid o} :=
  ⟨data261_0, finish data261_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_0_s0.property data261_0_s1.property) data261_0_s2.property) data261_0_s3.property) (by decide +kernel)⟩

private def data261_1_s0 : {v : ℕ // Piece 3698160658676859375 755117440392615032 2147483648 107791908372554867 v} :=
  ⟨1, certify 3698160658676859375 755117440392615032 2147483648 107791908372554867 1 (by decide +kernel)⟩

private def data261_1_s1 : {v : ℕ // Piece 3698160658676859375 107791908372554867 2147483648 1577071512268356002 v} :=
  ⟨1, certify 3698160658676859375 107791908372554867 2147483648 1577071512268356002 1 (by decide +kernel)⟩

private def data261_1_s2 : {v : ℕ // Piece 3698160658676859375 1577071512268356002 2147483648 1517133324341157437 v} :=
  ⟨1, certify 3698160658676859375 1577071512268356002 2147483648 1517133324341157437 1 (by decide +kernel)⟩

private def data261_1_s3 : {v : ℕ // Piece 3698160658676859375 1517133324341157437 1574837609 597026426125531744 v} :=
  ⟨1, certify 3698160658676859375 1517133324341157437 1574837609 597026426125531744 1 (by decide +kernel)⟩

private def data261_1 : Record := (3698160658676859375, 755117440392615032, 8017288553, 597026426125531744, 0)

private def data261_1_cert : {o : Record // Valid o} :=
  ⟨data261_1, finish data261_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_1_s0.property data261_1_s1.property) data261_1_s2.property) data261_1_s3.property) (by decide +kernel)⟩

private def data261_2_s0 : {v : ℕ // Piece 3698160658676859375 3273189647438194424 2147483648 786293353287305519 v} :=
  ⟨0, certify 3698160658676859375 3273189647438194424 2147483648 786293353287305519 0 (by decide +kernel)⟩

private def data261_2_s1 : {v : ℕ // Piece 3698160658676859375 786293353287305519 2147483648 879970928992100714 v} :=
  ⟨0, certify 3698160658676859375 786293353287305519 2147483648 879970928992100714 0 (by decide +kernel)⟩

private def data261_2_s2 : {v : ℕ // Piece 3698160658676859375 879970928992100714 2147483648 969285863047468634 v} :=
  ⟨1, certify 3698160658676859375 879970928992100714 2147483648 969285863047468634 1 (by decide +kernel)⟩

private def data261_2_s3 : {v : ℕ // Piece 3698160658676859375 969285863047468634 1574837609 3419853888776464858 v} :=
  ⟨1, certify 3698160658676859375 969285863047468634 1574837609 3419853888776464858 1 (by decide +kernel)⟩

private def data261_2 : Record := (3698160658676859375, 3273189647438194424, 8017288553, 3419853888776464858, 0)

private def data261_2_cert : {o : Record // Valid o} :=
  ⟨data261_2, finish data261_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_2_s0.property data261_2_s1.property) data261_2_s2.property) data261_2_s3.property) (by decide +kernel)⟩

private def data261_3_s0 : {v : ℕ // Piece 3698160658676859375 1348817209561841893 2147483648 2249491843768331683 v} :=
  ⟨1, certify 3698160658676859375 1348817209561841893 2147483648 2249491843768331683 1 (by decide +kernel)⟩

private def data261_3_s1 : {v : ℕ // Piece 3698160658676859375 2249491843768331683 2147483648 2724754643232427048 v} :=
  ⟨0, certify 3698160658676859375 2249491843768331683 2147483648 2724754643232427048 0 (by decide +kernel)⟩

private def data261_3_s2 : {v : ℕ // Piece 3698160658676859375 2724754643232427048 2147483648 2683563387752088988 v} :=
  ⟨1, certify 3698160658676859375 2724754643232427048 2147483648 2683563387752088988 1 (by decide +kernel)⟩

private def data261_3_s3 : {v : ℕ // Piece 3698160658676859375 2683563387752088988 1574837609 2682357721635394106 v} :=
  ⟨1, certify 3698160658676859375 2683563387752088988 1574837609 2682357721635394106 1 (by decide +kernel)⟩

private def data261_3 : Record := (3698160658676859375, 1348817209561841893, 8017288553, 2682357721635394106, 1)

private def data261_3_cert : {o : Record // Valid o} :=
  ⟨data261_3, finish data261_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_3_s0.property data261_3_s1.property) data261_3_s2.property) data261_3_s3.property) (by decide +kernel)⟩

private def data261_4_s0 : {v : ℕ // Piece 3698160658676859375 2127660033592701471 2147483648 3278019571119305976 v} :=
  ⟨0, certify 3698160658676859375 2127660033592701471 2147483648 3278019571119305976 0 (by decide +kernel)⟩

private def data261_4_s1 : {v : ℕ // Piece 3698160658676859375 3278019571119305976 2147483648 2463846871780888131 v} :=
  ⟨0, certify 3698160658676859375 3278019571119305976 2147483648 2463846871780888131 0 (by decide +kernel)⟩

private def data261_4_s2 : {v : ℕ // Piece 3698160658676859375 2463846871780888131 2147483648 1693589409312396186 v} :=
  ⟨0, certify 3698160658676859375 2463846871780888131 2147483648 1693589409312396186 0 (by decide +kernel)⟩

private def data261_4_s3 : {v : ℕ // Piece 3698160658676859375 1693589409312396186 1574837609 1525295046966541107 v} :=
  ⟨0, certify 3698160658676859375 1693589409312396186 1574837609 1525295046966541107 0 (by decide +kernel)⟩

private def data261_4 : Record := (3698160658676859375, 2127660033592701471, 8017288553, 1525295046966541107, 0)

private def data261_4_cert : {o : Record // Valid o} :=
  ⟨data261_4, finish data261_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_4_s0.property data261_4_s1.property) data261_4_s2.property) data261_4_s3.property) (by decide +kernel)⟩

private def data261_5_s0 : {v : ℕ // Piece 3698160658676859375 2463559001314585872 2147483648 2841954833214019032 v} :=
  ⟨0, certify 3698160658676859375 2463559001314585872 2147483648 2841954833214019032 0 (by decide +kernel)⟩

private def data261_5_s1 : {v : ℕ // Piece 3698160658676859375 2841954833214019032 2147483648 208877416999063242 v} :=
  ⟨1, certify 3698160658676859375 2841954833214019032 2147483648 208877416999063242 1 (by decide +kernel)⟩

private def data261_5_s2 : {v : ℕ // Piece 3698160658676859375 208877416999063242 2147483648 681883134187787502 v} :=
  ⟨0, certify 3698160658676859375 208877416999063242 2147483648 681883134187787502 0 (by decide +kernel)⟩

private def data261_5_s3 : {v : ℕ // Piece 3698160658676859375 681883134187787502 1574837609 1356383168548755024 v} :=
  ⟨0, certify 3698160658676859375 681883134187787502 1574837609 1356383168548755024 0 (by decide +kernel)⟩

private def data261_5 : Record := (3698160658676859375, 2463559001314585872, 8017288553, 1356383168548755024, 1)

private def data261_5_cert : {o : Record // Valid o} :=
  ⟨data261_5, finish data261_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_5_s0.property data261_5_s1.property) data261_5_s2.property) data261_5_s3.property) (by decide +kernel)⟩

private def data261_6_s0 : {v : ℕ // Piece 3698160658676859375 3317909102460537679 2147483648 1644082174717992049 v} :=
  ⟨1, certify 3698160658676859375 3317909102460537679 2147483648 1644082174717992049 1 (by decide +kernel)⟩

private def data261_6_s1 : {v : ℕ // Piece 3698160658676859375 1644082174717992049 2147483648 279697559008531894 v} :=
  ⟨1, certify 3698160658676859375 1644082174717992049 2147483648 279697559008531894 1 (by decide +kernel)⟩

private def data261_6_s2 : {v : ℕ // Piece 3698160658676859375 279697559008531894 2147483648 276640888483852714 v} :=
  ⟨0, certify 3698160658676859375 279697559008531894 2147483648 276640888483852714 0 (by decide +kernel)⟩

private def data261_6_s3 : {v : ℕ // Piece 3698160658676859375 276640888483852714 1574837609 2081419396544289443 v} :=
  ⟨1, certify 3698160658676859375 276640888483852714 1574837609 2081419396544289443 1 (by decide +kernel)⟩

private def data261_6 : Record := (3698160658676859375, 3317909102460537679, 8017288553, 2081419396544289443, 1)

private def data261_6_cert : {o : Record // Valid o} :=
  ⟨data261_6, finish data261_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_6_s0.property data261_6_s1.property) data261_6_s2.property) data261_6_s3.property) (by decide +kernel)⟩

private def data261_7_s0 : {v : ℕ // Piece 3698160658676859375 3149019273228442553 2147483648 1786869655583505893 v} :=
  ⟨1, certify 3698160658676859375 3149019273228442553 2147483648 1786869655583505893 1 (by decide +kernel)⟩

private def data261_7_s1 : {v : ℕ // Piece 3698160658676859375 1786869655583505893 2147483648 2177781834649431308 v} :=
  ⟨0, certify 3698160658676859375 1786869655583505893 2147483648 2177781834649431308 0 (by decide +kernel)⟩

private def data261_7_s2 : {v : ℕ // Piece 3698160658676859375 2177781834649431308 2147483648 3466111085725874798 v} :=
  ⟨0, certify 3698160658676859375 2177781834649431308 2147483648 3466111085725874798 0 (by decide +kernel)⟩

private def data261_7_s3 : {v : ℕ // Piece 3698160658676859375 3466111085725874798 1574837609 467795775226942576 v} :=
  ⟨1, certify 3698160658676859375 3466111085725874798 1574837609 467795775226942576 1 (by decide +kernel)⟩

private def data261_7 : Record := (3698160658676859375, 3149019273228442553, 8017288553, 467795775226942576, 0)

private def data261_7_cert : {o : Record // Valid o} :=
  ⟨data261_7, finish data261_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_7_s0.property data261_7_s1.property) data261_7_s2.property) data261_7_s3.property) (by decide +kernel)⟩

private def data261_8_s0 : {v : ℕ // Piece 3698160658676859375 3448704946653545981 2147483648 1323717195228780161 v} :=
  ⟨0, certify 3698160658676859375 3448704946653545981 2147483648 1323717195228780161 0 (by decide +kernel)⟩

private def data261_8_s1 : {v : ℕ // Piece 3698160658676859375 1323717195228780161 2147483648 1663883353836166616 v} :=
  ⟨1, certify 3698160658676859375 1323717195228780161 2147483648 1663883353836166616 1 (by decide +kernel)⟩

private def data261_8_s2 : {v : ℕ // Piece 3698160658676859375 1663883353836166616 2147483648 2529612412220861096 v} :=
  ⟨0, certify 3698160658676859375 1663883353836166616 2147483648 2529612412220861096 0 (by decide +kernel)⟩

private def data261_8_s3 : {v : ℕ // Piece 3698160658676859375 2529612412220861096 1574837609 1937231461833707527 v} :=
  ⟨0, certify 3698160658676859375 2529612412220861096 1574837609 1937231461833707527 0 (by decide +kernel)⟩

private def data261_8 : Record := (3698160658676859375, 3448704946653545981, 8017288553, 1937231461833707527, 1)

private def data261_8_cert : {o : Record // Valid o} :=
  ⟨data261_8, finish data261_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_8_s0.property data261_8_s1.property) data261_8_s2.property) data261_8_s3.property) (by decide +kernel)⟩

private def data261_9_s0 : {v : ℕ // Piece 3698160658676859375 2398828866462184942 2147483648 727995100765494577 v} :=
  ⟨1, certify 3698160658676859375 2398828866462184942 2147483648 727995100765494577 1 (by decide +kernel)⟩

private def data261_9_s1 : {v : ℕ // Piece 3698160658676859375 727995100765494577 2147483648 3120422749796778262 v} :=
  ⟨0, certify 3698160658676859375 727995100765494577 2147483648 3120422749796778262 0 (by decide +kernel)⟩

private def data261_9_s2 : {v : ℕ // Piece 3698160658676859375 3120422749796778262 2147483648 2752245623918104372 v} :=
  ⟨0, certify 3698160658676859375 3120422749796778262 2147483648 2752245623918104372 0 (by decide +kernel)⟩

private def data261_9_s3 : {v : ℕ // Piece 3698160658676859375 2752245623918104372 1574837609 1414678104473607464 v} :=
  ⟨1, certify 3698160658676859375 2752245623918104372 1574837609 1414678104473607464 1 (by decide +kernel)⟩

private def data261_9 : Record := (3698160658676859375, 2398828866462184942, 8017288553, 1414678104473607464, 0)

private def data261_9_cert : {o : Record // Valid o} :=
  ⟨data261_9, finish data261_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_9_s0.property data261_9_s1.property) data261_9_s2.property) data261_9_s3.property) (by decide +kernel)⟩

private def data261_10_s0 : {v : ℕ // Piece 3698160658676859375 911751352053888669 2147483648 710039983410015864 v} :=
  ⟨1, certify 3698160658676859375 911751352053888669 2147483648 710039983410015864 1 (by decide +kernel)⟩

private def data261_10_s1 : {v : ℕ // Piece 3698160658676859375 710039983410015864 2147483648 3527997692435769534 v} :=
  ⟨0, certify 3698160658676859375 710039983410015864 2147483648 3527997692435769534 0 (by decide +kernel)⟩

private def data261_10_s2 : {v : ℕ // Piece 3698160658676859375 3527997692435769534 2147483648 165143645797918929 v} :=
  ⟨1, certify 3698160658676859375 3527997692435769534 2147483648 165143645797918929 1 (by decide +kernel)⟩

private def data261_10_s3 : {v : ℕ // Piece 3698160658676859375 165143645797918929 1574837609 3398602222405496523 v} :=
  ⟨0, certify 3698160658676859375 165143645797918929 1574837609 3398602222405496523 0 (by decide +kernel)⟩

private def data261_10 : Record := (3698160658676859375, 911751352053888669, 8017288553, 3398602222405496523, 0)

private def data261_10_cert : {o : Record // Valid o} :=
  ⟨data261_10, finish data261_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_10_s0.property data261_10_s1.property) data261_10_s2.property) data261_10_s3.property) (by decide +kernel)⟩

private def data261_11_s0 : {v : ℕ // Piece 3698160658676859375 2314034079153820608 2147483648 833063350437305598 v} :=
  ⟨1, certify 3698160658676859375 2314034079153820608 2147483648 833063350437305598 1 (by decide +kernel)⟩

private def data261_11_s1 : {v : ℕ // Piece 3698160658676859375 833063350437305598 2147483648 1810848674073967788 v} :=
  ⟨0, certify 3698160658676859375 833063350437305598 2147483648 1810848674073967788 0 (by decide +kernel)⟩

private def data261_11_s2 : {v : ℕ // Piece 3698160658676859375 1810848674073967788 2147483648 2543423476685901303 v} :=
  ⟨1, certify 3698160658676859375 1810848674073967788 2147483648 2543423476685901303 1 (by decide +kernel)⟩

private def data261_11_s3 : {v : ℕ // Piece 3698160658676859375 2543423476685901303 1574837609 2947579946914241886 v} :=
  ⟨1, certify 3698160658676859375 2543423476685901303 1574837609 2947579946914241886 1 (by decide +kernel)⟩

private def data261_11 : Record := (3698160658676859375, 2314034079153820608, 8017288553, 2947579946914241886, 1)

private def data261_11_cert : {o : Record // Valid o} :=
  ⟨data261_11, finish data261_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_11_s0.property data261_11_s1.property) data261_11_s2.property) data261_11_s3.property) (by decide +kernel)⟩

private def data261_12_s0 : {v : ℕ // Piece 3698160658676859375 766107899286609346 2147483648 2806352101522137601 v} :=
  ⟨0, certify 3698160658676859375 766107899286609346 2147483648 2806352101522137601 0 (by decide +kernel)⟩

private def data261_12_s1 : {v : ℕ // Piece 3698160658676859375 2806352101522137601 2147483648 3264049788086356006 v} :=
  ⟨1, certify 3698160658676859375 2806352101522137601 2147483648 3264049788086356006 1 (by decide +kernel)⟩

private def data261_12_s2 : {v : ℕ // Piece 3698160658676859375 3264049788086356006 2147483648 3317275439650494061 v} :=
  ⟨0, certify 3698160658676859375 3264049788086356006 2147483648 3317275439650494061 0 (by decide +kernel)⟩

private def data261_12_s3 : {v : ℕ // Piece 3698160658676859375 3317275439650494061 1574837609 885936598025918732 v} :=
  ⟨0, certify 3698160658676859375 3317275439650494061 1574837609 885936598025918732 0 (by decide +kernel)⟩

private def data261_12 : Record := (3698160658676859375, 766107899286609346, 8017288553, 885936598025918732, 1)

private def data261_12_cert : {o : Record // Valid o} :=
  ⟨data261_12, finish data261_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_12_s0.property data261_12_s1.property) data261_12_s2.property) data261_12_s3.property) (by decide +kernel)⟩

private def data261_13_s0 : {v : ℕ // Piece 3698160658676859375 1620906774094609997 2147483648 1899285380135829407 v} :=
  ⟨0, certify 3698160658676859375 1620906774094609997 2147483648 1899285380135829407 0 (by decide +kernel)⟩

private def data261_13_s1 : {v : ℕ // Piece 3698160658676859375 1899285380135829407 2147483648 3208361709533825492 v} :=
  ⟨0, certify 3698160658676859375 1899285380135829407 2147483648 3208361709533825492 0 (by decide +kernel)⟩

private def data261_13_s2 : {v : ℕ // Piece 3698160658676859375 3208361709533825492 2147483648 3310906032430901627 v} :=
  ⟨0, certify 3698160658676859375 3208361709533825492 2147483648 3310906032430901627 0 (by decide +kernel)⟩

private def data261_13_s3 : {v : ℕ // Piece 3698160658676859375 3310906032430901627 1574837609 1317157314690890149 v} :=
  ⟨1, certify 3698160658676859375 3310906032430901627 1574837609 1317157314690890149 1 (by decide +kernel)⟩

private def data261_13 : Record := (3698160658676859375, 1620906774094609997, 8017288553, 1317157314690890149, 1)

private def data261_13_cert : {o : Record // Valid o} :=
  ⟨data261_13, finish data261_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_13_s0.property data261_13_s1.property) data261_13_s2.property) data261_13_s3.property) (by decide +kernel)⟩

private def data261_14_s0 : {v : ℕ // Piece 3698160658676859375 1358674976779936304 2147483648 175812279205052549 v} :=
  ⟨0, certify 3698160658676859375 1358674976779936304 2147483648 175812279205052549 0 (by decide +kernel)⟩

private def data261_14_s1 : {v : ℕ // Piece 3698160658676859375 175812279205052549 2147483648 3650542506056501144 v} :=
  ⟨1, certify 3698160658676859375 175812279205052549 2147483648 3650542506056501144 1 (by decide +kernel)⟩

private def data261_14_s2 : {v : ℕ // Piece 3698160658676859375 3650542506056501144 2147483648 1714894209944368214 v} :=
  ⟨0, certify 3698160658676859375 3650542506056501144 2147483648 1714894209944368214 0 (by decide +kernel)⟩

private def data261_14_s3 : {v : ℕ // Piece 3698160658676859375 1714894209944368214 1574837609 1785331107901287943 v} :=
  ⟨0, certify 3698160658676859375 1714894209944368214 1574837609 1785331107901287943 0 (by decide +kernel)⟩

private def data261_14 : Record := (3698160658676859375, 1358674976779936304, 8017288553, 1785331107901287943, 1)

private def data261_14_cert : {o : Record // Valid o} :=
  ⟨data261_14, finish data261_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_14_s0.property data261_14_s1.property) data261_14_s2.property) data261_14_s3.property) (by decide +kernel)⟩

private def data261_15_s0 : {v : ℕ // Piece 3698160658676859375 453082929313494178 2147483648 3363940147624684393 v} :=
  ⟨1, certify 3698160658676859375 453082929313494178 2147483648 3363940147624684393 1 (by decide +kernel)⟩

private def data261_15_s1 : {v : ℕ // Piece 3698160658676859375 3363940147624684393 2147483648 315100682328339808 v} :=
  ⟨0, certify 3698160658676859375 3363940147624684393 2147483648 315100682328339808 0 (by decide +kernel)⟩

private def data261_15_s2 : {v : ℕ // Piece 3698160658676859375 315100682328339808 2147483648 2189774098490350798 v} :=
  ⟨0, certify 3698160658676859375 315100682328339808 2147483648 2189774098490350798 0 (by decide +kernel)⟩

private def data261_15_s3 : {v : ℕ // Piece 3698160658676859375 2189774098490350798 1574837609 2244599963244357701 v} :=
  ⟨1, certify 3698160658676859375 2189774098490350798 1574837609 2244599963244357701 1 (by decide +kernel)⟩

private def data261_15 : Record := (3698160658676859375, 453082929313494178, 8017288553, 2244599963244357701, 0)

private def data261_15_cert : {o : Record // Valid o} :=
  ⟨data261_15, finish data261_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_15_s0.property data261_15_s1.property) data261_15_s2.property) data261_15_s3.property) (by decide +kernel)⟩

private def data261_16_s0 : {v : ℕ // Piece 3698160658676859375 2811934294771154976 2147483648 448983279735316506 v} :=
  ⟨1, certify 3698160658676859375 2811934294771154976 2147483648 448983279735316506 1 (by decide +kernel)⟩

private def data261_16_s1 : {v : ℕ // Piece 3698160658676859375 448983279735316506 2147483648 1716295393696035186 v} :=
  ⟨0, certify 3698160658676859375 448983279735316506 2147483648 1716295393696035186 0 (by decide +kernel)⟩

private def data261_16_s2 : {v : ℕ // Piece 3698160658676859375 1716295393696035186 2147483648 2521934461229128641 v} :=
  ⟨1, certify 3698160658676859375 1716295393696035186 2147483648 2521934461229128641 1 (by decide +kernel)⟩

private def data261_16_s3 : {v : ℕ // Piece 3698160658676859375 2521934461229128641 1574837609 169833882724436817 v} :=
  ⟨0, certify 3698160658676859375 2521934461229128641 1574837609 169833882724436817 0 (by decide +kernel)⟩

private def data261_16 : Record := (3698160658676859375, 2811934294771154976, 8017288553, 169833882724436817, 0)

private def data261_16_cert : {o : Record // Valid o} :=
  ⟨data261_16, finish data261_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_16_s0.property data261_16_s1.property) data261_16_s2.property) data261_16_s3.property) (by decide +kernel)⟩

private def data261_17_s0 : {v : ℕ // Piece 3698160658676859375 3003663459473638407 2147483648 3145085510244232617 v} :=
  ⟨1, certify 3698160658676859375 3003663459473638407 2147483648 3145085510244232617 1 (by decide +kernel)⟩

private def data261_17_s1 : {v : ℕ // Piece 3698160658676859375 3145085510244232617 2147483648 3110789187366881877 v} :=
  ⟨0, certify 3698160658676859375 3145085510244232617 2147483648 3110789187366881877 0 (by decide +kernel)⟩

private def data261_17_s2 : {v : ℕ // Piece 3698160658676859375 3110789187366881877 2147483648 2730650134689115812 v} :=
  ⟨1, certify 3698160658676859375 3110789187366881877 2147483648 2730650134689115812 1 (by decide +kernel)⟩

private def data261_17_s3 : {v : ℕ // Piece 3698160658676859375 2730650134689115812 1574837609 1036209742093625994 v} :=
  ⟨0, certify 3698160658676859375 2730650134689115812 1574837609 1036209742093625994 0 (by decide +kernel)⟩

private def data261_17 : Record := (3698160658676859375, 3003663459473638407, 8017288553, 1036209742093625994, 0)

private def data261_17_cert : {o : Record // Valid o} :=
  ⟨data261_17, finish data261_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_17_s0.property data261_17_s1.property) data261_17_s2.property) data261_17_s3.property) (by decide +kernel)⟩

private def data261_18_s0 : {v : ℕ // Piece 3698160658676859375 3086233874247202299 2147483648 1202415420429049644 v} :=
  ⟨0, certify 3698160658676859375 3086233874247202299 2147483648 1202415420429049644 0 (by decide +kernel)⟩

private def data261_18_s1 : {v : ℕ // Piece 3698160658676859375 1202415420429049644 2147483648 2152407629853996714 v} :=
  ⟨0, certify 3698160658676859375 1202415420429049644 2147483648 2152407629853996714 0 (by decide +kernel)⟩

private def data261_18_s2 : {v : ℕ // Piece 3698160658676859375 2152407629853996714 2147483648 789549245613869634 v} :=
  ⟨1, certify 3698160658676859375 2152407629853996714 2147483648 789549245613869634 1 (by decide +kernel)⟩

private def data261_18_s3 : {v : ℕ // Piece 3698160658676859375 789549245613869634 1574837609 519389392312683108 v} :=
  ⟨1, certify 3698160658676859375 789549245613869634 1574837609 519389392312683108 1 (by decide +kernel)⟩

private def data261_18 : Record := (3698160658676859375, 3086233874247202299, 8017288553, 519389392312683108, 0)

private def data261_18_cert : {o : Record // Valid o} :=
  ⟨data261_18, finish data261_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_18_s0.property data261_18_s1.property) data261_18_s2.property) data261_18_s3.property) (by decide +kernel)⟩

private def data261_19_s0 : {v : ℕ // Piece 3698160658676859375 3528914012564522643 2147483648 768674792222044308 v} :=
  ⟨0, certify 3698160658676859375 3528914012564522643 2147483648 768674792222044308 0 (by decide +kernel)⟩

private def data261_19_s1 : {v : ℕ // Piece 3698160658676859375 768674792222044308 2147483648 1050513849338924673 v} :=
  ⟨1, certify 3698160658676859375 768674792222044308 2147483648 1050513849338924673 1 (by decide +kernel)⟩

private def data261_19_s2 : {v : ℕ // Piece 3698160658676859375 1050513849338924673 2147483648 1251266502270109113 v} :=
  ⟨0, certify 3698160658676859375 1050513849338924673 2147483648 1251266502270109113 0 (by decide +kernel)⟩

private def data261_19_s3 : {v : ℕ // Piece 3698160658676859375 1251266502270109113 1574837609 903222111798651231 v} :=
  ⟨1, certify 3698160658676859375 1251266502270109113 1574837609 903222111798651231 1 (by decide +kernel)⟩

private def data261_19 : Record := (3698160658676859375, 3528914012564522643, 8017288553, 903222111798651231, 0)

private def data261_19_cert : {o : Record // Valid o} :=
  ⟨data261_19, finish data261_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_19_s0.property data261_19_s1.property) data261_19_s2.property) data261_19_s3.property) (by decide +kernel)⟩

private def data261_20_s0 : {v : ℕ // Piece 3698160658676859375 607424579457762600 2147483648 926438352876193725 v} :=
  ⟨0, certify 3698160658676859375 607424579457762600 2147483648 926438352876193725 0 (by decide +kernel)⟩

private def data261_20_s1 : {v : ℕ // Piece 3698160658676859375 926438352876193725 2147483648 951713780613933600 v} :=
  ⟨0, certify 3698160658676859375 926438352876193725 2147483648 951713780613933600 0 (by decide +kernel)⟩

private def data261_20_s2 : {v : ℕ // Piece 3698160658676859375 951713780613933600 2147483648 1382891192181713475 v} :=
  ⟨1, certify 3698160658676859375 951713780613933600 2147483648 1382891192181713475 1 (by decide +kernel)⟩

private def data261_20_s3 : {v : ℕ // Piece 3698160658676859375 1382891192181713475 1574837609 2865200085582452325 v} :=
  ⟨0, certify 3698160658676859375 1382891192181713475 1574837609 2865200085582452325 0 (by decide +kernel)⟩

private def data261_20 : Record := (3698160658676859375, 607424579457762600, 8017288553, 2865200085582452325, 1)

private def data261_20_cert : {o : Record // Valid o} :=
  ⟨data261_20, finish data261_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_20_s0.property data261_20_s1.property) data261_20_s2.property) data261_20_s3.property) (by decide +kernel)⟩

private def data261_21_s0 : {v : ℕ // Piece 3698160658676859375 1493699948997692625 2147483648 2922790500499408875 v} :=
  ⟨0, certify 3698160658676859375 1493699948997692625 2147483648 2922790500499408875 0 (by decide +kernel)⟩

private def data261_21_s1 : {v : ℕ // Piece 3698160658676859375 2922790500499408875 2147483648 132113638621534500 v} :=
  ⟨1, certify 3698160658676859375 2922790500499408875 2147483648 132113638621534500 1 (by decide +kernel)⟩

private def data261_21_s2 : {v : ℕ // Piece 3698160658676859375 132113638621534500 2147483648 814711172833585125 v} :=
  ⟨0, certify 3698160658676859375 132113638621534500 2147483648 814711172833585125 0 (by decide +kernel)⟩

private def data261_21_s3 : {v : ℕ // Piece 3698160658676859375 814711172833585125 1574837609 2255211847231630875 v} :=
  ⟨0, certify 3698160658676859375 814711172833585125 1574837609 2255211847231630875 0 (by decide +kernel)⟩

private def data261_21 : Record := (3698160658676859375, 1493699948997692625, 8017288553, 2255211847231630875, 1)

private def data261_21_cert : {o : Record // Valid o} :=
  ⟨data261_21, finish data261_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_21_s0.property data261_21_s1.property) data261_21_s2.property) data261_21_s3.property) (by decide +kernel)⟩

private def data261_22_s0 : {v : ℕ // Piece 3698160658676859375 3393075582458966250 2147483648 2064526940498281875 v} :=
  ⟨0, certify 3698160658676859375 3393075582458966250 2147483648 2064526940498281875 0 (by decide +kernel)⟩

private def data261_22_s1 : {v : ℕ // Piece 3698160658676859375 2064526940498281875 2147483648 2305331739675050625 v} :=
  ⟨0, certify 3698160658676859375 2064526940498281875 2147483648 2305331739675050625 0 (by decide +kernel)⟩

private def data261_22_s2 : {v : ℕ // Piece 3698160658676859375 2305331739675050625 2147483648 1556535302784866250 v} :=
  ⟨0, certify 3698160658676859375 2305331739675050625 2147483648 1556535302784866250 0 (by decide +kernel)⟩

private def data261_22_s3 : {v : ℕ // Piece 3698160658676859375 1556535302784866250 1574837609 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 1556535302784866250 1574837609 1682138752218973125 0 (by decide +kernel)⟩

private def data261_22 : Record := (3698160658676859375, 3393075582458966250, 8017288553, 1682138752218973125, 0)

private def data261_22_cert : {o : Record // Valid o} :=
  ⟨data261_22, finish data261_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_22_s0.property data261_22_s1.property) data261_22_s2.property) data261_22_s3.property) (by decide +kernel)⟩

private def data261_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data261_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data261_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data261_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 1574837609 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 3402307805982710625 1574837609 147926426347074375 1 (by decide +kernel)⟩

private def data261_23 : Record := (3698160658676859375, 443779279041223125, 8017288553, 147926426347074375, 0)

private def data261_23_cert : {o : Record // Valid o} :=
  ⟨data261_23, finish data261_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data261_23_s0.property data261_23_s1.property) data261_23_s2.property) data261_23_s3.property) (by decide +kernel)⟩


private def runs261 : List Record := [data261_0, data261_1, data261_2, data261_3, data261_4, data261_5, data261_6, data261_7, data261_8, data261_9, data261_10, data261_11, data261_12, data261_13, data261_14, data261_15, data261_16, data261_17, data261_18, data261_19, data261_20, data261_21, data261_22, data261_23]

private lemma cert261 : ∀ o ∈ runs261, Valid o :=
  valid_cons (o := data261_0) data261_0_cert.property (
    valid_cons (o := data261_1) data261_1_cert.property (
    valid_cons (o := data261_2) data261_2_cert.property (
    valid_cons (o := data261_3) data261_3_cert.property (
    valid_cons (o := data261_4) data261_4_cert.property (
    valid_cons (o := data261_5) data261_5_cert.property (
    valid_cons (o := data261_6) data261_6_cert.property (
    valid_cons (o := data261_7) data261_7_cert.property (
    valid_cons (o := data261_8) data261_8_cert.property (
    valid_cons (o := data261_9) data261_9_cert.property (
    valid_cons (o := data261_10) data261_10_cert.property (
    valid_cons (o := data261_11) data261_11_cert.property (
    valid_cons (o := data261_12) data261_12_cert.property (
    valid_cons (o := data261_13) data261_13_cert.property (
    valid_cons (o := data261_14) data261_14_cert.property (
    valid_cons (o := data261_15) data261_15_cert.property (
    valid_cons (o := data261_16) data261_16_cert.property (
    valid_cons (o := data261_17) data261_17_cert.property (
    valid_cons (o := data261_18) data261_18_cert.property (
    valid_cons (o := data261_19) data261_19_cert.property (
    valid_cons (o := data261_20) data261_20_cert.property (
    valid_cons (o := data261_21) data261_21_cert.property (
    valid_cons (o := data261_22) data261_22_cert.property (
    valid_cons (o := data261_23) data261_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row261 : Covered 261 25 17325 :=
  col25 261 (by decide) runs261 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert261 (by decide +kernel)

private def data268_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data268_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data268_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data268_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 1789163609 310576316243880992 v} :=
  ⟨1, certify 3698160658676859375 116600054547687166 1789163609 310576316243880992 1 (by decide +kernel)⟩

private def data268_0 : Record := (3698160658676859375, 1, 8231614553, 310576316243880992, 1)

private def data268_0_cert : {o : Record // Valid o} :=
  ⟨data268_0, finish data268_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_0_s0.property data268_0_s1.property) data268_0_s2.property) data268_0_s3.property) (by decide +kernel)⟩

private def data268_1_s0 : {v : ℕ // Piece 3698160658676859375 2604425148954678782 2147483648 1130738552755968617 v} :=
  ⟨1, certify 3698160658676859375 2604425148954678782 2147483648 1130738552755968617 1 (by decide +kernel)⟩

private def data268_1_s1 : {v : ℕ // Piece 3698160658676859375 1130738552755968617 2147483648 1042795302220776002 v} :=
  ⟨0, certify 3698160658676859375 1130738552755968617 2147483648 1042795302220776002 0 (by decide +kernel)⟩

private def data268_1_s2 : {v : ℕ // Piece 3698160658676859375 1042795302220776002 2147483648 2217526298626536812 v} :=
  ⟨1, certify 3698160658676859375 1042795302220776002 2147483648 2217526298626536812 1 (by decide +kernel)⟩

private def data268_1_s3 : {v : ℕ // Piece 3698160658676859375 2217526298626536812 1789163609 2563466917605371119 v} :=
  ⟨0, certify 3698160658676859375 2217526298626536812 1789163609 2563466917605371119 0 (by decide +kernel)⟩

private def data268_1 : Record := (3698160658676859375, 2604425148954678782, 8231614553, 2563466917605371119, 0)

private def data268_1_cert : {o : Record // Valid o} :=
  ⟨data268_1, finish data268_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_1_s0.property data268_1_s1.property) data268_1_s2.property) data268_1_s3.property) (by decide +kernel)⟩

private def data268_2_s0 : {v : ℕ // Piece 3698160658676859375 1450842618249883799 2147483648 72907280508551144 v} :=
  ⟨0, certify 3698160658676859375 1450842618249883799 2147483648 72907280508551144 0 (by decide +kernel)⟩

private def data268_2_s1 : {v : ℕ // Piece 3698160658676859375 72907280508551144 2147483648 2518010856051886964 v} :=
  ⟨1, certify 3698160658676859375 72907280508551144 2147483648 2518010856051886964 1 (by decide +kernel)⟩

private def data268_2_s2 : {v : ℕ // Piece 3698160658676859375 2518010856051886964 2147483648 3540879916856248634 v} :=
  ⟨0, certify 3698160658676859375 2518010856051886964 2147483648 3540879916856248634 0 (by decide +kernel)⟩

private def data268_2_s3 : {v : ℕ // Piece 3698160658676859375 3540879916856248634 1789163609 3253347331583864233 v} :=
  ⟨0, certify 3698160658676859375 3540879916856248634 1789163609 3253347331583864233 0 (by decide +kernel)⟩

private def data268_2 : Record := (3698160658676859375, 1450842618249883799, 8231614553, 3253347331583864233, 1)

private def data268_2_cert : {o : Record // Valid o} :=
  ⟨data268_2, finish data268_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_2_s0.property data268_2_s1.property) data268_2_s2.property) data268_2_s3.property) (by decide +kernel)⟩

private def data268_3_s0 : {v : ℕ // Piece 3698160658676859375 2693732834611088143 2147483648 528685879305746683 v} :=
  ⟨1, certify 3698160658676859375 2693732834611088143 2147483648 528685879305746683 1 (by decide +kernel)⟩

private def data268_3_s1 : {v : ℕ // Piece 3698160658676859375 528685879305746683 2147483648 1314808560223838923 v} :=
  ⟨1, certify 3698160658676859375 528685879305746683 2147483648 1314808560223838923 1 (by decide +kernel)⟩

private def data268_3_s2 : {v : ℕ // Piece 3698160658676859375 1314808560223838923 2147483648 298160435353372738 v} :=
  ⟨1, certify 3698160658676859375 1314808560223838923 2147483648 298160435353372738 1 (by decide +kernel)⟩

private def data268_3_s3 : {v : ℕ // Piece 3698160658676859375 298160435353372738 1789163609 1338351613480684106 v} :=
  ⟨1, certify 3698160658676859375 298160435353372738 1789163609 1338351613480684106 1 (by decide +kernel)⟩

private def data268_3 : Record := (3698160658676859375, 2693732834611088143, 8231614553, 1338351613480684106, 0)

private def data268_3_cert : {o : Record // Valid o} :=
  ⟨data268_3, finish data268_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_3_s0.property data268_3_s1.property) data268_3_s2.property) data268_3_s3.property) (by decide +kernel)⟩

private def data268_4_s0 : {v : ℕ // Piece 3698160658676859375 906438706200385221 2147483648 3059540619953205351 v} :=
  ⟨1, certify 3698160658676859375 906438706200385221 2147483648 3059540619953205351 1 (by decide +kernel)⟩

private def data268_4_s1 : {v : ℕ // Piece 3698160658676859375 3059540619953205351 2147483648 1684066065700987506 v} :=
  ⟨0, certify 3698160658676859375 3059540619953205351 2147483648 1684066065700987506 0 (by decide +kernel)⟩

private def data268_4_s2 : {v : ℕ // Piece 3698160658676859375 1684066065700987506 2147483648 484061870564117436 v} :=
  ⟨0, certify 3698160658676859375 1684066065700987506 2147483648 484061870564117436 0 (by decide +kernel)⟩

private def data268_4_s3 : {v : ℕ // Piece 3698160658676859375 484061870564117436 1789163609 521578188353322357 v} :=
  ⟨0, certify 3698160658676859375 484061870564117436 1789163609 521578188353322357 0 (by decide +kernel)⟩

private def data268_4 : Record := (3698160658676859375, 906438706200385221, 8231614553, 521578188353322357, 1)

private def data268_4_cert : {o : Record // Valid o} :=
  ⟨data268_4, finish data268_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_4_s0.property data268_4_s1.property) data268_4_s2.property) data268_4_s3.property) (by decide +kernel)⟩

private def data268_5_s0 : {v : ℕ // Piece 3698160658676859375 378166693127898372 2147483648 551921223756675282 v} :=
  ⟨0, certify 3698160658676859375 378166693127898372 2147483648 551921223756675282 0 (by decide +kernel)⟩

private def data268_5_s1 : {v : ℕ // Piece 3698160658676859375 551921223756675282 2147483648 1807028531684188242 v} :=
  ⟨0, certify 3698160658676859375 551921223756675282 2147483648 1807028531684188242 0 (by decide +kernel)⟩

private def data268_5_s2 : {v : ℕ // Piece 3698160658676859375 1807028531684188242 2147483648 2367737663703193752 v} :=
  ⟨0, certify 3698160658676859375 1807028531684188242 2147483648 2367737663703193752 0 (by decide +kernel)⟩

private def data268_5_s3 : {v : ℕ // Piece 3698160658676859375 2367737663703193752 1789163609 372935543585201274 v} :=
  ⟨0, certify 3698160658676859375 2367737663703193752 1789163609 372935543585201274 0 (by decide +kernel)⟩

private def data268_5 : Record := (3698160658676859375, 378166693127898372, 8231614553, 372935543585201274, 0)

private def data268_5_cert : {o : Record // Valid o} :=
  ⟨data268_5, finish data268_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_5_s0.property data268_5_s1.property) data268_5_s2.property) data268_5_s3.property) (by decide +kernel)⟩

private def data268_6_s0 : {v : ℕ // Piece 3698160658676859375 2091815363133205804 2147483648 2750899269876141424 v} :=
  ⟨0, certify 3698160658676859375 2091815363133205804 2147483648 2750899269876141424 0 (by decide +kernel)⟩

private def data268_6_s1 : {v : ℕ // Piece 3698160658676859375 2750899269876141424 2147483648 1439136703064850019 v} :=
  ⟨1, certify 3698160658676859375 2750899269876141424 2147483648 1439136703064850019 1 (by decide +kernel)⟩

private def data268_6_s2 : {v : ℕ // Piece 3698160658676859375 1439136703064850019 2147483648 436261103474964589 v} :=
  ⟨0, certify 3698160658676859375 1439136703064850019 2147483648 436261103474964589 0 (by decide +kernel)⟩

private def data268_6_s3 : {v : ℕ // Piece 3698160658676859375 436261103474964589 1789163609 2923891902854724443 v} :=
  ⟨0, certify 3698160658676859375 436261103474964589 1789163609 2923891902854724443 0 (by decide +kernel)⟩

private def data268_6 : Record := (3698160658676859375, 2091815363133205804, 8231614553, 2923891902854724443, 1)

private def data268_6_cert : {o : Record // Valid o} :=
  ⟨data268_6, finish data268_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_6_s0.property data268_6_s1.property) data268_6_s2.property) data268_6_s3.property) (by decide +kernel)⟩

private def data268_7_s0 : {v : ℕ // Piece 3698160658676859375 3210931387549374428 2147483648 3486886662456690893 v} :=
  ⟨1, certify 3698160658676859375 3210931387549374428 2147483648 3486886662456690893 1 (by decide +kernel)⟩

private def data268_7_s1 : {v : ℕ // Piece 3698160658676859375 3486886662456690893 2147483648 3571811372003635058 v} :=
  ⟨1, certify 3698160658676859375 3486886662456690893 2147483648 3571811372003635058 1 (by decide +kernel)⟩

private def data268_7_s2 : {v : ℕ // Piece 3698160658676859375 3571811372003635058 2147483648 812140787469097298 v} :=
  ⟨0, certify 3698160658676859375 3571811372003635058 2147483648 812140787469097298 0 (by decide +kernel)⟩

private def data268_7_s3 : {v : ℕ // Piece 3698160658676859375 812140787469097298 1789163609 3065700853484806951 v} :=
  ⟨0, certify 3698160658676859375 812140787469097298 1789163609 3065700853484806951 0 (by decide +kernel)⟩

private def data268_7 : Record := (3698160658676859375, 3210931387549374428, 8231614553, 3065700853484806951, 0)

private def data268_7_cert : {o : Record // Valid o} :=
  ⟨data268_7, finish data268_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_7_s0.property data268_7_s1.property) data268_7_s2.property) data268_7_s3.property) (by decide +kernel)⟩

private def data268_8_s0 : {v : ℕ // Piece 3698160658676859375 518371443442682231 2147483648 3171270835494238286 v} :=
  ⟨1, certify 3698160658676859375 518371443442682231 2147483648 3171270835494238286 1 (by decide +kernel)⟩

private def data268_8_s1 : {v : ℕ // Piece 3698160658676859375 3171270835494238286 2147483648 2720157295855087241 v} :=
  ⟨1, certify 3698160658676859375 3171270835494238286 2147483648 2720157295855087241 1 (by decide +kernel)⟩

private def data268_8_s2 : {v : ℕ // Piece 3698160658676859375 2720157295855087241 2147483648 1362117547098650471 v} :=
  ⟨0, certify 3698160658676859375 2720157295855087241 2147483648 1362117547098650471 0 (by decide +kernel)⟩

private def data268_8_s3 : {v : ℕ // Piece 3698160658676859375 1362117547098650471 1789163609 1362221888009396902 v} :=
  ⟨1, certify 3698160658676859375 1362117547098650471 1789163609 1362221888009396902 1 (by decide +kernel)⟩

private def data268_8 : Record := (3698160658676859375, 518371443442682231, 8231614553, 1362221888009396902, 1)

private def data268_8_cert : {o : Record // Valid o} :=
  ⟨data268_8, finish data268_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_8_s0.property data268_8_s1.property) data268_8_s2.property) data268_8_s3.property) (by decide +kernel)⟩

private def data268_9_s0 : {v : ℕ // Piece 3698160658676859375 3209533246956318067 2147483648 528161245937387077 v} :=
  ⟨0, certify 3698160658676859375 3209533246956318067 2147483648 528161245937387077 0 (by decide +kernel)⟩

private def data268_9_s1 : {v : ℕ // Piece 3698160658676859375 528161245937387077 2147483648 1164571633589039512 v} :=
  ⟨1, certify 3698160658676859375 528161245937387077 2147483648 1164571633589039512 1 (by decide +kernel)⟩

private def data268_9_s2 : {v : ℕ // Piece 3698160658676859375 1164571633589039512 2147483648 2109996765390578122 v} :=
  ⟨0, certify 3698160658676859375 1164571633589039512 2147483648 2109996765390578122 0 (by decide +kernel)⟩

private def data268_9_s3 : {v : ℕ // Piece 3698160658676859375 2109996765390578122 1789163609 3426984233635060589 v} :=
  ⟨0, certify 3698160658676859375 2109996765390578122 1789163609 3426984233635060589 0 (by decide +kernel)⟩

private def data268_9 : Record := (3698160658676859375, 3209533246956318067, 8231614553, 3426984233635060589, 1)

private def data268_9_cert : {o : Record // Valid o} :=
  ⟨data268_9, finish data268_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_9_s0.property data268_9_s1.property) data268_9_s2.property) data268_9_s3.property) (by decide +kernel)⟩

private def data268_10_s0 : {v : ℕ // Piece 3698160658676859375 3333340083756654294 2147483648 310502204738734614 v} :=
  ⟨0, certify 3698160658676859375 3333340083756654294 2147483648 310502204738734614 0 (by decide +kernel)⟩

private def data268_10_s1 : {v : ℕ // Piece 3698160658676859375 310502204738734614 2147483648 1257453730718488284 v} :=
  ⟨1, certify 3698160658676859375 310502204738734614 2147483648 1257453730718488284 1 (by decide +kernel)⟩

private def data268_10_s2 : {v : ℕ // Piece 3698160658676859375 1257453730718488284 2147483648 160271233862903304 v} :=
  ⟨1, certify 3698160658676859375 1257453730718488284 2147483648 160271233862903304 1 (by decide +kernel)⟩

private def data268_10_s3 : {v : ℕ // Piece 3698160658676859375 160271233862903304 1789163609 1879968870499826523 v} :=
  ⟨1, certify 3698160658676859375 160271233862903304 1789163609 1879968870499826523 1 (by decide +kernel)⟩

private def data268_10 : Record := (3698160658676859375, 3333340083756654294, 8231614553, 1879968870499826523, 1)

private def data268_10_cert : {o : Record // Valid o} :=
  ⟨data268_10, finish data268_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_10_s0.property data268_10_s1.property) data268_10_s2.property) data268_10_s3.property) (by decide +kernel)⟩

private def data268_11_s0 : {v : ℕ // Piece 3698160658676859375 1654894192584906858 2147483648 3494959438775041848 v} :=
  ⟨1, certify 3698160658676859375 1654894192584906858 2147483648 3494959438775041848 1 (by decide +kernel)⟩

private def data268_11_s1 : {v : ℕ // Piece 3698160658676859375 3494959438775041848 2147483648 543631778015104038 v} :=
  ⟨0, certify 3698160658676859375 3494959438775041848 2147483648 543631778015104038 0 (by decide +kernel)⟩

private def data268_11_s2 : {v : ℕ // Piece 3698160658676859375 543631778015104038 2147483648 1966140110625250053 v} :=
  ⟨0, certify 3698160658676859375 543631778015104038 2147483648 1966140110625250053 0 (by decide +kernel)⟩

private def data268_11_s3 : {v : ℕ // Piece 3698160658676859375 1966140110625250053 1789163609 786567805496111886 v} :=
  ⟨1, certify 3698160658676859375 1966140110625250053 1789163609 786567805496111886 1 (by decide +kernel)⟩

private def data268_11 : Record := (3698160658676859375, 1654894192584906858, 8231614553, 786567805496111886, 0)

private def data268_11_cert : {o : Record // Valid o} :=
  ⟨data268_11, finish data268_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_11_s0.property data268_11_s1.property) data268_11_s2.property) data268_11_s3.property) (by decide +kernel)⟩

private def data268_12_s0 : {v : ℕ // Piece 3698160658676859375 2174624741460926221 2147483648 1931656710948132601 v} :=
  ⟨1, certify 3698160658676859375 2174624741460926221 2147483648 1931656710948132601 1 (by decide +kernel)⟩

private def data268_12_s1 : {v : ℕ // Piece 3698160658676859375 1931656710948132601 2147483648 1392458915608154131 v} :=
  ⟨1, certify 3698160658676859375 1931656710948132601 2147483648 1392458915608154131 1 (by decide +kernel)⟩

private def data268_12_s2 : {v : ℕ // Piece 3698160658676859375 1392458915608154131 2147483648 1895895429967735936 v} :=
  ⟨1, certify 3698160658676859375 1392458915608154131 2147483648 1895895429967735936 1 (by decide +kernel)⟩

private def data268_12_s3 : {v : ℕ // Piece 3698160658676859375 1895895429967735936 1789163609 593137123477713107 v} :=
  ⟨0, certify 3698160658676859375 1895895429967735936 1789163609 593137123477713107 0 (by decide +kernel)⟩

private def data268_12 : Record := (3698160658676859375, 2174624741460926221, 8231614553, 593137123477713107, 1)

private def data268_12_cert : {o : Record // Valid o} :=
  ⟨data268_12, finish data268_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_12_s0.property data268_12_s1.property) data268_12_s2.property) data268_12_s3.property) (by decide +kernel)⟩

private def data268_13_s0 : {v : ℕ // Piece 3698160658676859375 2447787562212994997 2147483648 2624820000005889407 v} :=
  ⟨1, certify 3698160658676859375 2447787562212994997 2147483648 2624820000005889407 1 (by decide +kernel)⟩

private def data268_13_s1 : {v : ℕ // Piece 3698160658676859375 2624820000005889407 2147483648 3394033087004154242 v} :=
  ⟨1, certify 3698160658676859375 2624820000005889407 2147483648 3394033087004154242 1 (by decide +kernel)⟩

private def data268_13_s2 : {v : ℕ // Piece 3698160658676859375 3394033087004154242 2147483648 194056600347639752 v} :=
  ⟨0, certify 3698160658676859375 3394033087004154242 2147483648 194056600347639752 0 (by decide +kernel)⟩

private def data268_13_s3 : {v : ℕ // Piece 3698160658676859375 194056600347639752 1789163609 944450284408428274 v} :=
  ⟨1, certify 3698160658676859375 194056600347639752 1789163609 944450284408428274 1 (by decide +kernel)⟩

private def data268_13 : Record := (3698160658676859375, 2447787562212994997, 8231614553, 944450284408428274, 1)

private def data268_13_cert : {o : Record // Valid o} :=
  ⟨data268_13, finish data268_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_13_s0.property data268_13_s1.property) data268_13_s2.property) data268_13_s3.property) (by decide +kernel)⟩

private def data268_14_s0 : {v : ℕ // Piece 3698160658676859375 1287083004081440054 2147483648 1946966500329465674 v} :=
  ⟨1, certify 3698160658676859375 1287083004081440054 2147483648 1946966500329465674 1 (by decide +kernel)⟩

private def data268_14_s1 : {v : ℕ // Piece 3698160658676859375 1946966500329465674 2147483648 1227524533519464269 v} :=
  ⟨0, certify 3698160658676859375 1946966500329465674 2147483648 1227524533519464269 0 (by decide +kernel)⟩

private def data268_14_s2 : {v : ℕ // Piece 3698160658676859375 1227524533519464269 2147483648 2552494304319787589 v} :=
  ⟨0, certify 3698160658676859375 1227524533519464269 2147483648 2552494304319787589 0 (by decide +kernel)⟩

private def data268_14_s3 : {v : ℕ // Piece 3698160658676859375 2552494304319787589 1789163609 1272103717412975443 v} :=
  ⟨1, certify 3698160658676859375 2552494304319787589 1789163609 1272103717412975443 1 (by decide +kernel)⟩

private def data268_14 : Record := (3698160658676859375, 1287083004081440054, 8231614553, 1272103717412975443, 0)

private def data268_14_cert : {o : Record // Valid o} :=
  ⟨data268_14, finish data268_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_14_s0.property data268_14_s1.property) data268_14_s2.property) data268_14_s3.property) (by decide +kernel)⟩

private def data268_15_s0 : {v : ℕ // Piece 3698160658676859375 3491843839451572303 2147483648 2743519694566028143 v} :=
  ⟨1, certify 3698160658676859375 3491843839451572303 2147483648 2743519694566028143 1 (by decide +kernel)⟩

private def data268_15_s1 : {v : ℕ // Piece 3698160658676859375 2743519694566028143 2147483648 186793834706261683 v} :=
  ⟨1, certify 3698160658676859375 2743519694566028143 2147483648 186793834706261683 1 (by decide +kernel)⟩

private def data268_15_s2 : {v : ℕ // Piece 3698160658676859375 186793834706261683 2147483648 1340350284485960173 v} :=
  ⟨1, certify 3698160658676859375 186793834706261683 2147483648 1340350284485960173 1 (by decide +kernel)⟩

private def data268_15_s3 : {v : ℕ // Piece 3698160658676859375 1340350284485960173 1789163609 3154961409182677076 v} :=
  ⟨1, certify 3698160658676859375 1340350284485960173 1789163609 3154961409182677076 1 (by decide +kernel)⟩

private def data268_15 : Record := (3698160658676859375, 3491843839451572303, 8231614553, 3154961409182677076, 0)

private def data268_15_cert : {o : Record // Valid o} :=
  ⟨data268_15, finish data268_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_15_s0.property data268_15_s1.property) data268_15_s2.property) data268_15_s3.property) (by decide +kernel)⟩

private def data268_16_s0 : {v : ℕ // Piece 3698160658676859375 690681034742752476 2147483648 73027974829510881 v} :=
  ⟨0, certify 3698160658676859375 690681034742752476 2147483648 73027974829510881 0 (by decide +kernel)⟩

private def data268_16_s1 : {v : ℕ // Piece 3698160658676859375 73027974829510881 2147483648 1463124869552623311 v} :=
  ⟨0, certify 3698160658676859375 73027974829510881 2147483648 1463124869552623311 0 (by decide +kernel)⟩

private def data268_16_s2 : {v : ℕ // Piece 3698160658676859375 1463124869552623311 2147483648 3634013761277094891 v} :=
  ⟨0, certify 3698160658676859375 1463124869552623311 2147483648 3634013761277094891 0 (by decide +kernel)⟩

private def data268_16_s3 : {v : ℕ // Piece 3698160658676859375 3634013761277094891 1789163609 2548350492921664317 v} :=
  ⟨1, certify 3698160658676859375 3634013761277094891 1789163609 2548350492921664317 1 (by decide +kernel)⟩

private def data268_16 : Record := (3698160658676859375, 690681034742752476, 8231614553, 2548350492921664317, 1)

private def data268_16_cert : {o : Record // Valid o} :=
  ⟨data268_16, finish data268_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_16_s0.property data268_16_s1.property) data268_16_s2.property) data268_16_s3.property) (by decide +kernel)⟩

private def data268_17_s0 : {v : ℕ // Piece 3698160658676859375 432784026081994032 2147483648 217545523209444492 v} :=
  ⟨1, certify 3698160658676859375 432784026081994032 2147483648 217545523209444492 1 (by decide +kernel)⟩

private def data268_17_s1 : {v : ℕ // Piece 3698160658676859375 217545523209444492 2147483648 3261639060874965627 v} :=
  ⟨0, certify 3698160658676859375 217545523209444492 2147483648 3261639060874965627 0 (by decide +kernel)⟩

private def data268_17_s2 : {v : ℕ // Piece 3698160658676859375 3261639060874965627 2147483648 3562663196712383937 v} :=
  ⟨1, certify 3698160658676859375 3261639060874965627 2147483648 3562663196712383937 1 (by decide +kernel)⟩

private def data268_17_s3 : {v : ℕ // Piece 3698160658676859375 3562663196712383937 1789163609 2970947073249630369 v} :=
  ⟨0, certify 3698160658676859375 3562663196712383937 1789163609 2970947073249630369 0 (by decide +kernel)⟩

private def data268_17 : Record := (3698160658676859375, 432784026081994032, 8231614553, 2970947073249630369, 0)

private def data268_17_cert : {o : Record // Valid o} :=
  ⟨data268_17, finish data268_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_17_s0.property data268_17_s1.property) data268_17_s2.property) data268_17_s3.property) (by decide +kernel)⟩

private def data268_18_s0 : {v : ℕ // Piece 3698160658676859375 2290471557020450424 2147483648 1529256813029897769 v} :=
  ⟨0, certify 3698160658676859375 2290471557020450424 2147483648 1529256813029897769 0 (by decide +kernel)⟩

private def data268_18_s1 : {v : ℕ // Piece 3698160658676859375 1529256813029897769 2147483648 3338742487791601089 v} :=
  ⟨0, certify 3698160658676859375 1529256813029897769 2147483648 3338742487791601089 0 (by decide +kernel)⟩

private def data268_18_s2 : {v : ℕ // Piece 3698160658676859375 3338742487791601089 2147483648 438150896860542759 v} :=
  ⟨1, certify 3698160658676859375 3338742487791601089 2147483648 438150896860542759 1 (by decide +kernel)⟩

private def data268_18_s3 : {v : ℕ // Piece 3698160658676859375 438150896860542759 1789163609 1860666949783784358 v} :=
  ⟨1, certify 3698160658676859375 438150896860542759 1789163609 1860666949783784358 1 (by decide +kernel)⟩

private def data268_18 : Record := (3698160658676859375, 2290471557020450424, 8231614553, 1860666949783784358, 0)

private def data268_18_cert : {o : Record // Valid o} :=
  ⟨data268_18, finish data268_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_18_s0.property data268_18_s1.property) data268_18_s2.property) data268_18_s3.property) (by decide +kernel)⟩

private def data268_19_s0 : {v : ℕ // Piece 3698160658676859375 1291892244960148893 2147483648 2592321131259692433 v} :=
  ⟨1, certify 3698160658676859375 1291892244960148893 2147483648 2592321131259692433 1 (by decide +kernel)⟩

private def data268_19_s1 : {v : ℕ // Piece 3698160658676859375 2592321131259692433 2147483648 3382839994392204048 v} :=
  ⟨0, certify 3698160658676859375 2592321131259692433 2147483648 3382839994392204048 0 (by decide +kernel)⟩

private def data268_19_s2 : {v : ℕ // Piece 3698160658676859375 3382839994392204048 2147483648 1314997650380113488 v} :=
  ⟨0, certify 3698160658676859375 3382839994392204048 2147483648 1314997650380113488 0 (by decide +kernel)⟩

private def data268_19_s3 : {v : ℕ // Piece 3698160658676859375 1314997650380113488 1789163609 1765639024296416856 v} :=
  ⟨1, certify 3698160658676859375 1314997650380113488 1789163609 1765639024296416856 1 (by decide +kernel)⟩

private def data268_19 : Record := (3698160658676859375, 1291892244960148893, 8231614553, 1765639024296416856, 0)

private def data268_19_cert : {o : Record // Valid o} :=
  ⟨data268_19, finish data268_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_19_s0.property data268_19_s1.property) data268_19_s2.property) data268_19_s3.property) (by decide +kernel)⟩

private def data268_20_s0 : {v : ℕ // Piece 3698160658676859375 1645248321616090725 2147483648 3396751203929115600 v} :=
  ⟨0, certify 3698160658676859375 1645248321616090725 2147483648 3396751203929115600 0 (by decide +kernel)⟩

private def data268_20_s1 : {v : ℕ // Piece 3698160658676859375 3396751203929115600 2147483648 2091858173407589850 v} :=
  ⟨0, certify 3698160658676859375 3396751203929115600 2147483648 2091858173407589850 0 (by decide +kernel)⟩

private def data268_20_s2 : {v : ℕ // Piece 3698160658676859375 2091858173407589850 2147483648 1909111681163400975 v} :=
  ⟨1, certify 3698160658676859375 2091858173407589850 2147483648 1909111681163400975 1 (by decide +kernel)⟩

private def data268_20_s3 : {v : ℕ // Piece 3698160658676859375 1909111681163400975 1789163609 2412065775625999200 v} :=
  ⟨1, certify 3698160658676859375 1909111681163400975 1789163609 2412065775625999200 1 (by decide +kernel)⟩

private def data268_20 : Record := (3698160658676859375, 1645248321616090725, 8231614553, 2412065775625999200, 0)

private def data268_20_cert : {o : Record // Valid o} :=
  ⟨data268_20, finish data268_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_20_s0.property data268_20_s1.property) data268_20_s2.property) data268_20_s3.property) (by decide +kernel)⟩

private def data268_21_s0 : {v : ℕ // Piece 3698160658676859375 1449848241582552000 2147483648 57812282710221375 v} :=
  ⟨1, certify 3698160658676859375 1449848241582552000 2147483648 57812282710221375 1 (by decide +kernel)⟩

private def data268_21_s1 : {v : ℕ // Piece 3698160658676859375 57812282710221375 2147483648 2792450555140065750 v} :=
  ⟨0, certify 3698160658676859375 57812282710221375 2147483648 2792450555140065750 0 (by decide +kernel)⟩

private def data268_21_s2 : {v : ℕ // Piece 3698160658676859375 2792450555140065750 2147483648 2042558980457522625 v} :=
  ⟨1, certify 3698160658676859375 2792450555140065750 2147483648 2042558980457522625 1 (by decide +kernel)⟩

private def data268_21_s3 : {v : ℕ // Piece 3698160658676859375 2042558980457522625 1789163609 3219949410364724625 v} :=
  ⟨0, certify 3698160658676859375 2042558980457522625 1789163609 3219949410364724625 0 (by decide +kernel)⟩

private def data268_21 : Record := (3698160658676859375, 1449848241582552000, 8231614553, 3219949410364724625, 0)

private def data268_21_cert : {o : Record // Valid o} :=
  ⟨data268_21, finish data268_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_21_s0.property data268_21_s1.property) data268_21_s2.property) data268_21_s3.property) (by decide +kernel)⟩

private def data268_22_s0 : {v : ℕ // Piece 3698160658676859375 981231674626231875 2147483648 3511633285197922500 v} :=
  ⟨1, certify 3698160658676859375 981231674626231875 2147483648 3511633285197922500 1 (by decide +kernel)⟩

private def data268_22_s1 : {v : ℕ // Piece 3698160658676859375 3511633285197922500 2147483648 697435801119894375 v} :=
  ⟨0, certify 3698160658676859375 3511633285197922500 2147483648 697435801119894375 0 (by decide +kernel)⟩

private def data268_22_s2 : {v : ℕ // Piece 3698160658676859375 697435801119894375 2147483648 2521272865917960000 v} :=
  ⟨0, certify 3698160658676859375 697435801119894375 2147483648 2521272865917960000 0 (by decide +kernel)⟩

private def data268_22_s3 : {v : ℕ // Piece 3698160658676859375 2521272865917960000 1789163609 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 2521272865917960000 1789163609 1682138752218973125 1 (by decide +kernel)⟩

private def data268_22 : Record := (3698160658676859375, 981231674626231875, 8231614553, 1682138752218973125, 0)

private def data268_22_cert : {o : Record // Valid o} :=
  ⟨data268_22, finish data268_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_22_s0.property data268_22_s1.property) data268_22_s2.property) data268_22_s3.property) (by decide +kernel)⟩

private def data268_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data268_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data268_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data268_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 1789163609 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 3402307805982710625 1789163609 147926426347074375 1 (by decide +kernel)⟩

private def data268_23 : Record := (3698160658676859375, 443779279041223125, 8231614553, 147926426347074375, 0)

private def data268_23_cert : {o : Record // Valid o} :=
  ⟨data268_23, finish data268_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data268_23_s0.property data268_23_s1.property) data268_23_s2.property) data268_23_s3.property) (by decide +kernel)⟩


private def runs268 : List Record := [data268_0, data268_1, data268_2, data268_3, data268_4, data268_5, data268_6, data268_7, data268_8, data268_9, data268_10, data268_11, data268_12, data268_13, data268_14, data268_15, data268_16, data268_17, data268_18, data268_19, data268_20, data268_21, data268_22, data268_23]

private lemma cert268 : ∀ o ∈ runs268, Valid o :=
  valid_cons (o := data268_0) data268_0_cert.property (
    valid_cons (o := data268_1) data268_1_cert.property (
    valid_cons (o := data268_2) data268_2_cert.property (
    valid_cons (o := data268_3) data268_3_cert.property (
    valid_cons (o := data268_4) data268_4_cert.property (
    valid_cons (o := data268_5) data268_5_cert.property (
    valid_cons (o := data268_6) data268_6_cert.property (
    valid_cons (o := data268_7) data268_7_cert.property (
    valid_cons (o := data268_8) data268_8_cert.property (
    valid_cons (o := data268_9) data268_9_cert.property (
    valid_cons (o := data268_10) data268_10_cert.property (
    valid_cons (o := data268_11) data268_11_cert.property (
    valid_cons (o := data268_12) data268_12_cert.property (
    valid_cons (o := data268_13) data268_13_cert.property (
    valid_cons (o := data268_14) data268_14_cert.property (
    valid_cons (o := data268_15) data268_15_cert.property (
    valid_cons (o := data268_16) data268_16_cert.property (
    valid_cons (o := data268_17) data268_17_cert.property (
    valid_cons (o := data268_18) data268_18_cert.property (
    valid_cons (o := data268_19) data268_19_cert.property (
    valid_cons (o := data268_20) data268_20_cert.property (
    valid_cons (o := data268_21) data268_21_cert.property (
    valid_cons (o := data268_22) data268_22_cert.property (
    valid_cons (o := data268_23) data268_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row268 : Covered 268 25 17325 :=
  col25 268 (by decide) runs268 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert268 (by decide +kernel)

private def data270_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data270_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data270_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data270_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 1850399609 2517008617680994742 v} :=
  ⟨1, certify 3698160658676859375 116600054547687166 1850399609 2517008617680994742 1 (by decide +kernel)⟩

private def data270_0 : Record := (3698160658676859375, 1, 8292850553, 2517008617680994742, 1)

private def data270_0_cert : {o : Record // Valid o} :=
  ⟨data270_0, finish data270_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_0_s0.property data270_0_s1.property) data270_0_s2.property) data270_0_s3.property) (by decide +kernel)⟩

private def data270_1_s0 : {v : ℕ // Piece 3698160658676859375 2007271622983801907 2147483648 3260604380928551117 v} :=
  ⟨1, certify 3698160658676859375 2007271622983801907 2147483648 3260604380928551117 1 (by decide +kernel)⟩

private def data270_1_s1 : {v : ℕ // Piece 3698160658676859375 3260604380928551117 2147483648 1372513738059442877 v} :=
  ⟨0, certify 3698160658676859375 3260604380928551117 2147483648 1372513738059442877 0 (by decide +kernel)⟩

private def data270_1_s2 : {v : ℕ // Piece 3698160658676859375 1372513738059442877 2147483648 120644379057850562 v} :=
  ⟨0, certify 3698160658676859375 1372513738059442877 2147483648 120644379057850562 0 (by decide +kernel)⟩

private def data270_1_s3 : {v : ℕ // Piece 3698160658676859375 120644379057850562 1850399609 1035042337906479244 v} :=
  ⟨1, certify 3698160658676859375 120644379057850562 1850399609 1035042337906479244 1 (by decide +kernel)⟩

private def data270_1 : Record := (3698160658676859375, 2007271622983801907, 8292850553, 1035042337906479244, 0)

private def data270_1_cert : {o : Record // Valid o} :=
  ⟨data270_1, finish data270_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_1_s0.property data270_1_s1.property) data270_1_s2.property) data270_1_s3.property) (by decide +kernel)⟩

private def data270_2_s0 : {v : ℕ // Piece 3698160658676859375 80284185245498174 2147483648 696000599542987394 v} :=
  ⟨1, certify 3698160658676859375 80284185245498174 2147483648 696000599542987394 1 (by decide +kernel)⟩

private def data270_2_s1 : {v : ℕ // Piece 3698160658676859375 696000599542987394 2147483648 3652150581184676339 v} :=
  ⟨1, certify 3698160658676859375 696000599542987394 2147483648 3652150581184676339 1 (by decide +kernel)⟩

private def data270_2_s2 : {v : ℕ // Piece 3698160658676859375 3652150581184676339 2147483648 600430358389828634 v} :=
  ⟨1, certify 3698160658676859375 3652150581184676339 2147483648 600430358389828634 1 (by decide +kernel)⟩

private def data270_2_s3 : {v : ℕ // Piece 3698160658676859375 600430358389828634 1850399609 2516675770148054233 v} :=
  ⟨0, certify 3698160658676859375 600430358389828634 1850399609 2516675770148054233 0 (by decide +kernel)⟩

private def data270_2 : Record := (3698160658676859375, 80284185245498174, 8292850553, 2516675770148054233, 1)

private def data270_2_cert : {o : Record // Valid o} :=
  ⟨data270_2, finish data270_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_2_s0.property data270_2_s1.property) data270_2_s2.property) data270_2_s3.property) (by decide +kernel)⟩

private def data270_3_s0 : {v : ℕ // Piece 3698160658676859375 574270766017843768 2147483648 2701540301922124183 v} :=
  ⟨1, certify 3698160658676859375 574270766017843768 2147483648 2701540301922124183 1 (by decide +kernel)⟩

private def data270_3_s1 : {v : ℕ // Piece 3698160658676859375 2701540301922124183 2147483648 3645389917765150798 v} :=
  ⟨0, certify 3698160658676859375 2701540301922124183 2147483648 3645389917765150798 0 (by decide +kernel)⟩

private def data270_3_s2 : {v : ℕ // Piece 3698160658676859375 3645389917765150798 2147483648 1040753137388306488 v} :=
  ⟨0, certify 3698160658676859375 3645389917765150798 2147483648 1040753137388306488 0 (by decide +kernel)⟩

private def data270_3_s3 : {v : ℕ // Piece 3698160658676859375 1040753137388306488 1850399609 2883824994559811606 v} :=
  ⟨1, certify 3698160658676859375 1040753137388306488 1850399609 2883824994559811606 1 (by decide +kernel)⟩

private def data270_3 : Record := (3698160658676859375, 574270766017843768, 8292850553, 2883824994559811606, 0)

private def data270_3_cert : {o : Record // Valid o} :=
  ⟨data270_3, finish data270_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_3_s0.property data270_3_s1.property) data270_3_s2.property) data270_3_s3.property) (by decide +kernel)⟩

private def data270_4_s0 : {v : ℕ // Piece 3698160658676859375 3130151828633687721 2147483648 79935431098535976 v} :=
  ⟨0, certify 3698160658676859375 3130151828633687721 2147483648 79935431098535976 0 (by decide +kernel)⟩

private def data270_4_s1 : {v : ℕ // Piece 3698160658676859375 79935431098535976 2147483648 887023000194174381 v} :=
  ⟨1, certify 3698160658676859375 79935431098535976 2147483648 887023000194174381 1 (by decide +kernel)⟩

private def data270_4_s2 : {v : ℕ // Piece 3698160658676859375 887023000194174381 2147483648 483031703469285561 v} :=
  ⟨0, certify 3698160658676859375 887023000194174381 2147483648 483031703469285561 0 (by decide +kernel)⟩

private def data270_4_s3 : {v : ℕ // Piece 3698160658676859375 483031703469285561 1850399609 1130629680230275482 v} :=
  ⟨0, certify 3698160658676859375 483031703469285561 1850399609 1130629680230275482 0 (by decide +kernel)⟩

private def data270_4 : Record := (3698160658676859375, 3130151828633687721, 8292850553, 1130629680230275482, 1)

private def data270_4_cert : {o : Record // Valid o} :=
  ⟨data270_4, finish data270_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_4_s0.property data270_4_s1.property) data270_4_s2.property) data270_4_s3.property) (by decide +kernel)⟩

private def data270_5_s0 : {v : ℕ // Piece 3698160658676859375 3618320629913288997 2147483648 3090447841899815907 v} :=
  ⟨1, certify 3698160658676859375 3618320629913288997 2147483648 3090447841899815907 1 (by decide +kernel)⟩

private def data270_5_s1 : {v : ℕ // Piece 3698160658676859375 3090447841899815907 2147483648 2883831569322641367 v} :=
  ⟨1, certify 3698160658676859375 3090447841899815907 2147483648 2883831569322641367 1 (by decide +kernel)⟩

private def data270_5_s2 : {v : ℕ // Piece 3698160658676859375 2883831569322641367 2147483648 1632003461515834377 v} :=
  ⟨1, certify 3698160658676859375 2883831569322641367 2147483648 1632003461515834377 1 (by decide +kernel)⟩

private def data270_5_s3 : {v : ℕ // Piece 3698160658676859375 1632003461515834377 1850399609 1975485750188797524 v} :=
  ⟨1, certify 3698160658676859375 1632003461515834377 1850399609 1975485750188797524 1 (by decide +kernel)⟩

private def data270_5 : Record := (3698160658676859375, 3618320629913288997, 8292850553, 1975485750188797524, 0)

private def data270_5_cert : {o : Record // Valid o} :=
  ⟨data270_5, finish data270_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_5_s0.property data270_5_s1.property) data270_5_s2.property) data270_5_s3.property) (by decide +kernel)⟩

private def data270_6_s0 : {v : ℕ // Piece 3698160658676859375 1259134084615992679 2147483648 1665966264894690799 v} :=
  ⟨1, certify 3698160658676859375 1259134084615992679 2147483648 1665966264894690799 1 (by decide +kernel)⟩

private def data270_6_s1 : {v : ℕ // Piece 3698160658676859375 1665966264894690799 2147483648 2505443173277583769 v} :=
  ⟨0, certify 3698160658676859375 1665966264894690799 2147483648 2505443173277583769 0 (by decide +kernel)⟩

private def data270_6_s2 : {v : ℕ // Piece 3698160658676859375 2505443173277583769 2147483648 1837093455968913964 v} :=
  ⟨0, certify 3698160658676859375 2505443173277583769 2147483648 1837093455968913964 0 (by decide +kernel)⟩

private def data270_6_s3 : {v : ℕ // Piece 3698160658676859375 1837093455968913964 1850399609 477115121644087568 v} :=
  ⟨1, certify 3698160658676859375 1837093455968913964 1850399609 477115121644087568 1 (by decide +kernel)⟩

private def data270_6 : Record := (3698160658676859375, 1259134084615992679, 8292850553, 477115121644087568, 0)

private def data270_6_cert : {o : Record // Valid o} :=
  ⟨data270_6, finish data270_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_6_s0.property data270_6_s1.property) data270_6_s2.property) data270_6_s3.property) (by decide +kernel)⟩

private def data270_7_s0 : {v : ℕ // Piece 3698160658676859375 173618279814843803 2147483648 1262152653713194643 v} :=
  ⟨1, certify 3698160658676859375 173618279814843803 2147483648 1262152653713194643 1 (by decide +kernel)⟩

private def data270_7_s1 : {v : ℕ // Piece 3698160658676859375 1262152653713194643 2147483648 2109540225205298183 v} :=
  ⟨1, certify 3698160658676859375 1262152653713194643 2147483648 2109540225205298183 1 (by decide +kernel)⟩

private def data270_7_s2 : {v : ℕ // Piece 3698160658676859375 2109540225205298183 2147483648 1592849672012810423 v} :=
  ⟨1, certify 3698160658676859375 2109540225205298183 2147483648 1592849672012810423 1 (by decide +kernel)⟩

private def data270_7_s3 : {v : ℕ // Piece 3698160658676859375 1592849672012810423 1850399609 1235325945584518201 v} :=
  ⟨1, certify 3698160658676859375 1592849672012810423 1850399609 1235325945584518201 1 (by decide +kernel)⟩

private def data270_7 : Record := (3698160658676859375, 173618279814843803, 8292850553, 1235325945584518201, 0)

private def data270_7_cert : {o : Record // Valid o} :=
  ⟨data270_7, finish data270_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_7_s0.property data270_7_s1.property) data270_7_s2.property) data270_7_s3.property) (by decide +kernel)⟩

private def data270_8_s0 : {v : ℕ // Piece 3698160658676859375 1886247729686649731 2147483648 896810382659668286 v} :=
  ⟨1, certify 3698160658676859375 1886247729686649731 2147483648 896810382659668286 1 (by decide +kernel)⟩

private def data270_8_s1 : {v : ℕ // Piece 3698160658676859375 896810382659668286 2147483648 265556813194510991 v} :=
  ⟨1, certify 3698160658676859375 896810382659668286 2147483648 265556813194510991 1 (by decide +kernel)⟩

private def data270_8_s2 : {v : ℕ // Piece 3698160658676859375 265556813194510991 2147483648 2154074742623771096 v} :=
  ⟨0, certify 3698160658676859375 265556813194510991 2147483648 2154074742623771096 0 (by decide +kernel)⟩

private def data270_8_s3 : {v : ℕ // Piece 3698160658676859375 2154074742623771096 1850399609 2001881407622886277 v} :=
  ⟨1, certify 3698160658676859375 2154074742623771096 1850399609 2001881407622886277 1 (by decide +kernel)⟩

private def data270_8 : Record := (3698160658676859375, 1886247729686649731, 8292850553, 2001881407622886277, 1)

private def data270_8_cert : {o : Record // Valid o} :=
  ⟨data270_8, finish data270_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_8_s0.property data270_8_s1.property) data270_8_s2.property) data270_8_s3.property) (by decide +kernel)⟩

private def data270_9_s0 : {v : ℕ // Piece 3698160658676859375 2223756145048594942 2147483648 1412833479997376452 v} :=
  ⟨0, certify 3698160658676859375 2223756145048594942 2147483648 1412833479997376452 0 (by decide +kernel)⟩

private def data270_9_s1 : {v : ℕ // Piece 3698160658676859375 1412833479997376452 2147483648 1731284185946866387 v} :=
  ⟨1, certify 3698160658676859375 1412833479997376452 2147483648 1731284185946866387 1 (by decide +kernel)⟩

private def data270_9_s2 : {v : ℕ // Piece 3698160658676859375 1731284185946866387 2147483648 1673827729752617497 v} :=
  ⟨0, certify 3698160658676859375 1731284185946866387 2147483648 1673827729752617497 0 (by decide +kernel)⟩

private def data270_9_s3 : {v : ℕ // Piece 3698160658676859375 1673827729752617497 1850399609 2348093019453029339 v} :=
  ⟨0, certify 3698160658676859375 1673827729752617497 1850399609 2348093019453029339 0 (by decide +kernel)⟩

private def data270_9 : Record := (3698160658676859375, 2223756145048594942, 8292850553, 2348093019453029339, 1)

private def data270_9_cert : {o : Record // Valid o} :=
  ⟨data270_9, finish data270_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_9_s0.property data270_9_s1.property) data270_9_s2.property) data270_9_s3.property) (by decide +kernel)⟩

private def data270_10_s0 : {v : ℕ // Piece 3698160658676859375 763490817459841794 2147483648 2470372809646375239 v} :=
  ⟨1, certify 3698160658676859375 763490817459841794 2147483648 2470372809646375239 1 (by decide +kernel)⟩

private def data270_10_s1 : {v : ℕ // Piece 3698160658676859375 2470372809646375239 2147483648 2836811256511410159 v} :=
  ⟨0, certify 3698160658676859375 2470372809646375239 2147483648 2836811256511410159 0 (by decide +kernel)⟩

private def data270_10_s2 : {v : ℕ // Piece 3698160658676859375 2836811256511410159 2147483648 89969290229106429 v} :=
  ⟨0, certify 3698160658676859375 2836811256511410159 2147483648 89969290229106429 0 (by decide +kernel)⟩

private def data270_10_s3 : {v : ℕ // Piece 3698160658676859375 89969290229106429 1850399609 1583893278974362773 v} :=
  ⟨1, certify 3698160658676859375 89969290229106429 1850399609 1583893278974362773 1 (by decide +kernel)⟩

private def data270_10 : Record := (3698160658676859375, 763490817459841794, 8292850553, 1583893278974362773, 0)

private def data270_10_cert : {o : Record // Valid o} :=
  ⟨data270_10, finish data270_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_10_s0.property data270_10_s1.property) data270_10_s2.property) data270_10_s3.property) (by decide +kernel)⟩

private def data270_11_s0 : {v : ℕ // Piece 3698160658676859375 1122019381017683733 2147483648 1820687328488015598 v} :=
  ⟨0, certify 3698160658676859375 1122019381017683733 2147483648 1820687328488015598 0 (by decide +kernel)⟩

private def data270_11_s1 : {v : ℕ // Piece 3698160658676859375 1820687328488015598 2147483648 3650031046595837163 v} :=
  ⟨0, certify 3698160658676859375 1820687328488015598 2147483648 3650031046595837163 0 (by decide +kernel)⟩

private def data270_11_s2 : {v : ℕ // Piece 3698160658676859375 3650031046595837163 2147483648 1939021657912648803 v} :=
  ⟨0, certify 3698160658676859375 3650031046595837163 2147483648 1939021657912648803 0 (by decide +kernel)⟩

private def data270_11_s3 : {v : ℕ // Piece 3698160658676859375 1939021657912648803 1850399609 1570302225831853761 v} :=
  ⟨1, certify 3698160658676859375 1939021657912648803 1850399609 1570302225831853761 1 (by decide +kernel)⟩

private def data270_11 : Record := (3698160658676859375, 1122019381017683733, 8292850553, 1570302225831853761, 1)

private def data270_11_cert : {o : Record // Valid o} :=
  ⟨data270_11, finish data270_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_11_s0.property data270_11_s1.property) data270_11_s2.property) data270_11_s3.property) (by decide +kernel)⟩

private def data270_12_s0 : {v : ℕ // Piece 3698160658676859375 2508148299001224346 2147483648 1934413103985655726 v} :=
  ⟨0, certify 3698160658676859375 2508148299001224346 2147483648 1934413103985655726 0 (by decide +kernel)⟩

private def data270_12_s1 : {v : ℕ // Piece 3698160658676859375 1934413103985655726 2147483648 811778782369949131 v} :=
  ⟨1, certify 3698160658676859375 1934413103985655726 2147483648 811778782369949131 1 (by decide +kernel)⟩

private def data270_12_s2 : {v : ℕ // Piece 3698160658676859375 811778782369949131 2147483648 3419261982038849686 v} :=
  ⟨1, certify 3698160658676859375 811778782369949131 2147483648 3419261982038849686 1 (by decide +kernel)⟩

private def data270_12_s3 : {v : ℕ // Piece 3698160658676859375 3419261982038849686 1850399609 1589067403779544982 v} :=
  ⟨1, certify 3698160658676859375 3419261982038849686 1850399609 1589067403779544982 1 (by decide +kernel)⟩

private def data270_12 : Record := (3698160658676859375, 2508148299001224346, 8292850553, 1589067403779544982, 1)

private def data270_12_cert : {o : Record // Valid o} :=
  ⟨data270_12, finish data270_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_12_s0.property data270_12_s1.property) data270_12_s2.property) data270_12_s3.property) (by decide +kernel)⟩

private def data270_13_s0 : {v : ℕ // Piece 3698160658676859375 777534031674276872 2147483648 489181523788393157 v} :=
  ⟨1, certify 3698160658676859375 777534031674276872 2147483648 489181523788393157 1 (by decide +kernel)⟩

private def data270_13_s1 : {v : ℕ // Piece 3698160658676859375 489181523788393157 2147483648 943358376245504867 v} :=
  ⟨0, certify 3698160658676859375 489181523788393157 2147483648 943358376245504867 0 (by decide +kernel)⟩

private def data270_13_s2 : {v : ℕ // Piece 3698160658676859375 943358376245504867 2147483648 383115464210884127 v} :=
  ⟨1, certify 3698160658676859375 943358376245504867 2147483648 383115464210884127 1 (by decide +kernel)⟩

private def data270_13_s3 : {v : ℕ // Piece 3698160658676859375 383115464210884127 1850399609 677172967615066399 v} :=
  ⟨1, certify 3698160658676859375 383115464210884127 1850399609 677172967615066399 1 (by decide +kernel)⟩

private def data270_13 : Record := (3698160658676859375, 777534031674276872, 8292850553, 677172967615066399, 1)

private def data270_13_cert : {o : Record // Valid o} :=
  ⟨data270_13, finish data270_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_13_s0.property data270_13_s1.property) data270_13_s2.property) data270_13_s3.property) (by decide +kernel)⟩

private def data270_14_s0 : {v : ℕ // Piece 3698160658676859375 2461065137665700054 2147483648 362745843386166299 v} :=
  ⟨0, certify 3698160658676859375 2461065137665700054 2147483648 362745843386166299 0 (by decide +kernel)⟩

private def data270_14_s1 : {v : ℕ // Piece 3698160658676859375 362745843386166299 2147483648 3268656779766933644 v} :=
  ⟨0, certify 3698160658676859375 362745843386166299 2147483648 3268656779766933644 0 (by decide +kernel)⟩

private def data270_14_s2 : {v : ℕ // Piece 3698160658676859375 3268656779766933644 2147483648 3159327688668228839 v} :=
  ⟨1, certify 3698160658676859375 3268656779766933644 2147483648 3159327688668228839 1 (by decide +kernel)⟩

private def data270_14_s3 : {v : ℕ // Piece 3698160658676859375 3159327688668228839 1850399609 941707784295725443 v} :=
  ⟨0, certify 3698160658676859375 3159327688668228839 1850399609 941707784295725443 0 (by decide +kernel)⟩

private def data270_14 : Record := (3698160658676859375, 2461065137665700054, 8292850553, 941707784295725443, 1)

private def data270_14_cert : {o : Record // Valid o} :=
  ⟨data270_14, finish data270_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_14_s0.property data270_14_s1.property) data270_14_s2.property) data270_14_s3.property) (by decide +kernel)⟩

private def data270_15_s0 : {v : ℕ // Piece 3698160658676859375 3234534085359556678 2147483648 705691407649731268 v} :=
  ⟨1, certify 3698160658676859375 3234534085359556678 2147483648 705691407649731268 1 (by decide +kernel)⟩

private def data270_15_s1 : {v : ℕ // Piece 3698160658676859375 705691407649731268 2147483648 104194851426949183 v} :=
  ⟨0, certify 3698160658676859375 705691407649731268 2147483648 104194851426949183 0 (by decide +kernel)⟩

private def data270_15_s2 : {v : ℕ // Piece 3698160658676859375 104194851426949183 2147483648 3027132892465178923 v} :=
  ⟨1, certify 3698160658676859375 104194851426949183 2147483648 3027132892465178923 1 (by decide +kernel)⟩

private def data270_15_s3 : {v : ℕ // Piece 3698160658676859375 3027132892465178923 1850399609 612731757968924576 v} :=
  ⟨0, certify 3698160658676859375 3027132892465178923 1850399609 612731757968924576 0 (by decide +kernel)⟩

private def data270_15 : Record := (3698160658676859375, 3234534085359556678, 8292850553, 612731757968924576, 0)

private def data270_15_cert : {o : Record // Valid o} :=
  ⟨data270_15, finish data270_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_15_s0.property data270_15_s1.property) data270_15_s2.property) data270_15_s3.property) (by decide +kernel)⟩

private def data270_16_s0 : {v : ℕ // Piece 3698160658676859375 2863971654237121851 2147483648 3158434108558805256 v} :=
  ⟨0, certify 3698160658676859375 2863971654237121851 2147483648 3158434108558805256 0 (by decide +kernel)⟩

private def data270_16_s1 : {v : ℕ // Piece 3698160658676859375 3158434108558805256 2147483648 2010978867525780186 v} :=
  ⟨1, certify 3698160658676859375 3158434108558805256 2147483648 2010978867525780186 1 (by decide +kernel)⟩

private def data270_16_s2 : {v : ℕ // Piece 3698160658676859375 2010978867525780186 2147483648 621109117140833016 v} :=
  ⟨0, certify 3698160658676859375 2010978867525780186 2147483648 621109117140833016 0 (by decide +kernel)⟩

private def data270_16_s3 : {v : ℕ // Piece 3698160658676859375 621109117140833016 1850399609 1413301250894338692 v} :=
  ⟨1, certify 3698160658676859375 621109117140833016 1850399609 1413301250894338692 1 (by decide +kernel)⟩

private def data270_16 : Record := (3698160658676859375, 2863971654237121851, 8292850553, 1413301250894338692, 0)

private def data270_16_cert : {o : Record // Valid o} :=
  ⟨data270_16, finish data270_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_16_s0.property data270_16_s1.property) data270_16_s2.property) data270_16_s3.property) (by decide +kernel)⟩

private def data270_17_s0 : {v : ℕ // Piece 3698160658676859375 2914038922223265282 2147483648 621482393799196992 v} :=
  ⟨0, certify 3698160658676859375 2914038922223265282 2147483648 621482393799196992 0 (by decide +kernel)⟩

private def data270_17_s1 : {v : ℕ // Piece 3698160658676859375 621482393799196992 2147483648 869925174922324377 v} :=
  ⟨0, certify 3698160658676859375 621482393799196992 2147483648 869925174922324377 0 (by decide +kernel)⟩

private def data270_17_s2 : {v : ℕ // Piece 3698160658676859375 869925174922324377 2147483648 3570681794639723937 v} :=
  ⟨1, certify 3698160658676859375 869925174922324377 2147483648 3570681794639723937 1 (by decide +kernel)⟩

private def data270_17_s3 : {v : ℕ // Piece 3698160658676859375 3570681794639723937 1850399609 2421171952856381619 v} :=
  ⟨1, certify 3698160658676859375 3570681794639723937 1850399609 2421171952856381619 1 (by decide +kernel)⟩

private def data270_17 : Record := (3698160658676859375, 2914038922223265282, 8292850553, 2421171952856381619, 0)

private def data270_17_cert : {o : Record // Valid o} :=
  ⟨data270_17, finish data270_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_17_s0.property data270_17_s1.property) data270_17_s2.property) data270_17_s3.property) (by decide +kernel)⟩

private def data270_18_s0 : {v : ℕ // Piece 3698160658676859375 3234577935902992299 2147483648 1553730242120633394 v} :=
  ⟨1, certify 3698160658676859375 3234577935902992299 2147483648 1553730242120633394 1 (by decide +kernel)⟩

private def data270_18_s1 : {v : ℕ // Piece 3698160658676859375 1553730242120633394 2147483648 760512672966561714 v} :=
  ⟨0, certify 3698160658676859375 1553730242120633394 2147483648 760512672966561714 0 (by decide +kernel)⟩

private def data270_18_s2 : {v : ℕ // Piece 3698160658676859375 760512672966561714 2147483648 291811484686587759 v} :=
  ⟨1, certify 3698160658676859375 760512672966561714 2147483648 291811484686587759 1 (by decide +kernel)⟩

private def data270_18_s3 : {v : ℕ // Piece 3698160658676859375 291811484686587759 1850399609 1784490269474054358 v} :=
  ⟨0, certify 3698160658676859375 291811484686587759 1850399609 1784490269474054358 0 (by decide +kernel)⟩

private def data270_18 : Record := (3698160658676859375, 3234577935902992299, 8292850553, 1784490269474054358, 0)

private def data270_18_cert : {o : Record // Valid o} :=
  ⟨data270_18, finish data270_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_18_s0.property data270_18_s1.property) data270_18_s2.property) data270_18_s3.property) (by decide +kernel)⟩

private def data270_19_s0 : {v : ℕ // Piece 3698160658676859375 2329548932994990768 2147483648 839338686456728058 v} :=
  ⟨1, certify 3698160658676859375 2329548932994990768 2147483648 839338686456728058 1 (by decide +kernel)⟩

private def data270_19_s1 : {v : ℕ // Piece 3698160658676859375 839338686456728058 2147483648 1292825855455730298 v} :=
  ⟨0, certify 3698160658676859375 839338686456728058 2147483648 1292825855455730298 0 (by decide +kernel)⟩

private def data270_19_s2 : {v : ℕ // Piece 3698160658676859375 1292825855455730298 2147483648 2987042372353989738 v} :=
  ⟨0, certify 3698160658676859375 1292825855455730298 2147483648 2987042372353989738 0 (by decide +kernel)⟩

private def data270_19_s3 : {v : ℕ // Piece 3698160658676859375 2987042372353989738 1850399609 1231065829140416856 v} :=
  ⟨1, certify 3698160658676859375 2987042372353989738 1850399609 1231065829140416856 1 (by decide +kernel)⟩

private def data270_19 : Record := (3698160658676859375, 2329548932994990768, 8292850553, 1231065829140416856, 0)

private def data270_19_cert : {o : Record // Valid o} :=
  ⟨data270_19, finish data270_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_19_s0.property data270_19_s1.property) data270_19_s2.property) data270_19_s3.property) (by decide +kernel)⟩

private def data270_20_s0 : {v : ℕ // Piece 3698160658676859375 2309288462473934475 2147483648 1346161838135396850 v} :=
  ⟨0, certify 3698160658676859375 2309288462473934475 2147483648 1346161838135396850 0 (by decide +kernel)⟩

private def data270_20_s1 : {v : ℕ // Piece 3698160658676859375 1346161838135396850 2147483648 1958214874618589850 v} :=
  ⟨0, certify 3698160658676859375 1346161838135396850 2147483648 1958214874618589850 0 (by decide +kernel)⟩

private def data270_20_s2 : {v : ℕ // Piece 3698160658676859375 1958214874618589850 2147483648 3391717027103869725 v} :=
  ⟨1, certify 3698160658676859375 1958214874618589850 2147483648 3391717027103869725 1 (by decide +kernel)⟩

private def data270_20_s3 : {v : ℕ // Piece 3698160658676859375 3391717027103869725 1850399609 628763007410280450 v} :=
  ⟨0, certify 3698160658676859375 3391717027103869725 1850399609 628763007410280450 0 (by decide +kernel)⟩

private def data270_20 : Record := (3698160658676859375, 2309288462473934475, 8292850553, 628763007410280450, 1)

private def data270_20_cert : {o : Record // Valid o} :=
  ⟨data270_20, finish data270_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_20_s0.property data270_20_s1.property) data270_20_s2.property) data270_20_s3.property) (by decide +kernel)⟩

private def data270_21_s0 : {v : ℕ // Piece 3698160658676859375 1873748079928911375 2147483648 3098197330159971375 v} :=
  ⟨1, certify 3698160658676859375 1873748079928911375 2147483648 3098197330159971375 1 (by decide +kernel)⟩

private def data270_21_s1 : {v : ℕ // Piece 3698160658676859375 3098197330159971375 2147483648 497544533747706375 v} :=
  ⟨0, certify 3698160658676859375 3098197330159971375 2147483648 497544533747706375 0 (by decide +kernel)⟩

private def data270_21_s2 : {v : ℕ // Piece 3698160658676859375 497544533747706375 2147483648 1267845482790038250 v} :=
  ⟨1, certify 3698160658676859375 497544533747706375 2147483648 1267845482790038250 1 (by decide +kernel)⟩

private def data270_21_s3 : {v : ℕ // Piece 3698160658676859375 1267845482790038250 1850399609 2576791034942662125 v} :=
  ⟨1, certify 3698160658676859375 1267845482790038250 1850399609 2576791034942662125 1 (by decide +kernel)⟩

private def data270_21 : Record := (3698160658676859375, 1873748079928911375, 8292850553, 2576791034942662125, 1)

private def data270_21_cert : {o : Record // Valid o} :=
  ⟨data270_21, finish data270_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_21_s0.property data270_21_s1.property) data270_21_s2.property) data270_21_s3.property) (by decide +kernel)⟩

private def data270_22_s0 : {v : ℕ // Piece 3698160658676859375 2589127613181388125 2147483648 2546895722064828750 v} :=
  ⟨1, certify 3698160658676859375 2589127613181388125 2147483648 2546895722064828750 1 (by decide +kernel)⟩

private def data270_22_s1 : {v : ℕ // Piece 3698160658676859375 2546895722064828750 2147483648 536646207264378750 v} :=
  ⟨1, certify 3698160658676859375 2546895722064828750 2147483648 536646207264378750 1 (by decide +kernel)⟩

private def data270_22_s2 : {v : ℕ // Piece 3698160658676859375 536646207264378750 2147483648 1878114490495897500 v} :=
  ⟨0, certify 3698160658676859375 536646207264378750 2147483648 1878114490495897500 0 (by decide +kernel)⟩

private def data270_22_s3 : {v : ℕ // Piece 3698160658676859375 1878114490495897500 1850399609 1682138752218973125 v} :=
  ⟨0, certify 3698160658676859375 1878114490495897500 1850399609 1682138752218973125 0 (by decide +kernel)⟩

private def data270_22 : Record := (3698160658676859375, 2589127613181388125, 8292850553, 1682138752218973125, 0)

private def data270_22_cert : {o : Record // Valid o} :=
  ⟨data270_22, finish data270_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_22_s0.property data270_22_s1.property) data270_22_s2.property) data270_22_s3.property) (by decide +kernel)⟩

private def data270_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data270_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data270_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data270_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 1850399609 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 3402307805982710625 1850399609 147926426347074375 1 (by decide +kernel)⟩

private def data270_23 : Record := (3698160658676859375, 443779279041223125, 8292850553, 147926426347074375, 0)

private def data270_23_cert : {o : Record // Valid o} :=
  ⟨data270_23, finish data270_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data270_23_s0.property data270_23_s1.property) data270_23_s2.property) data270_23_s3.property) (by decide +kernel)⟩


private def runs270 : List Record := [data270_0, data270_1, data270_2, data270_3, data270_4, data270_5, data270_6, data270_7, data270_8, data270_9, data270_10, data270_11, data270_12, data270_13, data270_14, data270_15, data270_16, data270_17, data270_18, data270_19, data270_20, data270_21, data270_22, data270_23]

private lemma cert270 : ∀ o ∈ runs270, Valid o :=
  valid_cons (o := data270_0) data270_0_cert.property (
    valid_cons (o := data270_1) data270_1_cert.property (
    valid_cons (o := data270_2) data270_2_cert.property (
    valid_cons (o := data270_3) data270_3_cert.property (
    valid_cons (o := data270_4) data270_4_cert.property (
    valid_cons (o := data270_5) data270_5_cert.property (
    valid_cons (o := data270_6) data270_6_cert.property (
    valid_cons (o := data270_7) data270_7_cert.property (
    valid_cons (o := data270_8) data270_8_cert.property (
    valid_cons (o := data270_9) data270_9_cert.property (
    valid_cons (o := data270_10) data270_10_cert.property (
    valid_cons (o := data270_11) data270_11_cert.property (
    valid_cons (o := data270_12) data270_12_cert.property (
    valid_cons (o := data270_13) data270_13_cert.property (
    valid_cons (o := data270_14) data270_14_cert.property (
    valid_cons (o := data270_15) data270_15_cert.property (
    valid_cons (o := data270_16) data270_16_cert.property (
    valid_cons (o := data270_17) data270_17_cert.property (
    valid_cons (o := data270_18) data270_18_cert.property (
    valid_cons (o := data270_19) data270_19_cert.property (
    valid_cons (o := data270_20) data270_20_cert.property (
    valid_cons (o := data270_21) data270_21_cert.property (
    valid_cons (o := data270_22) data270_22_cert.property (
    valid_cons (o := data270_23) data270_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row270 : Covered 270 25 17325 :=
  col25 270 (by decide) runs270 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert270 (by decide +kernel)

private def data278_0_s0 : {v : ℕ // Piece 9086380738369043484375 1 2147483648 7076584807945133256031 v} :=
  ⟨0, certify 9086380738369043484375 1 2147483648 7076584807945133256031 0 (by decide +kernel)⟩

private def data278_0_s1 : {v : ℕ // Piece 9086380738369043484375 7076584807945133256031 2147483648 6565137312502526247961 v} :=
  ⟨1, certify 9086380738369043484375 7076584807945133256031 2147483648 6565137312502526247961 1 (by decide +kernel)⟩

private def data278_0_s2 : {v : ℕ // Piece 9086380738369043484375 6565137312502526247961 2147483648 7618327556928877999666 v} :=
  ⟨0, certify 9086380738369043484375 6565137312502526247961 2147483648 7618327556928877999666 0 (by decide +kernel)⟩

private def data278_0_s3 : {v : ℕ // Piece 9086380738369043484375 7618327556928877999666 2095343609 3751308690902722887242 v} :=
  ⟨1, certify 9086380738369043484375 7618327556928877999666 2095343609 3751308690902722887242 1 (by decide +kernel)⟩

private def data278_0 : Record := (9086380738369043484375, 1, 8537794553, 3751308690902722887242, 0)

private def data278_0_cert : {o : Record // Valid o} :=
  ⟨data278_0, finish data278_0 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_0_s0.property data278_0_s1.property) data278_0_s2.property) data278_0_s3.property) (by decide +kernel)⟩

private def data278_1_s0 : {v : ℕ // Piece 9086380738369043484375 5283325501205199247454 2147483648 8423987028342547348199 v} :=
  ⟨0, certify 9086380738369043484375 5283325501205199247454 2147483648 8423987028342547348199 0 (by decide +kernel)⟩

private def data278_1_s1 : {v : ℕ // Piece 9086380738369043484375 8423987028342547348199 2147483648 2291107547955961456919 v} :=
  ⟨0, certify 9086380738369043484375 8423987028342547348199 2147483648 2291107547955961456919 0 (by decide +kernel)⟩

private def data278_1_s2 : {v : ℕ // Piece 9086380738369043484375 2291107547955961456919 2147483648 8145604413302880756614 v} :=
  ⟨1, certify 9086380738369043484375 2291107547955961456919 2147483648 8145604413302880756614 1 (by decide +kernel)⟩

private def data278_1_s3 : {v : ℕ // Piece 9086380738369043484375 8145604413302880756614 2095343609 1014740533010196409993 v} :=
  ⟨1, certify 9086380738369043484375 8145604413302880756614 2095343609 1014740533010196409993 1 (by decide +kernel)⟩

private def data278_1 : Record := (9086380738369043484375, 5283325501205199247454, 8537794553, 1014740533010196409993, 0)

private def data278_1_cert : {o : Record // Valid o} :=
  ⟨data278_1, finish data278_1 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_1_s0.property data278_1_s1.property) data278_1_s2.property) data278_1_s3.property) (by decide +kernel)⟩

private def data278_2_s0 : {v : ℕ // Piece 9086380738369043484375 7165490995868420447080 2147483648 3278506303288452589480 v} :=
  ⟨1, certify 9086380738369043484375 7165490995868420447080 2147483648 3278506303288452589480 1 (by decide +kernel)⟩

private def data278_2_s1 : {v : ℕ // Piece 9086380738369043484375 3278506303288452589480 2147483648 6364248862377909903880 v} :=
  ⟨0, certify 9086380738369043484375 3278506303288452589480 2147483648 6364248862377909903880 0 (by decide +kernel)⟩

private def data278_2_s2 : {v : ℕ // Piece 9086380738369043484375 6364248862377909903880 2147483648 8037039196547357269030 v} :=
  ⟨1, certify 9086380738369043484375 6364248862377909903880 2147483648 8037039196547357269030 1 (by decide +kernel)⟩

private def data278_2_s3 : {v : ℕ // Piece 9086380738369043484375 8037039196547357269030 2095343609 3110741411787739403360 v} :=
  ⟨1, certify 9086380738369043484375 8037039196547357269030 2095343609 3110741411787739403360 1 (by decide +kernel)⟩

private def data278_2 : Record := (9086380738369043484375, 7165490995868420447080, 8537794553, 3110741411787739403360, 1)

private def data278_2_cert : {o : Record // Valid o} :=
  ⟨data278_2, finish data278_2 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_2_s0.property data278_2_s1.property) data278_2_s2.property) data278_2_s3.property) (by decide +kernel)⟩

private def data278_3_s0 : {v : ℕ // Piece 9086380738369043484375 6699452027801008037885 2147483648 8901760956562628984435 v} :=
  ⟨1, certify 9086380738369043484375 6699452027801008037885 2147483648 8901760956562628984435 1 (by decide +kernel)⟩

private def data278_3_s1 : {v : ℕ // Piece 9086380738369043484375 8901760956562628984435 2147483648 2733973150232572752485 v} :=
  ⟨0, certify 9086380738369043484375 8901760956562628984435 2147483648 2733973150232572752485 0 (by decide +kernel)⟩

private def data278_3_s2 : {v : ℕ // Piece 9086380738369043484375 2733973150232572752485 2147483648 7814512337645418799535 v} :=
  ⟨1, certify 9086380738369043484375 2733973150232572752485 2147483648 7814512337645418799535 1 (by decide +kernel)⟩

private def data278_3_s3 : {v : ℕ // Piece 9086380738369043484375 7814512337645418799535 2095343609 8663001817587120506920 v} :=
  ⟨0, certify 9086380738369043484375 7814512337645418799535 2095343609 8663001817587120506920 0 (by decide +kernel)⟩

private def data278_3 : Record := (9086380738369043484375, 6699452027801008037885, 8537794553, 8663001817587120506920, 0)

private def data278_3_cert : {o : Record // Valid o} :=
  ⟨data278_3, finish data278_3 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_3_s0.property data278_3_s1.property) data278_3_s2.property) data278_3_s3.property) (by decide +kernel)⟩

private def data278_4_s0 : {v : ℕ // Piece 9086380738369043484375 80728788699712105915 2147483648 4059621847228012148365 v} :=
  ⟨0, certify 9086380738369043484375 80728788699712105915 2147483648 4059621847228012148365 0 (by decide +kernel)⟩

private def data278_4_s1 : {v : ℕ // Piece 9086380738369043484375 4059621847228012148365 2147483648 157635172342632804940 v} :=
  ⟨1, certify 9086380738369043484375 4059621847228012148365 2147483648 157635172342632804940 1 (by decide +kernel)⟩

private def data278_4_s2 : {v : ℕ // Piece 9086380738369043484375 157635172342632804940 2147483648 6627072017892515515015 v} :=
  ⟨1, certify 9086380738369043484375 157635172342632804940 2147483648 6627072017892515515015 1 (by decide +kernel)⟩

private def data278_4_s3 : {v : ℕ // Piece 9086380738369043484375 6627072017892515515015 2095343609 7999585984321565892680 v} :=
  ⟨0, certify 9086380738369043484375 6627072017892515515015 2095343609 7999585984321565892680 0 (by decide +kernel)⟩

private def data278_4 : Record := (9086380738369043484375, 80728788699712105915, 8537794553, 7999585984321565892680, 0)

private def data278_4_cert : {o : Record // Valid o} :=
  ⟨data278_4, finish data278_4 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_4_s0.property data278_4_s1.property) data278_4_s2.property) data278_4_s3.property) (by decide +kernel)⟩

private def data278_5_s0 : {v : ℕ // Piece 9086380738369043484375 7993103001169910019545 2147483648 5958811687845493891520 v} :=
  ⟨1, certify 9086380738369043484375 7993103001169910019545 2147483648 5958811687845493891520 1 (by decide +kernel)⟩

private def data278_5_s1 : {v : ℕ // Piece 9086380738369043484375 5958811687845493891520 2147483648 7080329627867883022745 v} :=
  ⟨1, certify 9086380738369043484375 5958811687845493891520 2147483648 7080329627867883022745 1 (by decide +kernel)⟩

private def data278_5_s2 : {v : ℕ // Piece 9086380738369043484375 7080329627867883022745 2147483648 781345279791642159470 v} :=
  ⟨1, certify 9086380738369043484375 7080329627867883022745 2147483648 781345279791642159470 1 (by decide +kernel)⟩

private def data278_5_s3 : {v : ℕ // Piece 9086380738369043484375 781345279791642159470 2095343609 2232777128704151519890 v} :=
  ⟨0, certify 9086380738369043484375 781345279791642159470 2095343609 2232777128704151519890 0 (by decide +kernel)⟩

private def data278_5 : Record := (9086380738369043484375, 7993103001169910019545, 8537794553, 2232777128704151519890, 1)

private def data278_5_cert : {o : Record // Valid o} :=
  ⟨data278_5, finish data278_5 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_5_s0.property data278_5_s1.property) data278_5_s2.property) data278_5_s3.property) (by decide +kernel)⟩

private def data278_6_s0 : {v : ℕ // Piece 9086380738369043484375 6022160559397950166105 2147483648 1565244372863389888630 v} :=
  ⟨0, certify 9086380738369043484375 6022160559397950166105 2147483648 1565244372863389888630 0 (by decide +kernel)⟩

private def data278_6_s1 : {v : ℕ // Piece 9086380738369043484375 1565244372863389888630 2147483648 1444194367803708405655 v} :=
  ⟨1, certify 9086380738369043484375 1565244372863389888630 2147483648 1444194367803708405655 1 (by decide +kernel)⟩

private def data278_6_s2 : {v : ℕ // Piece 9086380738369043484375 1444194367803708405655 2147483648 1442289320118588567805 v} :=
  ⟨1, certify 9086380738369043484375 1444194367803708405655 2147483648 1442289320118588567805 1 (by decide +kernel)⟩

private def data278_6_s3 : {v : ℕ // Piece 9086380738369043484375 1442289320118588567805 2095343609 73449522792958613660 v} :=
  ⟨0, certify 9086380738369043484375 1442289320118588567805 2095343609 73449522792958613660 0 (by decide +kernel)⟩

private def data278_6 : Record := (9086380738369043484375, 6022160559397950166105, 8537794553, 73449522792958613660, 0)

private def data278_6_cert : {o : Record // Valid o} :=
  ⟨data278_6, finish data278_6 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_6_s0.property data278_6_s1.property) data278_6_s2.property) data278_6_s3.property) (by decide +kernel)⟩

private def data278_7_s0 : {v : ℕ // Piece 9086380738369043484375 2848868711431483455710 2147483648 8506998687724150527635 v} :=
  ⟨0, certify 9086380738369043484375 2848868711431483455710 2147483648 8506998687724150527635 0 (by decide +kernel)⟩

private def data278_7_s1 : {v : ℕ // Piece 9086380738369043484375 8506998687724150527635 2147483648 1783030666633876947935 v} :=
  ⟨0, certify 9086380738369043484375 8506998687724150527635 2147483648 1783030666633876947935 0 (by decide +kernel)⟩

private def data278_7_s2 : {v : ℕ // Piece 9086380738369043484375 1783030666633876947935 2147483648 8851951665191289792860 v} :=
  ⟨1, certify 9086380738369043484375 1783030666633876947935 2147483648 8851951665191289792860 1 (by decide +kernel)⟩

private def data278_7_s3 : {v : ℕ // Piece 9086380738369043484375 8851951665191289792860 2095343609 1659175900262823661195 v} :=
  ⟨0, certify 9086380738369043484375 8851951665191289792860 2095343609 1659175900262823661195 0 (by decide +kernel)⟩

private def data278_7 : Record := (9086380738369043484375, 2848868711431483455710, 8537794553, 1659175900262823661195, 1)

private def data278_7_cert : {o : Record // Valid o} :=
  ⟨data278_7, finish data278_7 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_7_s0.property data278_7_s1.property) data278_7_s2.property) data278_7_s3.property) (by decide +kernel)⟩

private def data278_8_s0 : {v : ℕ // Piece 9086380738369043484375 4966582651077576894205 2147483648 3589432211403042403480 v} :=
  ⟨0, certify 9086380738369043484375 4966582651077576894205 2147483648 3589432211403042403480 0 (by decide +kernel)⟩

private def data278_8_s1 : {v : ℕ // Piece 9086380738369043484375 3589432211403042403480 2147483648 2733450348019098247255 v} :=
  ⟨0, certify 9086380738369043484375 3589432211403042403480 2147483648 2733450348019098247255 0 (by decide +kernel)⟩

private def data278_8_s2 : {v : ℕ // Piece 9086380738369043484375 2733450348019098247255 2147483648 6696457659330779632405 v} :=
  ⟨1, certify 9086380738369043484375 2733450348019098247255 2147483648 6696457659330779632405 1 (by decide +kernel)⟩

private def data278_8_s3 : {v : ℕ // Piece 9086380738369043484375 6696457659330779632405 2095343609 6750744218734262107610 v} :=
  ⟨0, certify 9086380738369043484375 6696457659330779632405 2095343609 6750744218734262107610 0 (by decide +kernel)⟩

private def data278_8 : Record := (9086380738369043484375, 4966582651077576894205, 8537794553, 6750744218734262107610, 1)

private def data278_8_cert : {o : Record // Valid o} :=
  ⟨data278_8, finish data278_8 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_8_s0.property data278_8_s1.property) data278_8_s2.property) data278_8_s3.property) (by decide +kernel)⟩

private def data278_9_s0 : {v : ℕ // Piece 9086380738369043484375 9020380945078273540655 2147483648 6643543095635076596555 v} :=
  ⟨1, certify 9086380738369043484375 9020380945078273540655 2147483648 6643543095635076596555 1 (by decide +kernel)⟩

private def data278_9_s1 : {v : ℕ // Piece 9086380738369043484375 6643543095635076596555 2147483648 3432621631594756666955 v} :=
  ⟨0, certify 9086380738369043484375 6643543095635076596555 2147483648 3432621631594756666955 0 (by decide +kernel)⟩

private def data278_9_s2 : {v : ℕ // Piece 9086380738369043484375 3432621631594756666955 2147483648 8424522461035765952480 v} :=
  ⟨0, certify 9086380738369043484375 3432621631594756666955 2147483648 8424522461035765952480 0 (by decide +kernel)⟩

private def data278_9_s3 : {v : ℕ // Piece 9086380738369043484375 8424522461035765952480 2095343609 7462697921206395167260 v} :=
  ⟨1, certify 9086380738369043484375 8424522461035765952480 2095343609 7462697921206395167260 1 (by decide +kernel)⟩

private def data278_9 : Record := (9086380738369043484375, 9020380945078273540655, 8537794553, 7462697921206395167260, 0)

private def data278_9_cert : {o : Record // Valid o} :=
  ⟨data278_9, finish data278_9 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_9_s0.property data278_9_s1.property) data278_9_s2.property) data278_9_s3.property) (by decide +kernel)⟩

private def data278_10_s0 : {v : ℕ // Piece 9086380738369043484375 4151333572664914069030 2147483648 6091615567689783882430 v} :=
  ⟨1, certify 9086380738369043484375 4151333572664914069030 2147483648 6091615567689783882430 1 (by decide +kernel)⟩

private def data278_10_s1 : {v : ℕ // Piece 9086380738369043484375 6091615567689783882430 2147483648 2255090171005104732205 v} :=
  ⟨1, certify 9086380738369043484375 6091615567689783882430 2147483648 2255090171005104732205 1 (by decide +kernel)⟩

private def data278_10_s2 : {v : ℕ // Piece 9086380738369043484375 2255090171005104732205 2147483648 7924083442526659803355 v} :=
  ⟨0, certify 9086380738369043484375 2255090171005104732205 2147483648 7924083442526659803355 0 (by decide +kernel)⟩

private def data278_10_s3 : {v : ℕ // Piece 9086380738369043484375 7924083442526659803355 2095343609 1106901766305230752760 v} :=
  ⟨0, certify 9086380738369043484375 7924083442526659803355 2095343609 1106901766305230752760 0 (by decide +kernel)⟩

private def data278_10 : Record := (9086380738369043484375, 4151333572664914069030, 8537794553, 1106901766305230752760, 0)

private def data278_10_cert : {o : Record // Valid o} :=
  ⟨data278_10, finish data278_10 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_10_s0.property data278_10_s1.property) data278_10_s2.property) data278_10_s3.property) (by decide +kernel)⟩

private def data278_11_s0 : {v : ℕ // Piece 9086380738369043484375 8447976620209012077185 2147483648 1942973908555131471485 v} :=
  ⟨0, certify 9086380738369043484375 8447976620209012077185 2147483648 1942973908555131471485 0 (by decide +kernel)⟩

private def data278_11_s1 : {v : ℕ // Piece 9086380738369043484375 1942973908555131471485 2147483648 3182497891258697619785 v} :=
  ⟨1, certify 9086380738369043484375 1942973908555131471485 2147483648 3182497891258697619785 1 (by decide +kernel)⟩

private def data278_11_s2 : {v : ℕ // Piece 9086380738369043484375 3182497891258697619785 2147483648 985693036646485735835 v} :=
  ⟨0, certify 9086380738369043484375 3182497891258697619785 2147483648 985693036646485735835 0 (by decide +kernel)⟩

private def data278_11_s3 : {v : ℕ // Piece 9086380738369043484375 985693036646485735835 2095343609 2276448484518086601895 v} :=
  ⟨0, certify 9086380738369043484375 985693036646485735835 2095343609 2276448484518086601895 0 (by decide +kernel)⟩

private def data278_11 : Record := (9086380738369043484375, 8447976620209012077185, 8537794553, 2276448484518086601895, 1)

private def data278_11_cert : {o : Record // Valid o} :=
  ⟨data278_11, finish data278_11 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_11_s0.property data278_11_s1.property) data278_11_s2.property) data278_11_s3.property) (by decide +kernel)⟩

private def data278_12_s0 : {v : ℕ // Piece 9086380738369043484375 1714548421028131644385 2147483648 5483001377494321020310 v} :=
  ⟨1, certify 9086380738369043484375 1714548421028131644385 2147483648 5483001377494321020310 1 (by decide +kernel)⟩

private def data278_12_s1 : {v : ℕ // Piece 9086380738369043484375 5483001377494321020310 2147483648 2302621736931395036485 v} :=
  ⟨0, certify 9086380738369043484375 5483001377494321020310 2147483648 2302621736931395036485 0 (by decide +kernel)⟩

private def data278_12_s2 : {v : ℕ // Piece 9086380738369043484375 2302621736931395036485 2147483648 2695528339258472994160 v} :=
  ⟨0, certify 9086380738369043484375 2302621736931395036485 2147483648 2695528339258472994160 0 (by decide +kernel)⟩

private def data278_12_s3 : {v : ℕ // Piece 9086380738369043484375 2695528339258472994160 2095343609 2748999407936301045545 v} :=
  ⟨1, certify 9086380738369043484375 2695528339258472994160 2095343609 2748999407936301045545 1 (by decide +kernel)⟩

private def data278_12 : Record := (9086380738369043484375, 1714548421028131644385, 8537794553, 2748999407936301045545, 0)

private def data278_12_cert : {o : Record // Valid o} :=
  ⟨data278_12, finish data278_12 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_12_s0.property data278_12_s1.property) data278_12_s2.property) data278_12_s3.property) (by decide +kernel)⟩

private def data278_13_s0 : {v : ℕ // Piece 9086380738369043484375 1315517962011961203725 2147483648 5676140290788035477975 v} :=
  ⟨1, certify 9086380738369043484375 1315517962011961203725 2147483648 5676140290788035477975 1 (by decide +kernel)⟩

private def data278_13_s1 : {v : ℕ // Piece 9086380738369043484375 5676140290788035477975 2147483648 8056831008034533448475 v} :=
  ⟨0, certify 9086380738369043484375 5676140290788035477975 2147483648 8056831008034533448475 0 (by decide +kernel)⟩

private def data278_13_s2 : {v : ℕ // Piece 9086380738369043484375 8056831008034533448475 2147483648 7021960589441864221475 v} :=
  ⟨1, certify 9086380738369043484375 8056831008034533448475 2147483648 7021960589441864221475 1 (by decide +kernel)⟩

private def data278_13_s3 : {v : ℕ // Piece 9086380738369043484375 7021960589441864221475 2095343609 5788917515516164829575 v} :=
  ⟨0, certify 9086380738369043484375 7021960589441864221475 2095343609 5788917515516164829575 0 (by decide +kernel)⟩

private def data278_13 : Record := (9086380738369043484375, 1315517962011961203725, 8537794553, 5788917515516164829575, 0)

private def data278_13_cert : {o : Record // Valid o} :=
  ⟨data278_13, finish data278_13 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_13_s0.property data278_13_s1.property) data278_13_s2.property) data278_13_s3.property) (by decide +kernel)⟩

private def data278_14_s0 : {v : ℕ // Piece 9086380738369043484375 2754208329763965756730 2147483648 8405826804323229510505 v} :=
  ⟨0, certify 9086380738369043484375 2754208329763965756730 2147483648 8405826804323229510505 0 (by decide +kernel)⟩

private def data278_14_s1 : {v : ℕ // Piece 9086380738369043484375 8405826804323229510505 2147483648 647449238546208668155 v} :=
  ⟨0, certify 9086380738369043484375 8405826804323229510505 2147483648 647449238546208668155 0 (by decide +kernel)⟩

private def data278_14_s2 : {v : ℕ // Piece 9086380738369043484375 647449238546208668155 2147483648 3593711804801760080305 v} :=
  ⟨1, certify 9086380738369043484375 647449238546208668155 2147483648 3593711804801760080305 1 (by decide +kernel)⟩

private def data278_14_s3 : {v : ℕ // Piece 9086380738369043484375 3593711804801760080305 2095343609 8687909974637372513660 v} :=
  ⟨1, certify 9086380738369043484375 3593711804801760080305 2095343609 8687909974637372513660 1 (by decide +kernel)⟩

private def data278_14 : Record := (9086380738369043484375, 2754208329763965756730, 8537794553, 8687909974637372513660, 0)

private def data278_14_cert : {o : Record // Valid o} :=
  ⟨data278_14, finish data278_14 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_14_s0.property data278_14_s1.property) data278_14_s2.property) data278_14_s3.property) (by decide +kernel)⟩

private def data278_15_s0 : {v : ℕ // Piece 9086380738369043484375 2397051595458354862835 2147483648 4684643604354900304760 v} :=
  ⟨0, certify 9086380738369043484375 2397051595458354862835 2147483648 4684643604354900304760 0 (by decide +kernel)⟩

private def data278_15_s1 : {v : ℕ // Piece 9086380738369043484375 4684643604354900304760 2147483648 2714167256689868101310 v} :=
  ⟨0, certify 9086380738369043484375 4684643604354900304760 2147483648 2714167256689868101310 0 (by decide +kernel)⟩

private def data278_15_s2 : {v : ℕ // Piece 9086380738369043484375 2714167256689868101310 2147483648 4853683097932576938110 v} :=
  ⟨1, certify 9086380738369043484375 2714167256689868101310 2147483648 4853683097932576938110 1 (by decide +kernel)⟩

private def data278_15_s3 : {v : ℕ // Piece 9086380738369043484375 4853683097932576938110 2095343609 4220148525657561247945 v} :=
  ⟨0, certify 9086380738369043484375 4853683097932576938110 2095343609 4220148525657561247945 0 (by decide +kernel)⟩

private def data278_15 : Record := (9086380738369043484375, 2397051595458354862835, 8537794553, 4220148525657561247945, 1)

private def data278_15_cert : {o : Record // Valid o} :=
  ⟨data278_15, finish data278_15 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_15_s0.property data278_15_s1.property) data278_15_s2.property) data278_15_s3.property) (by decide +kernel)⟩

private def data278_16_s0 : {v : ℕ // Piece 9086380738369043484375 3746409208169969711200 2147483648 6283256775010363950325 v} :=
  ⟨0, certify 9086380738369043484375 3746409208169969711200 2147483648 6283256775010363950325 0 (by decide +kernel)⟩

private def data278_16_s1 : {v : ℕ // Piece 9086380738369043484375 6283256775010363950325 2147483648 8217894048992425988200 v} :=
  ⟨0, certify 9086380738369043484375 6283256775010363950325 2147483648 8217894048992425988200 0 (by decide +kernel)⟩

private def data278_16_s2 : {v : ℕ // Piece 9086380738369043484375 8217894048992425988200 2147483648 8563969076152713115450 v} :=
  ⟨0, certify 9086380738369043484375 8217894048992425988200 2147483648 8563969076152713115450 0 (by decide +kernel)⟩

private def data278_16_s3 : {v : ℕ // Piece 9086380738369043484375 8563969076152713115450 2095343609 6225900826919726776025 v} :=
  ⟨0, certify 9086380738369043484375 8563969076152713115450 2095343609 6225900826919726776025 0 (by decide +kernel)⟩

private def data278_16 : Record := (9086380738369043484375, 3746409208169969711200, 8537794553, 6225900826919726776025, 0)

private def data278_16_cert : {o : Record // Valid o} :=
  ⟨data278_16, finish data278_16 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_16_s0.property data278_16_s1.property) data278_16_s2.property) data278_16_s3.property) (by decide +kernel)⟩

private def data278_17_s0 : {v : ℕ // Piece 9086380738369043484375 9066424731855054258260 2147483648 2012188806347711675435 v} :=
  ⟨1, certify 9086380738369043484375 9066424731855054258260 2147483648 2012188806347711675435 1 (by decide +kernel)⟩

private def data278_17_s1 : {v : ℕ // Piece 9086380738369043484375 2012188806347711675435 2147483648 3254150023172853845360 v} :=
  ⟨0, certify 9086380738369043484375 2012188806347711675435 2147483648 3254150023172853845360 0 (by decide +kernel)⟩

private def data278_17_s2 : {v : ℕ // Piece 9086380738369043484375 3254150023172853845360 2147483648 6573135870126103975535 v} :=
  ⟨0, certify 9086380738369043484375 3254150023172853845360 2147483648 6573135870126103975535 0 (by decide +kernel)⟩

private def data278_17_s3 : {v : ℕ // Piece 9086380738369043484375 6573135870126103975535 2095343609 7475567514611462103295 v} :=
  ⟨0, certify 9086380738369043484375 6573135870126103975535 2095343609 7475567514611462103295 0 (by decide +kernel)⟩

private def data278_17 : Record := (9086380738369043484375, 9066424731855054258260, 8537794553, 7475567514611462103295, 1)

private def data278_17_cert : {o : Record // Valid o} :=
  ⟨data278_17, finish data278_17 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_17_s0.property data278_17_s1.property) data278_17_s2.property) data278_17_s3.property) (by decide +kernel)⟩

private def data278_18_s0 : {v : ℕ // Piece 9086380738369043484375 7558768622476905101505 2147483648 1618850402897470161030 v} :=
  ⟨1, certify 9086380738369043484375 7558768622476905101505 2147483648 1618850402897470161030 1 (by decide +kernel)⟩

private def data278_18_s1 : {v : ℕ // Piece 9086380738369043484375 1618850402897470161030 2147483648 5025118606243993671930 v} :=
  ⟨1, certify 9086380738369043484375 1618850402897470161030 2147483648 5025118606243993671930 1 (by decide +kernel)⟩

private def data278_18_s2 : {v : ℕ // Piece 9086380738369043484375 5025118606243993671930 2147483648 4554311589536940597330 v} :=
  ⟨1, certify 9086380738369043484375 5025118606243993671930 2147483648 4554311589536940597330 1 (by decide +kernel)⟩

private def data278_18_s3 : {v : ℕ // Piece 9086380738369043484375 4554311589536940597330 2095343609 4793298003039235186710 v} :=
  ⟨1, certify 9086380738369043484375 4554311589536940597330 2095343609 4793298003039235186710 1 (by decide +kernel)⟩

private def data278_18 : Record := (9086380738369043484375, 7558768622476905101505, 8537794553, 4793298003039235186710, 0)

private def data278_18_cert : {o : Record // Valid o} :=
  ⟨data278_18, finish data278_18 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_18_s0.property data278_18_s1.property) data278_18_s2.property) data278_18_s3.property) (by decide +kernel)⟩

private def data278_19_s0 : {v : ℕ // Piece 9086380738369043484375 6462348957736668930510 2147483648 2094199669301931687060 v} :=
  ⟨0, certify 9086380738369043484375 6462348957736668930510 2147483648 2094199669301931687060 0 (by decide +kernel)⟩

private def data278_19_s1 : {v : ℕ // Piece 9086380738369043484375 2094199669301931687060 2147483648 7915545450556491236985 v} :=
  ⟨1, certify 9086380738369043484375 2094199669301931687060 2147483648 7915545450556491236985 1 (by decide +kernel)⟩

private def data278_19_s2 : {v : ℕ // Piece 9086380738369043484375 7915545450556491236985 2147483648 6008042913873852787785 v} :=
  ⟨0, certify 9086380738369043484375 7915545450556491236985 2147483648 6008042913873852787785 0 (by decide +kernel)⟩

private def data278_19_s3 : {v : ℕ // Piece 9086380738369043484375 6008042913873852787785 2095343609 3927952143046639944045 v} :=
  ⟨1, certify 9086380738369043484375 6008042913873852787785 2095343609 3927952143046639944045 1 (by decide +kernel)⟩

private def data278_19 : Record := (9086380738369043484375, 6462348957736668930510, 8537794553, 3927952143046639944045, 0)

private def data278_19_cert : {o : Record // Valid o} :=
  ⟨data278_19, finish data278_19 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_19_s0.property data278_19_s1.property) data278_19_s2.property) data278_19_s3.property) (by decide +kernel)⟩

private def data278_20_s0 : {v : ℕ // Piece 9086380738369043484375 529681974127508812419 2147483648 4511418469722636683364 v} :=
  ⟨0, certify 9086380738369043484375 529681974127508812419 2147483648 4511418469722636683364 0 (by decide +kernel)⟩

private def data278_20_s1 : {v : ℕ // Piece 9086380738369043484375 4511418469722636683364 2147483648 4193943999820522477659 v} :=
  ⟨0, certify 9086380738369043484375 4511418469722636683364 2147483648 4193943999820522477659 0 (by decide +kernel)⟩

private def data278_20_s2 : {v : ℕ // Piece 9086380738369043484375 4193943999820522477659 2147483648 3887435319224045652054 v} :=
  ⟨1, certify 9086380738369043484375 4193943999820522477659 2147483648 3887435319224045652054 1 (by decide +kernel)⟩

private def data278_20_s3 : {v : ℕ // Piece 9086380738369043484375 3887435319224045652054 2095343609 1762695757384459867773 v} :=
  ⟨1, certify 9086380738369043484375 3887435319224045652054 2095343609 1762695757384459867773 1 (by decide +kernel)⟩

private def data278_20 : Record := (9086380738369043484375, 529681974127508812419, 8537794553, 1762695757384459867773, 0)

private def data278_20_cert : {o : Record // Valid o} :=
  ⟨data278_20, finish data278_20 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_20_s0.property data278_20_s1.property) data278_20_s2.property) data278_20_s3.property) (by decide +kernel)⟩

private def data278_21_s0 : {v : ℕ // Piece 9086380738369043484375 1719807000877506337236 2147483648 7122982886073573807816 v} :=
  ⟨1, certify 9086380738369043484375 1719807000877506337236 2147483648 7122982886073573807816 1 (by decide +kernel)⟩

private def data278_21_s1 : {v : ℕ // Piece 9086380738369043484375 7122982886073573807816 2147483648 8314159282037674953921 v} :=
  ⟨1, certify 9086380738369043484375 7122982886073573807816 2147483648 8314159282037674953921 1 (by decide +kernel)⟩

private def data278_21_s2 : {v : ℕ // Piece 9086380738369043484375 8314159282037674953921 2147483648 7995688881244660081926 v} :=
  ⟨0, certify 9086380738369043484375 8314159282037674953921 2147483648 7995688881244660081926 0 (by decide +kernel)⟩

private def data278_21_s3 : {v : ℕ // Piece 9086380738369043484375 7995688881244660081926 2095343609 8435295934781628583737 v} :=
  ⟨1, certify 9086380738369043484375 7995688881244660081926 2095343609 8435295934781628583737 1 (by decide +kernel)⟩

private def data278_21 : Record := (9086380738369043484375, 1719807000877506337236, 8537794553, 8435295934781628583737, 1)

private def data278_21_cert : {o : Record // Valid o} :=
  ⟨data278_21, finish data278_21 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_21_s0.property data278_21_s1.property) data278_21_s2.property) data278_21_s3.property) (by decide +kernel)⟩

private def data278_22_s0 : {v : ℕ // Piece 9086380738369043484375 1903580770142307706425 2147483648 6012182056568427683550 v} :=
  ⟨0, certify 9086380738369043484375 1903580770142307706425 2147483648 6012182056568427683550 0 (by decide +kernel)⟩

private def data278_22_s1 : {v : ℕ // Piece 9086380738369043484375 6012182056568427683550 2147483648 7568429621097959927550 v} :=
  ⟨0, certify 9086380738369043484375 6012182056568427683550 2147483648 7568429621097959927550 0 (by decide +kernel)⟩

private def data278_22_s2 : {v : ℕ // Piece 9086380738369043484375 7568429621097959927550 2147483648 2047732688109911741550 v} :=
  ⟨1, certify 9086380738369043484375 7568429621097959927550 2147483648 2047732688109911741550 1 (by decide +kernel)⟩

private def data278_22_s3 : {v : ℕ // Piece 9086380738369043484375 2047732688109911741550 2095343609 1507991069652733257975 v} :=
  ⟨1, certify 9086380738369043484375 2047732688109911741550 2095343609 1507991069652733257975 1 (by decide +kernel)⟩

private def data278_22 : Record := (9086380738369043484375, 1903580770142307706425, 8537794553, 1507991069652733257975, 0)

private def data278_22_cert : {o : Record // Valid o} :=
  ⟨data278_22, finish data278_22 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_22_s0.property data278_22_s1.property) data278_22_s2.property) data278_22_s3.property) (by decide +kernel)⟩

private def data278_23_s0 : {v : ℕ // Piece 9086380738369043484375 6206123968815783254625 2147483648 613958013430151690250 v} :=
  ⟨0, certify 9086380738369043484375 6206123968815783254625 2147483648 613958013430151690250 0 (by decide +kernel)⟩

private def data278_23_s1 : {v : ℕ // Piece 9086380738369043484375 613958013430151690250 2147483648 5743599167186131413375 v} :=
  ⟨0, certify 9086380738369043484375 613958013430151690250 2147483648 5743599167186131413375 0 (by decide +kernel)⟩

private def data278_23_s2 : {v : ℕ // Piece 9086380738369043484375 5743599167186131413375 2147483648 5162739771973102720875 v} :=
  ⟨0, certify 9086380738369043484375 5743599167186131413375 2147483648 5162739771973102720875 0 (by decide +kernel)⟩

private def data278_23_s3 : {v : ℕ // Piece 9086380738369043484375 5162739771973102720875 2095343609 6411062592166987806750 v} :=
  ⟨1, certify 9086380738369043484375 5162739771973102720875 2095343609 6411062592166987806750 1 (by decide +kernel)⟩

private def data278_23 : Record := (9086380738369043484375, 6206123968815783254625, 8537794553, 6411062592166987806750, 1)

private def data278_23_cert : {o : Record // Valid o} :=
  ⟨data278_23, finish data278_23 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_23_s0.property data278_23_s1.property) data278_23_s2.property) data278_23_s3.property) (by decide +kernel)⟩

private def data278_24_s0 : {v : ℕ // Piece 9086380738369043484375 4091045148951613335000 2147483648 5117769411981086385000 v} :=
  ⟨0, certify 9086380738369043484375 4091045148951613335000 2147483648 5117769411981086385000 0 (by decide +kernel)⟩

private def data278_24_s1 : {v : ℕ // Piece 9086380738369043484375 5117769411981086385000 2147483648 3345582678700947575625 v} :=
  ⟨0, certify 9086380738369043484375 5117769411981086385000 2147483648 3345582678700947575625 0 (by decide +kernel)⟩

private def data278_24_s2 : {v : ℕ // Piece 9086380738369043484375 3345582678700947575625 2147483648 7429688634468479281875 v} :=
  ⟨0, certify 9086380738369043484375 3345582678700947575625 2147483648 7429688634468479281875 0 (by decide +kernel)⟩

private def data278_24_s3 : {v : ℕ // Piece 9086380738369043484375 7429688634468479281875 2095343609 5212058164772329788750 v} :=
  ⟨0, certify 9086380738369043484375 7429688634468479281875 2095343609 5212058164772329788750 0 (by decide +kernel)⟩

private def data278_24 : Record := (9086380738369043484375, 4091045148951613335000, 8537794553, 5212058164772329788750, 0)

private def data278_24_cert : {o : Record // Valid o} :=
  ⟨data278_24, finish data278_24 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_24_s0.property data278_24_s1.property) data278_24_s2.property) data278_24_s3.property) (by decide +kernel)⟩

private def data278_25_s0 : {v : ℕ // Piece 9086380738369043484375 4679975141582796680625 2147483648 5427994467376658677500 v} :=
  ⟨1, certify 9086380738369043484375 4679975141582796680625 2147483648 5427994467376658677500 1 (by decide +kernel)⟩

private def data278_25_s1 : {v : ℕ // Piece 9086380738369043484375 5427994467376658677500 2147483648 8204031948800674861875 v} :=
  ⟨1, certify 9086380738369043484375 5427994467376658677500 2147483648 8204031948800674861875 1 (by decide +kernel)⟩

private def data278_25_s2 : {v : ℕ // Piece 9086380738369043484375 8204031948800674861875 2147483648 347510459606371936875 v} :=
  ⟨0, certify 9086380738369043484375 8204031948800674861875 2147483648 347510459606371936875 0 (by decide +kernel)⟩

private def data278_25_s3 : {v : ℕ // Piece 9086380738369043484375 347510459606371936875 2095343609 8717741962128441742500 v} :=
  ⟨1, certify 9086380738369043484375 347510459606371936875 2095343609 8717741962128441742500 1 (by decide +kernel)⟩

private def data278_25 : Record := (9086380738369043484375, 4679975141582796680625, 8537794553, 8717741962128441742500, 1)

private def data278_25_cert : {o : Record // Valid o} :=
  ⟨data278_25, finish data278_25 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_25_s0.property data278_25_s1.property) data278_25_s2.property) data278_25_s3.property) (by decide +kernel)⟩

private def data278_26_s0 : {v : ℕ // Piece 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 v} :=
  ⟨0, certify 9086380738369043484375 1298054391195577640625 2147483648 5192217564782310562500 0 (by decide +kernel)⟩

private def data278_26_s1 : {v : ℕ // Piece 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 v} :=
  ⟨1, certify 9086380738369043484375 5192217564782310562500 2147483648 2596108782391155281250 1 (by decide +kernel)⟩

private def data278_26_s2 : {v : ℕ // Piece 9086380738369043484375 2596108782391155281250 2147483648 1298054391195577640625 v} :=
  ⟨1, certify 9086380738369043484375 2596108782391155281250 2147483648 1298054391195577640625 1 (by decide +kernel)⟩

private def data278_26_s3 : {v : ℕ // Piece 9086380738369043484375 1298054391195577640625 2095343609 5192217564782310562500 v} :=
  ⟨1, certify 9086380738369043484375 1298054391195577640625 2095343609 5192217564782310562500 1 (by decide +kernel)⟩

private def data278_26 : Record := (9086380738369043484375, 1298054391195577640625, 8537794553, 5192217564782310562500, 1)

private def data278_26_cert : {o : Record // Valid o} :=
  ⟨data278_26, finish data278_26 (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) (join (d := 9086380738369043484375) (by decide) data278_26_s0.property data278_26_s1.property) data278_26_s2.property) data278_26_s3.property) (by decide +kernel)⟩


private def runs278 : List Record := [data278_0, data278_1, data278_2, data278_3, data278_4, data278_5, data278_6, data278_7, data278_8, data278_9, data278_10, data278_11, data278_12, data278_13, data278_14, data278_15, data278_16, data278_17, data278_18, data278_19, data278_20, data278_21, data278_22, data278_23, data278_24, data278_25, data278_26]

private lemma cert278 : ∀ o ∈ runs278, Valid o :=
  valid_cons (o := data278_0) data278_0_cert.property (
    valid_cons (o := data278_1) data278_1_cert.property (
    valid_cons (o := data278_2) data278_2_cert.property (
    valid_cons (o := data278_3) data278_3_cert.property (
    valid_cons (o := data278_4) data278_4_cert.property (
    valid_cons (o := data278_5) data278_5_cert.property (
    valid_cons (o := data278_6) data278_6_cert.property (
    valid_cons (o := data278_7) data278_7_cert.property (
    valid_cons (o := data278_8) data278_8_cert.property (
    valid_cons (o := data278_9) data278_9_cert.property (
    valid_cons (o := data278_10) data278_10_cert.property (
    valid_cons (o := data278_11) data278_11_cert.property (
    valid_cons (o := data278_12) data278_12_cert.property (
    valid_cons (o := data278_13) data278_13_cert.property (
    valid_cons (o := data278_14) data278_14_cert.property (
    valid_cons (o := data278_15) data278_15_cert.property (
    valid_cons (o := data278_16) data278_16_cert.property (
    valid_cons (o := data278_17) data278_17_cert.property (
    valid_cons (o := data278_18) data278_18_cert.property (
    valid_cons (o := data278_19) data278_19_cert.property (
    valid_cons (o := data278_20) data278_20_cert.property (
    valid_cons (o := data278_21) data278_21_cert.property (
    valid_cons (o := data278_22) data278_22_cert.property (
    valid_cons (o := data278_23) data278_23_cert.property (
    valid_cons (o := data278_24) data278_24_cert.property (
    valid_cons (o := data278_25) data278_25_cert.property (
    valid_cons (o := data278_26) data278_26_cert.property (
    valid_empty)))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row278 : Covered 278 28 42567525 :=
  col28 278 (by decide) runs278 [0, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert278 (by decide +kernel)

private def data293_0_s0 : {v : ℕ // Piece 48076088562799171875 1 2147483648 9399789213654990406 v} :=
  ⟨1, certify 48076088562799171875 1 2147483648 9399789213654990406 1 (by decide +kernel)⟩

private def data293_0_s1 : {v : ℕ // Piece 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 v} :=
  ⟨0, certify 48076088562799171875 9399789213654990406 2147483648 26789267961838872961 0 (by decide +kernel)⟩

private def data293_0_s2 : {v : ℕ // Piece 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 v} :=
  ⟨0, certify 48076088562799171875 26789267961838872961 2147483648 22305564006608843416 0 (by decide +kernel)⟩

private def data293_0_s3 : {v : ℕ // Piece 48076088562799171875 22305564006608843416 2147483648 28644356956565001271 v} :=
  ⟨1, certify 48076088562799171875 22305564006608843416 2147483648 28644356956565001271 1 (by decide +kernel)⟩

private def data293_0_s4 : {v : ℕ // Piece 48076088562799171875 28644356956565001271 407129961 45577835408314521617 v} :=
  ⟨0, certify 48076088562799171875 28644356956565001271 407129961 45577835408314521617 0 (by decide +kernel)⟩

private def data293_0 : Record := (48076088562799171875, 1, 8997064553, 45577835408314521617, 0)

private def data293_0_cert : {o : Record // Valid o} :=
  ⟨data293_0, finish data293_0 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_0_s0.property data293_0_s1.property) data293_0_s2.property) data293_0_s3.property) data293_0_s4.property) (by decide +kernel)⟩

private def data293_1_s0 : {v : ℕ // Piece 48076088562799171875 37829643242958116257 2147483648 15292128959572114717 v} :=
  ⟨1, certify 48076088562799171875 37829643242958116257 2147483648 15292128959572114717 1 (by decide +kernel)⟩

private def data293_1_s1 : {v : ℕ // Piece 48076088562799171875 15292128959572114717 2147483648 35108494366508530102 v} :=
  ⟨0, certify 48076088562799171875 15292128959572114717 2147483648 35108494366508530102 0 (by decide +kernel)⟩

private def data293_1_s2 : {v : ℕ // Piece 48076088562799171875 35108494366508530102 2147483648 27759962851201092037 v} :=
  ⟨0, certify 48076088562799171875 35108494366508530102 2147483648 27759962851201092037 0 (by decide +kernel)⟩

private def data293_1_s3 : {v : ℕ // Piece 48076088562799171875 27759962851201092037 2147483648 46581318031072450147 v} :=
  ⟨1, certify 48076088562799171875 27759962851201092037 2147483648 46581318031072450147 1 (by decide +kernel)⟩

private def data293_1_s4 : {v : ℕ // Piece 48076088562799171875 46581318031072450147 407129961 22519602627507955694 v} :=
  ⟨1, certify 48076088562799171875 46581318031072450147 407129961 22519602627507955694 1 (by decide +kernel)⟩

private def data293_1 : Record := (48076088562799171875, 37829643242958116257, 8997064553, 22519602627507955694, 1)

private def data293_1_cert : {o : Record // Valid o} :=
  ⟨data293_1, finish data293_1 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_1_s0.property data293_1_s1.property) data293_1_s2.property) data293_1_s3.property) data293_1_s4.property) (by decide +kernel)⟩

private def data293_2_s0 : {v : ℕ // Piece 48076088562799171875 7737058095862586124 2147483648 8942663289146288844 v} :=
  ⟨0, certify 48076088562799171875 7737058095862586124 2147483648 8942663289146288844 0 (by decide +kernel)⟩

private def data293_2_s1 : {v : ℕ // Piece 48076088562799171875 8942663289146288844 2147483648 41624294578692924414 v} :=
  ⟨0, certify 48076088562799171875 8942663289146288844 2147483648 41624294578692924414 0 (by decide +kernel)⟩

private def data293_2_s2 : {v : ℕ // Piece 48076088562799171875 41624294578692924414 2147483648 17847819006702203334 v} :=
  ⟨1, certify 48076088562799171875 41624294578692924414 2147483648 17847819006702203334 1 (by decide +kernel)⟩

private def data293_2_s3 : {v : ℕ // Piece 48076088562799171875 17847819006702203334 2147483648 25353859652996916729 v} :=
  ⟨1, certify 48076088562799171875 17847819006702203334 2147483648 25353859652996916729 1 (by decide +kernel)⟩

private def data293_2_s4 : {v : ℕ // Piece 48076088562799171875 25353859652996916729 407129961 45251611276001211258 v} :=
  ⟨1, certify 48076088562799171875 25353859652996916729 407129961 45251611276001211258 1 (by decide +kernel)⟩

private def data293_2 : Record := (48076088562799171875, 7737058095862586124, 8997064553, 45251611276001211258, 1)

private def data293_2_cert : {o : Record // Valid o} :=
  ⟨data293_2, finish data293_2 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_2_s0.property data293_2_s1.property) data293_2_s2.property) data293_2_s3.property) data293_2_s4.property) (by decide +kernel)⟩

private def data293_3_s0 : {v : ℕ // Piece 48076088562799171875 12079951444851836918 2147483648 15254106915600749333 v} :=
  ⟨0, certify 48076088562799171875 12079951444851836918 2147483648 15254106915600749333 0 (by decide +kernel)⟩

private def data293_3_s1 : {v : ℕ // Piece 48076088562799171875 15254106915600749333 2147483648 16660020601540602323 v} :=
  ⟨1, certify 48076088562799171875 15254106915600749333 2147483648 16660020601540602323 1 (by decide +kernel)⟩

private def data293_3_s2 : {v : ℕ // Piece 48076088562799171875 16660020601540602323 2147483648 43075831162204641263 v} :=
  ⟨1, certify 48076088562799171875 16660020601540602323 2147483648 43075831162204641263 1 (by decide +kernel)⟩

private def data293_3_s3 : {v : ℕ // Piece 48076088562799171875 43075831162204641263 2147483648 4138335138354285278 v} :=
  ⟨0, certify 48076088562799171875 43075831162204641263 2147483648 4138335138354285278 0 (by decide +kernel)⟩

private def data293_3_s4 : {v : ℕ // Piece 48076088562799171875 4138335138354285278 407129961 47815225987438468906 v} :=
  ⟨1, certify 48076088562799171875 4138335138354285278 407129961 47815225987438468906 1 (by decide +kernel)⟩

private def data293_3 : Record := (48076088562799171875, 12079951444851836918, 8997064553, 47815225987438468906, 1)

private def data293_3_cert : {o : Record // Valid o} :=
  ⟨data293_3, finish data293_3 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_3_s0.property data293_3_s1.property) data293_3_s2.property) data293_3_s3.property) data293_3_s4.property) (by decide +kernel)⟩

private def data293_4_s0 : {v : ℕ // Piece 48076088562799171875 44125337254522259771 2147483648 34034705848669350776 v} :=
  ⟨0, certify 48076088562799171875 44125337254522259771 2147483648 34034705848669350776 0 (by decide +kernel)⟩

private def data293_4_s1 : {v : ℕ // Piece 48076088562799171875 34034705848669350776 2147483648 5389192299339686306 v} :=
  ⟨0, certify 48076088562799171875 34034705848669350776 2147483648 5389192299339686306 0 (by decide +kernel)⟩

private def data293_4_s2 : {v : ℕ // Piece 48076088562799171875 5389192299339686306 2147483648 44187824088618377111 v} :=
  ⟨0, certify 48076088562799171875 5389192299339686306 2147483648 44187824088618377111 0 (by decide +kernel)⟩

private def data293_4_s3 : {v : ℕ // Piece 48076088562799171875 44187824088618377111 2147483648 45902205258534637691 v} :=
  ⟨1, certify 48076088562799171875 44187824088618377111 2147483648 45902205258534637691 1 (by decide +kernel)⟩

private def data293_4_s4 : {v : ℕ // Piece 48076088562799171875 45902205258534637691 407129961 19346552149445313457 v} :=
  ⟨1, certify 48076088562799171875 45902205258534637691 407129961 19346552149445313457 1 (by decide +kernel)⟩

private def data293_4 : Record := (48076088562799171875, 44125337254522259771, 8997064553, 19346552149445313457, 0)

private def data293_4_cert : {o : Record // Valid o} :=
  ⟨data293_4, finish data293_4 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_4_s0.property data293_4_s1.property) data293_4_s2.property) data293_4_s3.property) data293_4_s4.property) (by decide +kernel)⟩

private def data293_5_s0 : {v : ℕ // Piece 48076088562799171875 7709678733530877222 2147483648 44705717353609135257 v} :=
  ⟨1, certify 48076088562799171875 7709678733530877222 2147483648 44705717353609135257 1 (by decide +kernel)⟩

private def data293_5_s1 : {v : ℕ // Piece 48076088562799171875 44705717353609135257 2147483648 512522903763219342 v} :=
  ⟨1, certify 48076088562799171875 44705717353609135257 2147483648 512522903763219342 1 (by decide +kernel)⟩

private def data293_5_s2 : {v : ℕ // Piece 48076088562799171875 512522903763219342 2147483648 19016205551583882852 v} :=
  ⟨0, certify 48076088562799171875 512522903763219342 2147483648 19016205551583882852 0 (by decide +kernel)⟩

private def data293_5_s3 : {v : ℕ // Piece 48076088562799171875 19016205551583882852 2147483648 25186060332223121037 v} :=
  ⟨1, certify 48076088562799171875 19016205551583882852 2147483648 25186060332223121037 1 (by decide +kernel)⟩

private def data293_5_s4 : {v : ℕ // Piece 48076088562799171875 25186060332223121037 407129961 12154939349417454849 v} :=
  ⟨1, certify 48076088562799171875 25186060332223121037 407129961 12154939349417454849 1 (by decide +kernel)⟩

private def data293_5 : Record := (48076088562799171875, 7709678733530877222, 8997064553, 12154939349417454849, 0)

private def data293_5_cert : {o : Record // Valid o} :=
  ⟨data293_5, finish data293_5 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_5_s0.property data293_5_s1.property) data293_5_s2.property) data293_5_s3.property) data293_5_s4.property) (by decide +kernel)⟩

private def data293_6_s0 : {v : ℕ // Piece 48076088562799171875 17546809964431340254 2147483648 34125695784336978124 v} :=
  ⟨0, certify 48076088562799171875 17546809964431340254 2147483648 34125695784336978124 0 (by decide +kernel)⟩

private def data293_6_s1 : {v : ℕ // Piece 48076088562799171875 34125695784336978124 2147483648 21639358578456222094 v} :=
  ⟨1, certify 48076088562799171875 34125695784336978124 2147483648 21639358578456222094 1 (by decide +kernel)⟩

private def data293_6_s2 : {v : ℕ // Piece 48076088562799171875 21639358578456222094 2147483648 41708473316678011414 v} :=
  ⟨1, certify 48076088562799171875 21639358578456222094 2147483648 41708473316678011414 1 (by decide +kernel)⟩

private def data293_6_s3 : {v : ℕ // Piece 48076088562799171875 41708473316678011414 2147483648 36150470490465009709 v} :=
  ⟨1, certify 48076088562799171875 41708473316678011414 2147483648 36150470490465009709 1 (by decide +kernel)⟩

private def data293_6_s4 : {v : ℕ // Piece 48076088562799171875 36150470490465009709 407129961 5124917637616411343 v} :=
  ⟨0, certify 48076088562799171875 36150470490465009709 407129961 5124917637616411343 0 (by decide +kernel)⟩

private def data293_6 : Record := (48076088562799171875, 17546809964431340254, 8997064553, 5124917637616411343, 1)

private def data293_6_cert : {o : Record // Valid o} :=
  ⟨data293_6, finish data293_6 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_6_s0.property data293_6_s1.property) data293_6_s2.property) data293_6_s3.property) data293_6_s4.property) (by decide +kernel)⟩

private def data293_7_s0 : {v : ℕ // Piece 48076088562799171875 27969029747636088703 2147483648 25745445077834124043 v} :=
  ⟨0, certify 48076088562799171875 27969029747636088703 2147483648 25745445077834124043 0 (by decide +kernel)⟩

private def data293_7_s1 : {v : ℕ // Piece 48076088562799171875 25745445077834124043 2147483648 38890469562002212708 v} :=
  ⟨1, certify 48076088562799171875 25745445077834124043 2147483648 38890469562002212708 1 (by decide +kernel)⟩

private def data293_7_s2 : {v : ℕ // Piece 48076088562799171875 38890469562002212708 2147483648 40092616229335685698 v} :=
  ⟨0, certify 48076088562799171875 38890469562002212708 2147483648 40092616229335685698 0 (by decide +kernel)⟩

private def data293_7_s3 : {v : ℕ // Piece 48076088562799171875 40092616229335685698 2147483648 6688153828805163388 v} :=
  ⟨1, certify 48076088562799171875 40092616229335685698 2147483648 6688153828805163388 1 (by decide +kernel)⟩

private def data293_7_s4 : {v : ℕ // Piece 48076088562799171875 6688153828805163388 407129961 29110849218118914626 v} :=
  ⟨0, certify 48076088562799171875 6688153828805163388 407129961 29110849218118914626 0 (by decide +kernel)⟩

private def data293_7 : Record := (48076088562799171875, 27969029747636088703, 8997064553, 29110849218118914626, 0)

private def data293_7_cert : {o : Record // Valid o} :=
  ⟨data293_7, finish data293_7 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_7_s0.property data293_7_s1.property) data293_7_s2.property) data293_7_s3.property) data293_7_s4.property) (by decide +kernel)⟩

private def data293_8_s0 : {v : ℕ // Piece 48076088562799171875 3206252654523649656 2147483648 19230199882405153461 v} :=
  ⟨0, certify 48076088562799171875 3206252654523649656 2147483648 19230199882405153461 0 (by decide +kernel)⟩

private def data293_8_s1 : {v : ℕ // Piece 48076088562799171875 19230199882405153461 2147483648 10324617323963523291 v} :=
  ⟨1, certify 48076088562799171875 19230199882405153461 2147483648 10324617323963523291 1 (by decide +kernel)⟩

private def data293_8_s2 : {v : ℕ // Piece 48076088562799171875 10324617323963523291 2147483648 23383848222156233646 v} :=
  ⟨1, certify 48076088562799171875 10324617323963523291 2147483648 23383848222156233646 1 (by decide +kernel)⟩

private def data293_8_s3 : {v : ℕ // Piece 48076088562799171875 23383848222156233646 2147483648 32708742400661306526 v} :=
  ⟨1, certify 48076088562799171875 23383848222156233646 2147483648 32708742400661306526 1 (by decide +kernel)⟩

private def data293_8_s4 : {v : ℕ // Piece 48076088562799171875 32708742400661306526 407129961 39623703037819129377 v} :=
  ⟨0, certify 48076088562799171875 32708742400661306526 407129961 39623703037819129377 0 (by decide +kernel)⟩

private def data293_8 : Record := (48076088562799171875, 3206252654523649656, 8997064553, 39623703037819129377, 1)

private def data293_8_cert : {o : Record // Valid o} :=
  ⟨data293_8, finish data293_8 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_8_s0.property data293_8_s1.property) data293_8_s2.property) data293_8_s3.property) data293_8_s4.property) (by decide +kernel)⟩

private def data293_9_s0 : {v : ℕ // Piece 48076088562799171875 5903218531550887292 2147483648 48071792732798851802 v} :=
  ⟨0, certify 48076088562799171875 5903218531550887292 2147483648 48071792732798851802 0 (by decide +kernel)⟩

private def data293_9_s1 : {v : ℕ // Piece 48076088562799171875 48071792732798851802 2147483648 41397094020496811612 v} :=
  ⟨1, certify 48076088562799171875 48071792732798851802 2147483648 41397094020496811612 1 (by decide +kernel)⟩

private def data293_9_s2 : {v : ℕ // Piece 48076088562799171875 41397094020496811612 2147483648 39591721941280144472 v} :=
  ⟨0, certify 48076088562799171875 41397094020496811612 2147483648 39591721941280144472 0 (by decide +kernel)⟩

private def data293_9_s3 : {v : ℕ // Piece 48076088562799171875 39591721941280144472 2147483648 10380324122748904382 v} :=
  ⟨1, certify 48076088562799171875 39591721941280144472 2147483648 10380324122748904382 1 (by decide +kernel)⟩

private def data293_9_s4 : {v : ℕ // Piece 48076088562799171875 10380324122748904382 407129961 34720457925445653664 v} :=
  ⟨1, certify 48076088562799171875 10380324122748904382 407129961 34720457925445653664 1 (by decide +kernel)⟩

private def data293_9 : Record := (48076088562799171875, 5903218531550887292, 8997064553, 34720457925445653664, 1)

private def data293_9_cert : {o : Record // Valid o} :=
  ⟨data293_9, finish data293_9 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_9_s0.property data293_9_s1.property) data293_9_s2.property) data293_9_s3.property) data293_9_s4.property) (by decide +kernel)⟩

private def data293_10_s0 : {v : ℕ // Piece 48076088562799171875 11626965788698561994 2147483648 38321320983717104564 v} :=
  ⟨1, certify 48076088562799171875 11626965788698561994 2147483648 38321320983717104564 1 (by decide +kernel)⟩

private def data293_10_s1 : {v : ℕ // Piece 48076088562799171875 38321320983717104564 2147483648 22688404206764828609 v} :=
  ⟨1, certify 48076088562799171875 38321320983717104564 2147483648 22688404206764828609 1 (by decide +kernel)⟩

private def data293_10_s2 : {v : ℕ // Piece 48076088562799171875 22688404206764828609 2147483648 30577783437496106504 v} :=
  ⟨0, certify 48076088562799171875 22688404206764828609 2147483648 30577783437496106504 0 (by decide +kernel)⟩

private def data293_10_s3 : {v : ℕ // Piece 48076088562799171875 30577783437496106504 2147483648 43608465029280294374 v} :=
  ⟨0, certify 48076088562799171875 30577783437496106504 2147483648 43608465029280294374 0 (by decide +kernel)⟩

private def data293_10_s4 : {v : ℕ // Piece 48076088562799171875 43608465029280294374 407129961 30340916548516468048 v} :=
  ⟨0, certify 48076088562799171875 43608465029280294374 407129961 30340916548516468048 0 (by decide +kernel)⟩

private def data293_10 : Record := (48076088562799171875, 11626965788698561994, 8997064553, 30340916548516468048, 0)

private def data293_10_cert : {o : Record // Valid o} :=
  ⟨data293_10, finish data293_10 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_10_s0.property data293_10_s1.property) data293_10_s2.property) data293_10_s3.property) data293_10_s4.property) (by decide +kernel)⟩

private def data293_11_s0 : {v : ℕ // Piece 48076088562799171875 7505324098346690133 2147483648 37788279907970113998 v} :=
  ⟨0, certify 48076088562799171875 7505324098346690133 2147483648 37788279907970113998 0 (by decide +kernel)⟩

private def data293_11_s1 : {v : ℕ // Piece 48076088562799171875 37788279907970113998 2147483648 6886578536468334438 v} :=
  ⟨0, certify 48076088562799171875 37788279907970113998 2147483648 6886578536468334438 0 (by decide +kernel)⟩

private def data293_11_s2 : {v : ℕ // Piece 48076088562799171875 6886578536468334438 2147483648 9218807187025917453 v} :=
  ⟨0, certify 48076088562799171875 6886578536468334438 2147483648 9218807187025917453 0 (by decide +kernel)⟩

private def data293_11_s3 : {v : ℕ // Piece 48076088562799171875 9218807187025917453 2147483648 21959742086518690293 v} :=
  ⟨1, certify 48076088562799171875 9218807187025917453 2147483648 21959742086518690293 1 (by decide +kernel)⟩

private def data293_11_s4 : {v : ℕ // Piece 48076088562799171875 21959742086518690293 407129961 13578801074120761311 v} :=
  ⟨1, certify 48076088562799171875 21959742086518690293 407129961 13578801074120761311 1 (by decide +kernel)⟩

private def data293_11 : Record := (48076088562799171875, 7505324098346690133, 8997064553, 13578801074120761311, 0)

private def data293_11_cert : {o : Record // Valid o} :=
  ⟨data293_11, finish data293_11 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_11_s0.property data293_11_s1.property) data293_11_s2.property) data293_11_s3.property) data293_11_s4.property) (by decide +kernel)⟩

private def data293_12_s0 : {v : ℕ // Piece 48076088562799171875 42738837202604582896 2147483648 14362764700736430151 v} :=
  ⟨0, certify 48076088562799171875 42738837202604582896 2147483648 14362764700736430151 0 (by decide +kernel)⟩

private def data293_12_s1 : {v : ℕ // Piece 48076088562799171875 14362764700736430151 2147483648 39731134809779225056 v} :=
  ⟨0, certify 48076088562799171875 14362764700736430151 2147483648 39731134809779225056 0 (by decide +kernel)⟩

private def data293_12_s2 : {v : ℕ // Piece 48076088562799171875 39731134809779225056 2147483648 9844276307328172111 v} :=
  ⟨1, certify 48076088562799171875 39731134809779225056 2147483648 9844276307328172111 1 (by decide +kernel)⟩

private def data293_12_s3 : {v : ℕ // Piece 48076088562799171875 9844276307328172111 2147483648 38222425585307345191 v} :=
  ⟨1, certify 48076088562799171875 9844276307328172111 2147483648 38222425585307345191 1 (by decide +kernel)⟩

private def data293_12_s4 : {v : ℕ // Piece 48076088562799171875 38222425585307345191 407129961 31772328508347009707 v} :=
  ⟨1, certify 48076088562799171875 38222425585307345191 407129961 31772328508347009707 1 (by decide +kernel)⟩

private def data293_12 : Record := (48076088562799171875, 42738837202604582896, 8997064553, 31772328508347009707, 1)

private def data293_12_cert : {o : Record // Valid o} :=
  ⟨data293_12, finish data293_12 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_12_s0.property data293_12_s1.property) data293_12_s2.property) data293_12_s3.property) data293_12_s4.property) (by decide +kernel)⟩

private def data293_13_s0 : {v : ℕ // Piece 48076088562799171875 46636213215634933222 2147483648 42947030009967933757 v} :=
  ⟨0, certify 48076088562799171875 46636213215634933222 2147483648 42947030009967933757 0 (by decide +kernel)⟩

private def data293_13_s1 : {v : ℕ // Piece 48076088562799171875 42947030009967933757 2147483648 20124093743475347842 v} :=
  ⟨1, certify 48076088562799171875 42947030009967933757 2147483648 20124093743475347842 1 (by decide +kernel)⟩

private def data293_13_s2 : {v : ℕ // Piece 48076088562799171875 20124093743475347842 2147483648 23139449937358866352 v} :=
  ⟨1, certify 48076088562799171875 20124093743475347842 2147483648 23139449937358866352 1 (by decide +kernel)⟩

private def data293_13_s3 : {v : ℕ // Piece 48076088562799171875 23139449937358866352 2147483648 31946145608975125162 v} :=
  ⟨0, certify 48076088562799171875 23139449937358866352 2147483648 31946145608975125162 0 (by decide +kernel)⟩

private def data293_13_s4 : {v : ℕ // Piece 48076088562799171875 31946145608975125162 407129961 13707098867763366224 v} :=
  ⟨0, certify 48076088562799171875 31946145608975125162 407129961 13707098867763366224 0 (by decide +kernel)⟩

private def data293_13 : Record := (48076088562799171875, 46636213215634933222, 8997064553, 13707098867763366224, 0)

private def data293_13_cert : {o : Record // Valid o} :=
  ⟨data293_13, finish data293_13 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_13_s0.property data293_13_s1.property) data293_13_s2.property) data293_13_s3.property) data293_13_s4.property) (by decide +kernel)⟩

private def data293_14_s0 : {v : ℕ // Piece 48076088562799171875 29967512384359065129 2147483648 15439123030183074249 v} :=
  ⟨1, certify 48076088562799171875 29967512384359065129 2147483648 15439123030183074249 1 (by decide +kernel)⟩

private def data293_14_s1 : {v : ℕ // Piece 48076088562799171875 15439123030183074249 2147483648 24049344474934467594 v} :=
  ⟨1, certify 48076088562799171875 15439123030183074249 2147483648 24049344474934467594 1 (by decide +kernel)⟩

private def data293_14_s2 : {v : ℕ // Piece 48076088562799171875 24049344474934467594 2147483648 35041852247892825039 v} :=
  ⟨1, certify 48076088562799171875 24049344474934467594 2147483648 35041852247892825039 1 (by decide +kernel)⟩

private def data293_14_s3 : {v : ℕ // Piece 48076088562799171875 35041852247892825039 2147483648 1862306582662435209 v} :=
  ⟨1, certify 48076088562799171875 35041852247892825039 2147483648 1862306582662435209 1 (by decide +kernel)⟩

private def data293_14_s4 : {v : ℕ // Piece 48076088562799171875 1862306582662435209 407129961 11149629895412518593 v} :=
  ⟨0, certify 48076088562799171875 1862306582662435209 407129961 11149629895412518593 0 (by decide +kernel)⟩

private def data293_14 : Record := (48076088562799171875, 29967512384359065129, 8997064553, 11149629895412518593, 0)

private def data293_14_cert : {o : Record // Valid o} :=
  ⟨data293_14, finish data293_14 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_14_s0.property data293_14_s1.property) data293_14_s2.property) data293_14_s3.property) data293_14_s4.property) (by decide +kernel)⟩

private def data293_15_s0 : {v : ℕ // Piece 48076088562799171875 20166266856730086578 2147483648 17350155221768745668 v} :=
  ⟨0, certify 48076088562799171875 20166266856730086578 2147483648 17350155221768745668 0 (by decide +kernel)⟩

private def data293_15_s1 : {v : ℕ // Piece 48076088562799171875 17350155221768745668 2147483648 59840270833373708 v} :=
  ⟨0, certify 48076088562799171875 17350155221768745668 2147483648 59840270833373708 0 (by decide +kernel)⟩

private def data293_15_s2 : {v : ℕ // Piece 48076088562799171875 59840270833373708 2147483648 24472007303757942323 v} :=
  ⟨0, certify 48076088562799171875 59840270833373708 2147483648 24472007303757942323 0 (by decide +kernel)⟩

private def data293_15_s3 : {v : ℕ // Piece 48076088562799171875 24472007303757942323 2147483648 4134828127461025013 v} :=
  ⟨0, certify 48076088562799171875 24472007303757942323 2147483648 4134828127461025013 0 (by decide +kernel)⟩

private def data293_15_s4 : {v : ℕ // Piece 48076088562799171875 4134828127461025013 407129961 36070063990895353501 v} :=
  ⟨1, certify 48076088562799171875 4134828127461025013 407129961 36070063990895353501 1 (by decide +kernel)⟩

private def data293_15 : Record := (48076088562799171875, 20166266856730086578, 8997064553, 36070063990895353501, 1)

private def data293_15_cert : {o : Record // Valid o} :=
  ⟨data293_15, finish data293_15 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_15_s0.property data293_15_s1.property) data293_15_s2.property) data293_15_s3.property) data293_15_s4.property) (by decide +kernel)⟩

private def data293_16_s0 : {v : ℕ // Piece 48076088562799171875 30456601983363366776 2147483648 30925626753180791681 v} :=
  ⟨0, certify 48076088562799171875 30456601983363366776 2147483648 30925626753180791681 0 (by decide +kernel)⟩

private def data293_16_s1 : {v : ℕ // Piece 48076088562799171875 30925626753180791681 2147483648 9274542222478487486 v} :=
  ⟨0, certify 48076088562799171875 30925626753180791681 2147483648 9274542222478487486 0 (by decide +kernel)⟩

private def data293_16_s2 : {v : ℕ // Piece 48076088562799171875 9274542222478487486 2147483648 47618416259776121816 v} :=
  ⟨0, certify 48076088562799171875 9274542222478487486 2147483648 47618416259776121816 0 (by decide +kernel)⟩

private def data293_16_s3 : {v : ℕ // Piece 48076088562799171875 47618416259776121816 2147483648 37126077970429422296 v} :=
  ⟨0, certify 48076088562799171875 47618416259776121816 2147483648 37126077970429422296 0 (by decide +kernel)⟩

private def data293_16_s4 : {v : ℕ // Piece 48076088562799171875 37126077970429422296 407129961 15190740462209643667 v} :=
  ⟨0, certify 48076088562799171875 37126077970429422296 407129961 15190740462209643667 0 (by decide +kernel)⟩

private def data293_16 : Record := (48076088562799171875, 30456601983363366776, 8997064553, 15190740462209643667, 0)

private def data293_16_cert : {o : Record // Valid o} :=
  ⟨data293_16, finish data293_16 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_16_s0.property data293_16_s1.property) data293_16_s2.property) data293_16_s3.property) data293_16_s4.property) (by decide +kernel)⟩

private def data293_17_s0 : {v : ℕ // Piece 48076088562799171875 7530602067982744632 2147483648 15164080150491172467 v} :=
  ⟨0, certify 48076088562799171875 7530602067982744632 2147483648 15164080150491172467 0 (by decide +kernel)⟩

private def data293_17_s1 : {v : ℕ // Piece 48076088562799171875 15164080150491172467 2147483648 28393310537880132852 v} :=
  ⟨1, certify 48076088562799171875 15164080150491172467 2147483648 28393310537880132852 1 (by decide +kernel)⟩

private def data293_17_s2 : {v : ℕ // Piece 48076088562799171875 28393310537880132852 2147483648 39865565256344199162 v} :=
  ⟨1, certify 48076088562799171875 28393310537880132852 2147483648 39865565256344199162 1 (by decide +kernel)⟩

private def data293_17_s3 : {v : ℕ // Piece 48076088562799171875 39865565256344199162 2147483648 3501166401900896022 v} :=
  ⟨0, certify 48076088562799171875 39865565256344199162 2147483648 3501166401900896022 0 (by decide +kernel)⟩

private def data293_17_s4 : {v : ℕ // Piece 48076088562799171875 3501166401900896022 407129961 1610959988363678694 v} :=
  ⟨0, certify 48076088562799171875 3501166401900896022 407129961 1610959988363678694 0 (by decide +kernel)⟩

private def data293_17 : Record := (48076088562799171875, 7530602067982744632, 8997064553, 1610959988363678694, 0)

private def data293_17_cert : {o : Record // Valid o} :=
  ⟨data293_17, finish data293_17 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_17_s0.property data293_17_s1.property) data293_17_s2.property) data293_17_s3.property) data293_17_s4.property) (by decide +kernel)⟩

private def data293_18_s0 : {v : ℕ // Piece 48076088562799171875 38661572613292646499 2147483648 12384660302333894844 v} :=
  ⟨1, certify 48076088562799171875 38661572613292646499 2147483648 12384660302333894844 1 (by decide +kernel)⟩

private def data293_18_s1 : {v : ℕ // Piece 48076088562799171875 12384660302333894844 2147483648 27989895913039429164 v} :=
  ⟨0, certify 48076088562799171875 12384660302333894844 2147483648 27989895913039429164 0 (by decide +kernel)⟩

private def data293_18_s2 : {v : ℕ // Piece 48076088562799171875 27989895913039429164 2147483648 44993988002615163084 v} :=
  ⟨0, certify 48076088562799171875 27989895913039429164 2147483648 44993988002615163084 0 (by decide +kernel)⟩

private def data293_18_s3 : {v : ℕ // Piece 48076088562799171875 44993988002615163084 2147483648 47621892178639090854 v} :=
  ⟨0, certify 48076088562799171875 44993988002615163084 2147483648 47621892178639090854 0 (by decide +kernel)⟩

private def data293_18_s4 : {v : ℕ // Piece 48076088562799171875 47621892178639090854 407129961 5020752707507056383 v} :=
  ⟨0, certify 48076088562799171875 47621892178639090854 407129961 5020752707507056383 0 (by decide +kernel)⟩

private def data293_18 : Record := (48076088562799171875, 38661572613292646499, 8997064553, 5020752707507056383, 1)

private def data293_18_cert : {o : Record // Valid o} :=
  ⟨data293_18, finish data293_18 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_18_s0.property data293_18_s1.property) data293_18_s2.property) data293_18_s3.property) data293_18_s4.property) (by decide +kernel)⟩

private def data293_19_s0 : {v : ℕ // Piece 48076088562799171875 4610193025193872668 2147483648 7316780483457857583 v} :=
  ⟨0, certify 48076088562799171875 4610193025193872668 2147483648 7316780483457857583 0 (by decide +kernel)⟩

private def data293_19_s1 : {v : ℕ // Piece 48076088562799171875 7316780483457857583 2147483648 29877654584426239323 v} :=
  ⟨1, certify 48076088562799171875 7316780483457857583 2147483648 29877654584426239323 1 (by decide +kernel)⟩

private def data293_19_s2 : {v : ℕ // Piece 48076088562799171875 29877654584426239323 2147483648 30140988384029825763 v} :=
  ⟨0, certify 48076088562799171875 29877654584426239323 2147483648 30140988384029825763 0 (by decide +kernel)⟩

private def data293_19_s3 : {v : ℕ // Piece 48076088562799171875 30140988384029825763 2147483648 38419795121269942278 v} :=
  ⟨0, certify 48076088562799171875 30140988384029825763 2147483648 38419795121269942278 0 (by decide +kernel)⟩

private def data293_19_s4 : {v : ℕ // Piece 48076088562799171875 38419795121269942278 407129961 19483363936708511031 v} :=
  ⟨0, certify 48076088562799171875 38419795121269942278 407129961 19483363936708511031 0 (by decide +kernel)⟩

private def data293_19 : Record := (48076088562799171875, 4610193025193872668, 8997064553, 19483363936708511031, 1)

private def data293_19_cert : {o : Record // Valid o} :=
  ⟨data293_19, finish data293_19 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_19_s0.property data293_19_s1.property) data293_19_s2.property) data293_19_s3.property) data293_19_s4.property) (by decide +kernel)⟩

private def data293_20_s0 : {v : ℕ // Piece 48076088562799171875 5268755100243274650 2147483648 28480546770387929775 v} :=
  ⟨1, certify 48076088562799171875 5268755100243274650 2147483648 28480546770387929775 1 (by decide +kernel)⟩

private def data293_20_s1 : {v : ℕ // Piece 48076088562799171875 28480546770387929775 2147483648 1070889998706848025 v} :=
  ⟨0, certify 48076088562799171875 28480546770387929775 2147483648 1070889998706848025 0 (by decide +kernel)⟩

private def data293_20_s2 : {v : ℕ // Piece 48076088562799171875 1070889998706848025 2147483648 11415801550122188775 v} :=
  ⟨1, certify 48076088562799171875 1070889998706848025 2147483648 11415801550122188775 1 (by decide +kernel)⟩

private def data293_20_s3 : {v : ℕ // Piece 48076088562799171875 11415801550122188775 2147483648 33033626286753798900 v} :=
  ⟨1, certify 48076088562799171875 11415801550122188775 2147483648 33033626286753798900 1 (by decide +kernel)⟩

private def data293_20_s4 : {v : ℕ // Piece 48076088562799171875 33033626286753798900 407129961 32286507755342218425 v} :=
  ⟨0, certify 48076088562799171875 33033626286753798900 407129961 32286507755342218425 0 (by decide +kernel)⟩

private def data293_20 : Record := (48076088562799171875, 5268755100243274650, 8997064553, 32286507755342218425, 1)

private def data293_20_cert : {o : Record // Valid o} :=
  ⟨data293_20, finish data293_20 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_20_s0.property data293_20_s1.property) data293_20_s2.property) data293_20_s3.property) data293_20_s4.property) (by decide +kernel)⟩

private def data293_21_s0 : {v : ℕ // Piece 48076088562799171875 7087530247699549500 2147483648 7071004515509284500 v} :=
  ⟨0, certify 48076088562799171875 7087530247699549500 2147483648 7071004515509284500 0 (by decide +kernel)⟩

private def data293_21_s1 : {v : ℕ // Piece 48076088562799171875 7071004515509284500 2147483648 47585764613615241375 v} :=
  ⟨1, certify 48076088562799171875 7071004515509284500 2147483648 47585764613615241375 1 (by decide +kernel)⟩

private def data293_21_s2 : {v : ℕ // Piece 48076088562799171875 47585764613615241375 2147483648 30011166656079529500 v} :=
  ⟨0, certify 48076088562799171875 47585764613615241375 2147483648 30011166656079529500 0 (by decide +kernel)⟩

private def data293_21_s3 : {v : ℕ // Piece 48076088562799171875 30011166656079529500 2147483648 18627325574838523875 v} :=
  ⟨1, certify 48076088562799171875 30011166656079529500 2147483648 18627325574838523875 1 (by decide +kernel)⟩

private def data293_21_s4 : {v : ℕ // Piece 48076088562799171875 18627325574838523875 407129961 36161652220108760250 v} :=
  ⟨1, certify 48076088562799171875 18627325574838523875 407129961 36161652220108760250 1 (by decide +kernel)⟩

private def data293_21 : Record := (48076088562799171875, 7087530247699549500, 8997064553, 36161652220108760250, 1)

private def data293_21_cert : {o : Record // Valid o} :=
  ⟨data293_21, finish data293_21 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_21_s0.property data293_21_s1.property) data293_21_s2.property) data293_21_s3.property) data293_21_s4.property) (by decide +kernel)⟩

private def data293_22_s0 : {v : ℕ // Piece 48076088562799171875 36388715551402213125 2147483648 23758304152131950625 v} :=
  ⟨0, certify 48076088562799171875 36388715551402213125 2147483648 23758304152131950625 0 (by decide +kernel)⟩

private def data293_22_s1 : {v : ℕ // Piece 48076088562799171875 23758304152131950625 2147483648 36481083378276875625 v} :=
  ⟨0, certify 48076088562799171875 23758304152131950625 2147483648 36481083378276875625 0 (by decide +kernel)⟩

private def data293_22_s2 : {v : ℕ // Piece 48076088562799171875 36481083378276875625 2147483648 8727628238653550625 v} :=
  ⟨0, certify 48076088562799171875 36481083378276875625 2147483648 8727628238653550625 0 (by decide +kernel)⟩

private def data293_22_s3 : {v : ℕ // Piece 48076088562799171875 8727628238653550625 2147483648 12805363467023085000 v} :=
  ⟨1, certify 48076088562799171875 8727628238653550625 2147483648 12805363467023085000 1 (by decide +kernel)⟩

private def data293_22_s4 : {v : ℕ // Piece 48076088562799171875 12805363467023085000 407129961 30520327314851482500 v} :=
  ⟨0, certify 48076088562799171875 12805363467023085000 407129961 30520327314851482500 0 (by decide +kernel)⟩

private def data293_22 : Record := (48076088562799171875, 36388715551402213125, 8997064553, 30520327314851482500, 1)

private def data293_22_cert : {o : Record // Valid o} :=
  ⟨data293_22, finish data293_22 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_22_s0.property data293_22_s1.property) data293_22_s2.property) data293_22_s3.property) data293_22_s4.property) (by decide +kernel)⟩

private def data293_23_s0 : {v : ℕ // Piece 48076088562799171875 5819851870511332500 2147483648 23404819396772323125 v} :=
  ⟨0, certify 48076088562799171875 5819851870511332500 2147483648 23404819396772323125 0 (by decide +kernel)⟩

private def data293_23_s1 : {v : ℕ // Piece 48076088562799171875 23404819396772323125 2147483648 25874389972924329375 v} :=
  ⟨1, certify 48076088562799171875 23404819396772323125 2147483648 25874389972924329375 1 (by decide +kernel)⟩

private def data293_23_s2 : {v : ℕ // Piece 48076088562799171875 25874389972924329375 2147483648 34914767345076898125 v} :=
  ⟨1, certify 48076088562799171875 25874389972924329375 2147483648 34914767345076898125 1 (by decide +kernel)⟩

private def data293_23_s3 : {v : ℕ // Piece 48076088562799171875 34914767345076898125 2147483648 22989843765549045000 v} :=
  ⟨1, certify 48076088562799171875 34914767345076898125 2147483648 22989843765549045000 1 (by decide +kernel)⟩

private def data293_23_s4 : {v : ℕ // Piece 48076088562799171875 22989843765549045000 407129961 9868706842348777500 v} :=
  ⟨1, certify 48076088562799171875 22989843765549045000 407129961 9868706842348777500 1 (by decide +kernel)⟩

private def data293_23 : Record := (48076088562799171875, 5819851870511332500, 8997064553, 9868706842348777500, 0)

private def data293_23_cert : {o : Record // Valid o} :=
  ⟨data293_23, finish data293_23 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_23_s0.property data293_23_s1.property) data293_23_s2.property) data293_23_s3.property) data293_23_s4.property) (by decide +kernel)⟩

private def data293_24_s0 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data293_24_s1 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 2147483648 18490803293384296875 0 (by decide +kernel)⟩

private def data293_24_s2 : {v : ℕ // Piece 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 v} :=
  ⟨1, certify 48076088562799171875 18490803293384296875 2147483648 22188963952061156250 1 (by decide +kernel)⟩

private def data293_24_s3 : {v : ℕ // Piece 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 v} :=
  ⟨1, certify 48076088562799171875 22188963952061156250 2147483648 7396321317353718750 1 (by decide +kernel)⟩

private def data293_24_s4 : {v : ℕ // Piece 48076088562799171875 7396321317353718750 407129961 36981606586768593750 v} :=
  ⟨0, certify 48076088562799171875 7396321317353718750 407129961 36981606586768593750 0 (by decide +kernel)⟩

private def data293_24 : Record := (48076088562799171875, 22188963952061156250, 8997064553, 36981606586768593750, 1)

private def data293_24_cert : {o : Record // Valid o} :=
  ⟨data293_24, finish data293_24 (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) (join (d := 48076088562799171875) (by decide) data293_24_s0.property data293_24_s1.property) data293_24_s2.property) data293_24_s3.property) data293_24_s4.property) (by decide +kernel)⟩


private def runs293 : List Record := [data293_0, data293_1, data293_2, data293_3, data293_4, data293_5, data293_6, data293_7, data293_8, data293_9, data293_10, data293_11, data293_12, data293_13, data293_14, data293_15, data293_16, data293_17, data293_18, data293_19, data293_20, data293_21, data293_22, data293_23, data293_24]

private lemma cert293 : ∀ o ∈ runs293, Valid o :=
  valid_cons (o := data293_0) data293_0_cert.property (
    valid_cons (o := data293_1) data293_1_cert.property (
    valid_cons (o := data293_2) data293_2_cert.property (
    valid_cons (o := data293_3) data293_3_cert.property (
    valid_cons (o := data293_4) data293_4_cert.property (
    valid_cons (o := data293_5) data293_5_cert.property (
    valid_cons (o := data293_6) data293_6_cert.property (
    valid_cons (o := data293_7) data293_7_cert.property (
    valid_cons (o := data293_8) data293_8_cert.property (
    valid_cons (o := data293_9) data293_9_cert.property (
    valid_cons (o := data293_10) data293_10_cert.property (
    valid_cons (o := data293_11) data293_11_cert.property (
    valid_cons (o := data293_12) data293_12_cert.property (
    valid_cons (o := data293_13) data293_13_cert.property (
    valid_cons (o := data293_14) data293_14_cert.property (
    valid_cons (o := data293_15) data293_15_cert.property (
    valid_cons (o := data293_16) data293_16_cert.property (
    valid_cons (o := data293_17) data293_17_cert.property (
    valid_cons (o := data293_18) data293_18_cert.property (
    valid_cons (o := data293_19) data293_19_cert.property (
    valid_cons (o := data293_20) data293_20_cert.property (
    valid_cons (o := data293_21) data293_21_cert.property (
    valid_cons (o := data293_22) data293_22_cert.property (
    valid_cons (o := data293_23) data293_23_cert.property (
    valid_cons (o := data293_24) data293_24_cert.property (
    valid_empty)))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row293 : Covered 293 26 225225 :=
  col26 293 (by decide) runs293 [0, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert293 (by decide +kernel)

private def data295_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data295_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data295_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data295_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2147483648 2757232345826985646 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 2147483648 2757232345826985646 0 (by decide +kernel)⟩

private def data295_0_s4 : {v : ℕ // Piece 3698160658676859375 2757232345826985646 468365961 512127116230041617 v} :=
  ⟨1, certify 3698160658676859375 2757232345826985646 468365961 512127116230041617 1 (by decide +kernel)⟩

private def data295_0 : Record := (3698160658676859375, 1, 9058300553, 512127116230041617, 1)

private def data295_0_cert : {o : Record // Valid o} :=
  ⟨data295_0, finish data295_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_0_s0.property data295_0_s1.property) data295_0_s2.property) data295_0_s3.property) data295_0_s4.property) (by decide +kernel)⟩

private def data295_1_s0 : {v : ℕ // Piece 3698160658676859375 90093536363130032 2147483648 298641963670957367 v} :=
  ⟨1, certify 3698160658676859375 90093536363130032 2147483648 298641963670957367 1 (by decide +kernel)⟩

private def data295_1_s1 : {v : ℕ // Piece 3698160658676859375 298641963670957367 2147483648 3644913856704349127 v} :=
  ⟨1, certify 3698160658676859375 298641963670957367 2147483648 3644913856704349127 1 (by decide +kernel)⟩

private def data295_1_s2 : {v : ℕ // Piece 3698160658676859375 3644913856704349127 2147483648 3494905653864147437 v} :=
  ⟨1, certify 3698160658676859375 3644913856704349127 2147483648 3494905653864147437 1 (by decide +kernel)⟩

private def data295_1_s3 : {v : ℕ // Piece 3698160658676859375 3494905653864147437 2147483648 1426197513313989422 v} :=
  ⟨1, certify 3698160658676859375 3494905653864147437 2147483648 1426197513313989422 1 (by decide +kernel)⟩

private def data295_1_s4 : {v : ℕ // Piece 3698160658676859375 1426197513313989422 468365961 340143588126869869 v} :=
  ⟨1, certify 3698160658676859375 1426197513313989422 468365961 340143588126869869 1 (by decide +kernel)⟩

private def data295_1 : Record := (3698160658676859375, 90093536363130032, 9058300553, 340143588126869869, 1)

private def data295_1_cert : {o : Record // Valid o} :=
  ⟨data295_1, finish data295_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_1_s0.property data295_1_s1.property) data295_1_s2.property) data295_1_s3.property) data295_1_s4.property) (by decide +kernel)⟩

private def data295_2_s0 : {v : ℕ // Piece 3698160658676859375 715553893725154424 2147483648 1892293739397299894 v} :=
  ⟨1, certify 3698160658676859375 715553893725154424 2147483648 1892293739397299894 1 (by decide +kernel)⟩

private def data295_2_s1 : {v : ℕ // Piece 3698160658676859375 1892293739397299894 2147483648 704805399732129464 v} :=
  ⟨0, certify 3698160658676859375 1892293739397299894 2147483648 704805399732129464 0 (by decide +kernel)⟩

private def data295_2_s2 : {v : ℕ // Piece 3698160658676859375 704805399732129464 2147483648 2595102996738844259 v} :=
  ⟨0, certify 3698160658676859375 704805399732129464 2147483648 2595102996738844259 0 (by decide +kernel)⟩

private def data295_2_s3 : {v : ℕ // Piece 3698160658676859375 2595102996738844259 2147483648 676114936984804154 v} :=
  ⟨1, certify 3698160658676859375 2595102996738844259 2147483648 676114936984804154 1 (by decide +kernel)⟩

private def data295_2_s4 : {v : ℕ // Piece 3698160658676859375 676114936984804154 468365961 704602569554147983 v} :=
  ⟨0, certify 3698160658676859375 676114936984804154 468365961 704602569554147983 0 (by decide +kernel)⟩

private def data295_2 : Record := (3698160658676859375, 715553893725154424, 9058300553, 704602569554147983, 0)

private def data295_2_cert : {o : Record // Valid o} :=
  ⟨data295_2, finish data295_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_2_s0.property data295_2_s1.property) data295_2_s2.property) data295_2_s3.property) data295_2_s4.property) (by decide +kernel)⟩

private def data295_3_s0 : {v : ℕ // Piece 3698160658676859375 1817199848678734393 2147483648 276935315211967933 v} :=
  ⟨1, certify 3698160658676859375 1817199848678734393 2147483648 276935315211967933 1 (by decide +kernel)⟩

private def data295_3_s1 : {v : ℕ // Piece 3698160658676859375 276935315211967933 2147483648 1343291288278244548 v} :=
  ⟨1, certify 3698160658676859375 276935315211967933 2147483648 1343291288278244548 1 (by decide +kernel)⟩

private def data295_3_s2 : {v : ℕ // Piece 3698160658676859375 1343291288278244548 2147483648 2926840595471259613 v} :=
  ⟨0, certify 3698160658676859375 1343291288278244548 2147483648 2926840595471259613 0 (by decide +kernel)⟩

private def data295_3_s3 : {v : ℕ // Piece 3698160658676859375 2926840595471259613 2147483648 2985525576563944753 v} :=
  ⟨0, certify 3698160658676859375 2926840595471259613 2147483648 2985525576563944753 0 (by decide +kernel)⟩

private def data295_3_s4 : {v : ℕ // Piece 3698160658676859375 2985525576563944753 468365961 3068280589242545981 v} :=
  ⟨0, certify 3698160658676859375 2985525576563944753 468365961 3068280589242545981 0 (by decide +kernel)⟩

private def data295_3 : Record := (3698160658676859375, 1817199848678734393, 9058300553, 3068280589242545981, 0)

private def data295_3_cert : {o : Record // Valid o} :=
  ⟨data295_3, finish data295_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_3_s0.property data295_3_s1.property) data295_3_s2.property) data295_3_s3.property) data295_3_s4.property) (by decide +kernel)⟩

private def data295_4_s0 : {v : ℕ // Piece 3698160658676859375 2949176528190250221 2147483648 700819923389098476 v} :=
  ⟨0, certify 3698160658676859375 2949176528190250221 2147483648 700819923389098476 0 (by decide +kernel)⟩

private def data295_4_s1 : {v : ℕ // Piece 3698160658676859375 700819923389098476 2147483648 8596734195643131 v} :=
  ⟨1, certify 3698160658676859375 700819923389098476 2147483648 8596734195643131 1 (by decide +kernel)⟩

private def data295_4_s2 : {v : ℕ // Piece 3698160658676859375 8596734195643131 2147483648 1676076568700254311 v} :=
  ⟨0, certify 3698160658676859375 8596734195643131 2147483648 1676076568700254311 0 (by decide +kernel)⟩

private def data295_4_s3 : {v : ℕ // Piece 3698160658676859375 1676076568700254311 2147483648 353107037896484016 v} :=
  ⟨0, certify 3698160658676859375 1676076568700254311 2147483648 353107037896484016 0 (by decide +kernel)⟩

private def data295_4_s4 : {v : ℕ // Piece 3698160658676859375 353107037896484016 468365961 1267057214410712982 v} :=
  ⟨0, certify 3698160658676859375 353107037896484016 468365961 1267057214410712982 0 (by decide +kernel)⟩

private def data295_4 : Record := (3698160658676859375, 2949176528190250221, 9058300553, 1267057214410712982, 1)

private def data295_4_cert : {o : Record // Valid o} :=
  ⟨data295_4, finish data295_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_4_s0.property data295_4_s1.property) data295_4_s2.property) data295_4_s3.property) data295_4_s4.property) (by decide +kernel)⟩

private def data295_5_s0 : {v : ℕ // Piece 3698160658676859375 2716924421935398372 2147483648 493452280536487782 v} :=
  ⟨0, certify 3698160658676859375 2716924421935398372 2147483648 493452280536487782 0 (by decide +kernel)⟩

private def data295_5_s1 : {v : ℕ // Piece 3698160658676859375 493452280536487782 2147483648 2917938452867750742 v} :=
  ⟨1, certify 3698160658676859375 493452280536487782 2147483648 2917938452867750742 1 (by decide +kernel)⟩

private def data295_5_s2 : {v : ℕ // Piece 3698160658676859375 2917938452867750742 2147483648 3449413113276662502 v} :=
  ⟨1, certify 3698160658676859375 2917938452867750742 2147483648 3449413113276662502 1 (by decide +kernel)⟩

private def data295_5_s3 : {v : ℕ // Piece 3698160658676859375 3449413113276662502 2147483648 1150013836802690187 v} :=
  ⟨1, certify 3698160658676859375 3449413113276662502 2147483648 1150013836802690187 1 (by decide +kernel)⟩

private def data295_5_s4 : {v : ℕ // Piece 3698160658676859375 1150013836802690187 468365961 139978568383625649 v} :=
  ⟨0, certify 3698160658676859375 1150013836802690187 468365961 139978568383625649 0 (by decide +kernel)⟩

private def data295_5 : Record := (3698160658676859375, 2716924421935398372, 9058300553, 139978568383625649, 1)

private def data295_5_cert : {o : Record // Valid o} :=
  ⟨data295_5, finish data295_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_5_s0.property data295_5_s1.property) data295_5_s2.property) data295_5_s3.property) data295_5_s4.property) (by decide +kernel)⟩

private def data295_6_s0 : {v : ℕ // Piece 3698160658676859375 2990232439242258304 2147483648 1530234789562112674 v} :=
  ⟨0, certify 3698160658676859375 2990232439242258304 2147483648 1530234789562112674 0 (by decide +kernel)⟩

private def data295_6_s1 : {v : ℕ // Piece 3698160658676859375 1530234789562112674 2147483648 2971106542495505644 v} :=
  ⟨1, certify 3698160658676859375 1530234789562112674 2147483648 2971106542495505644 1 (by decide +kernel)⟩

private def data295_6_s2 : {v : ℕ // Piece 3698160658676859375 2971106542495505644 2147483648 3027354085808445214 v} :=
  ⟨0, certify 3698160658676859375 2971106542495505644 2147483648 3027354085808445214 0 (by decide +kernel)⟩

private def data295_6_s3 : {v : ℕ // Piece 3698160658676859375 3027354085808445214 2147483648 1577642312435226259 v} :=
  ⟨0, certify 3698160658676859375 3027354085808445214 2147483648 1577642312435226259 0 (by decide +kernel)⟩

private def data295_6_s4 : {v : ℕ // Piece 3698160658676859375 1577642312435226259 468365961 1809139736830978193 v} :=
  ⟨1, certify 3698160658676859375 1577642312435226259 468365961 1809139736830978193 1 (by decide +kernel)⟩

private def data295_6 : Record := (3698160658676859375, 2990232439242258304, 9058300553, 1809139736830978193, 0)

private def data295_6_cert : {o : Record // Valid o} :=
  ⟨data295_6, finish data295_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_6_s0.property data295_6_s1.property) data295_6_s2.property) data295_6_s3.property) data295_6_s4.property) (by decide +kernel)⟩

private def data295_7_s0 : {v : ℕ // Piece 3698160658676859375 1681049724662296928 2147483648 1912735656845757143 v} :=
  ⟨0, certify 3698160658676859375 1681049724662296928 2147483648 1912735656845757143 0 (by decide +kernel)⟩

private def data295_7_s1 : {v : ℕ // Piece 3698160658676859375 1912735656845757143 2147483648 3367086543671235683 v} :=
  ⟨1, certify 3698160658676859375 1912735656845757143 2147483648 3367086543671235683 1 (by decide +kernel)⟩

private def data295_7_s2 : {v : ℕ // Piece 3698160658676859375 3367086543671235683 2147483648 2588677863683622923 v} :=
  ⟨1, certify 3698160658676859375 3367086543671235683 2147483648 2588677863683622923 1 (by decide +kernel)⟩

private def data295_7_s3 : {v : ℕ // Piece 3698160658676859375 2588677863683622923 2147483648 283304906212723613 v} :=
  ⟨0, certify 3698160658676859375 2588677863683622923 2147483648 283304906212723613 0 (by decide +kernel)⟩

private def data295_7_s4 : {v : ℕ // Piece 3698160658676859375 283304906212723613 468365961 2313289081302736951 v} :=
  ⟨0, certify 3698160658676859375 283304906212723613 468365961 2313289081302736951 0 (by decide +kernel)⟩

private def data295_7 : Record := (3698160658676859375, 1681049724662296928, 9058300553, 2313289081302736951, 0)

private def data295_7_cert : {o : Record // Valid o} :=
  ⟨data295_7, finish data295_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_7_s0.property data295_7_s1.property) data295_7_s2.property) data295_7_s3.property) data295_7_s4.property) (by decide +kernel)⟩

private def data295_8_s0 : {v : ℕ // Piece 3698160658676859375 1619425171340555981 2147483648 2855287960919996411 v} :=
  ⟨0, certify 3698160658676859375 1619425171340555981 2147483648 2855287960919996411 0 (by decide +kernel)⟩

private def data295_8_s1 : {v : ℕ // Piece 3698160658676859375 2855287960919996411 2147483648 2384127926462495366 v} :=
  ⟨0, certify 3698160658676859375 2855287960919996411 2147483648 2384127926462495366 0 (by decide +kernel)⟩

private def data295_8_s2 : {v : ℕ // Piece 3698160658676859375 2384127926462495366 2147483648 878662913729442971 v} :=
  ⟨0, certify 3698160658676859375 2384127926462495366 2147483648 878662913729442971 0 (by decide +kernel)⟩

private def data295_8_s3 : {v : ℕ // Piece 3698160658676859375 878662913729442971 2147483648 1669363495231917476 v} :=
  ⟨0, certify 3698160658676859375 878662913729442971 2147483648 1669363495231917476 0 (by decide +kernel)⟩

private def data295_8_s4 : {v : ℕ // Piece 3698160658676859375 1669363495231917476 468365961 430644568388323777 v} :=
  ⟨1, certify 3698160658676859375 1669363495231917476 468365961 430644568388323777 1 (by decide +kernel)⟩

private def data295_8 : Record := (3698160658676859375, 1619425171340555981, 9058300553, 430644568388323777, 1)

private def data295_8_cert : {o : Record // Valid o} :=
  ⟨data295_8, finish data295_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_8_s0.property data295_8_s1.property) data295_8_s2.property) data295_8_s3.property) data295_8_s4.property) (by decide +kernel)⟩

private def data295_9_s0 : {v : ℕ // Piece 3698160658676859375 3649052645848641817 2147483648 2743465977488548327 v} :=
  ⟨1, certify 3698160658676859375 3649052645848641817 2147483648 2743465977488548327 1 (by decide +kernel)⟩

private def data295_9_s1 : {v : ℕ // Piece 3698160658676859375 2743465977488548327 2147483648 1338474976138225762 v} :=
  ⟨0, certify 3698160658676859375 2743465977488548327 2147483648 1338474976138225762 0 (by decide +kernel)⟩

private def data295_9_s2 : {v : ℕ // Piece 3698160658676859375 1338474976138225762 2147483648 1447376584582367497 v} :=
  ⟨1, certify 3698160658676859375 1338474976138225762 2147483648 1447376584582367497 1 (by decide +kernel)⟩

private def data295_9_s3 : {v : ℕ // Piece 3698160658676859375 1447376584582367497 2147483648 2885816542816030657 v} :=
  ⟨0, certify 3698160658676859375 1447376584582367497 2147483648 2885816542816030657 0 (by decide +kernel)⟩

private def data295_9_s4 : {v : ℕ // Piece 3698160658676859375 2885816542816030657 468365961 3011437101463013714 v} :=
  ⟨0, certify 3698160658676859375 2885816542816030657 468365961 3011437101463013714 0 (by decide +kernel)⟩

private def data295_9 : Record := (3698160658676859375, 3649052645848641817, 9058300553, 3011437101463013714, 0)

private def data295_9_cert : {o : Record // Valid o} :=
  ⟨data295_9, finish data295_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_9_s0.property data295_9_s1.property) data295_9_s2.property) data295_9_s3.property) data295_9_s4.property) (by decide +kernel)⟩

private def data295_10_s0 : {v : ℕ // Piece 3698160658676859375 3531716855396576169 2147483648 767812867782343989 v} :=
  ⟨0, certify 3698160658676859375 3531716855396576169 2147483648 767812867782343989 0 (by decide +kernel)⟩

private def data295_10_s1 : {v : ℕ // Piece 3698160658676859375 767812867782343989 2147483648 2078107112344691409 v} :=
  ⟨0, certify 3698160658676859375 767812867782343989 2147483648 2078107112344691409 0 (by decide +kernel)⟩

private def data295_10_s2 : {v : ℕ // Piece 3698160658676859375 2078107112344691409 2147483648 417116948723012679 v} :=
  ⟨1, certify 3698160658676859375 2078107112344691409 2147483648 417116948723012679 1 (by decide +kernel)⟩

private def data295_10_s3 : {v : ℕ // Piece 3698160658676859375 417116948723012679 2147483648 653355498038857674 v} :=
  ⟨1, certify 3698160658676859375 417116948723012679 2147483648 653355498038857674 1 (by decide +kernel)⟩

private def data295_10_s4 : {v : ℕ // Piece 3698160658676859375 653355498038857674 468365961 777161074305347148 v} :=
  ⟨1, certify 3698160658676859375 653355498038857674 468365961 777161074305347148 1 (by decide +kernel)⟩

private def data295_10 : Record := (3698160658676859375, 3531716855396576169, 9058300553, 777161074305347148, 1)

private def data295_10_cert : {o : Record // Valid o} :=
  ⟨data295_10, finish data295_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_10_s0.property data295_10_s1.property) data295_10_s2.property) data295_10_s3.property) data295_10_s4.property) (by decide +kernel)⟩

private def data295_11_s0 : {v : ℕ // Piece 3698160658676859375 169114818298199358 2147483648 26247618706546848 v} :=
  ⟨0, certify 3698160658676859375 169114818298199358 2147483648 26247618706546848 0 (by decide +kernel)⟩

private def data295_11_s1 : {v : ℕ // Piece 3698160658676859375 26247618706546848 2147483648 2523807830759368413 v} :=
  ⟨1, certify 3698160658676859375 26247618706546848 2147483648 2523807830759368413 1 (by decide +kernel)⟩

private def data295_11_s2 : {v : ℕ // Piece 3698160658676859375 2523807830759368413 2147483648 796093029727555053 v} :=
  ⟨1, certify 3698160658676859375 2523807830759368413 2147483648 796093029727555053 1 (by decide +kernel)⟩

private def data295_11_s3 : {v : ℕ // Piece 3698160658676859375 796093029727555053 2147483648 1809176022216618393 v} :=
  ⟨0, certify 3698160658676859375 796093029727555053 2147483648 1809176022216618393 0 (by decide +kernel)⟩

private def data295_11_s4 : {v : ℕ // Piece 3698160658676859375 1809176022216618393 468365961 2121580833336478761 v} :=
  ⟨0, certify 3698160658676859375 1809176022216618393 468365961 2121580833336478761 0 (by decide +kernel)⟩

private def data295_11 : Record := (3698160658676859375, 169114818298199358, 9058300553, 2121580833336478761, 0)

private def data295_11_cert : {o : Record // Valid o} :=
  ⟨data295_11, finish data295_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_11_s0.property data295_11_s1.property) data295_11_s2.property) data295_11_s3.property) data295_11_s4.property) (by decide +kernel)⟩

private def data295_12_s0 : {v : ℕ // Piece 3698160658676859375 1129951780239661846 2147483648 119787687616265101 v} :=
  ⟨0, certify 3698160658676859375 1129951780239661846 2147483648 119787687616265101 0 (by decide +kernel)⟩

private def data295_12_s1 : {v : ℕ // Piece 3698160658676859375 119787687616265101 2147483648 949598434246105381 v} :=
  ⟨0, certify 3698160658676859375 119787687616265101 2147483648 949598434246105381 0 (by decide +kernel)⟩

private def data295_12_s2 : {v : ℕ // Piece 3698160658676859375 949598434246105381 2147483648 272379930866615311 v} :=
  ⟨1, certify 3698160658676859375 949598434246105381 2147483648 272379930866615311 1 (by decide +kernel)⟩

private def data295_12_s3 : {v : ℕ // Piece 3698160658676859375 272379930866615311 2147483648 1743120689391721891 v} :=
  ⟨1, certify 3698160658676859375 272379930866615311 2147483648 1743120689391721891 1 (by decide +kernel)⟩

private def data295_12_s4 : {v : ℕ // Piece 3698160658676859375 1743120689391721891 468365961 2863319134594107482 v} :=
  ⟨1, certify 3698160658676859375 1743120689391721891 468365961 2863319134594107482 1 (by decide +kernel)⟩

private def data295_12 : Record := (3698160658676859375, 1129951780239661846, 9058300553, 2863319134594107482, 1)

private def data295_12_cert : {o : Record // Valid o} :=
  ⟨data295_12, finish data295_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_12_s0.property data295_12_s1.property) data295_12_s2.property) data295_12_s3.property) data295_12_s4.property) (by decide +kernel)⟩

private def data295_13_s0 : {v : ℕ // Piece 3698160658676859375 1364775679651636247 2147483648 484773151085283782 v} :=
  ⟨1, certify 3698160658676859375 1364775679651636247 2147483648 484773151085283782 1 (by decide +kernel)⟩

private def data295_13_s1 : {v : ℕ // Piece 3698160658676859375 484773151085283782 2147483648 1261921308949145492 v} :=
  ⟨0, certify 3698160658676859375 484773151085283782 2147483648 1261921308949145492 0 (by decide +kernel)⟩

private def data295_13_s2 : {v : ℕ // Piece 3698160658676859375 1261921308949145492 2147483648 2665956465573681002 v} :=
  ⟨0, certify 3698160658676859375 1261921308949145492 2147483648 2665956465573681002 0 (by decide +kernel)⟩

private def data295_13_s3 : {v : ℕ // Piece 3698160658676859375 2665956465573681002 2147483648 2136599618195326187 v} :=
  ⟨1, certify 3698160658676859375 2665956465573681002 2147483648 2136599618195326187 1 (by decide +kernel)⟩

private def data295_13_s4 : {v : ℕ // Piece 3698160658676859375 2136599618195326187 468365961 2883447495713332024 v} :=
  ⟨0, certify 3698160658676859375 2136599618195326187 468365961 2883447495713332024 0 (by decide +kernel)⟩

private def data295_13 : Record := (3698160658676859375, 1364775679651636247, 9058300553, 2883447495713332024, 0)

private def data295_13_cert : {o : Record // Valid o} :=
  ⟨data295_13, finish data295_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_13_s0.property data295_13_s1.property) data295_13_s2.property) data295_13_s3.property) data295_13_s4.property) (by decide +kernel)⟩

private def data295_14_s0 : {v : ℕ // Piece 3698160658676859375 2343199172761512554 2147483648 899871254317650674 v} :=
  ⟨0, certify 3698160658676859375 2343199172761512554 2147483648 899871254317650674 0 (by decide +kernel)⟩

private def data295_14_s1 : {v : ℕ // Piece 3698160658676859375 899871254317650674 2147483648 1046604917783855519 v} :=
  ⟨1, certify 3698160658676859375 899871254317650674 2147483648 1046604917783855519 1 (by decide +kernel)⟩

private def data295_14_s2 : {v : ℕ // Piece 3698160658676859375 1046604917783855519 2147483648 3348423675670025714 v} :=
  ⟨0, certify 3698160658676859375 1046604917783855519 2147483648 3348423675670025714 0 (by decide +kernel)⟩

private def data295_14_s3 : {v : ℕ // Piece 3698160658676859375 3348423675670025714 2147483648 2851453207411440509 v} :=
  ⟨1, certify 3698160658676859375 3348423675670025714 2147483648 2851453207411440509 1 (by decide +kernel)⟩

private def data295_14_s4 : {v : ℕ // Piece 3698160658676859375 2851453207411440509 468365961 3564921562261756693 v} :=
  ⟨1, certify 3698160658676859375 2851453207411440509 468365961 3564921562261756693 1 (by decide +kernel)⟩

private def data295_14 : Record := (3698160658676859375, 2343199172761512554, 9058300553, 3564921562261756693, 1)

private def data295_14_cert : {o : Record // Valid o} :=
  ⟨data295_14, finish data295_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_14_s0.property data295_14_s1.property) data295_14_s2.property) data295_14_s3.property) data295_14_s4.property) (by decide +kernel)⟩

private def data295_15_s0 : {v : ℕ // Piece 3698160658676859375 3475138427102947303 2147483648 2004305198139371893 v} :=
  ⟨1, certify 3698160658676859375 3475138427102947303 2147483648 2004305198139371893 1 (by decide +kernel)⟩

private def data295_15_s1 : {v : ℕ // Piece 3698160658676859375 2004305198139371893 2147483648 2609078625256886683 v} :=
  ⟨0, certify 3698160658676859375 2004305198139371893 2147483648 2609078625256886683 0 (by decide +kernel)⟩

private def data295_15_s2 : {v : ℕ // Piece 3698160658676859375 2609078625256886683 2147483648 1279793164722194548 v} :=
  ⟨1, certify 3698160658676859375 2609078625256886683 2147483648 1279793164722194548 1 (by decide +kernel)⟩

private def data295_15_s3 : {v : ℕ // Piece 3698160658676859375 1279793164722194548 2147483648 2497160999063897113 v} :=
  ⟨0, certify 3698160658676859375 1279793164722194548 2147483648 2497160999063897113 0 (by decide +kernel)⟩

private def data295_15_s4 : {v : ℕ // Piece 3698160658676859375 2497160999063897113 468365961 188831919622565201 v} :=
  ⟨0, certify 3698160658676859375 2497160999063897113 468365961 188831919622565201 0 (by decide +kernel)⟩

private def data295_15 : Record := (3698160658676859375, 3475138427102947303, 9058300553, 188831919622565201, 0)

private def data295_15_cert : {o : Record // Valid o} :=
  ⟨data295_15, finish data295_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_15_s0.property data295_15_s1.property) data295_15_s2.property) data295_15_s3.property) data295_15_s4.property) (by decide +kernel)⟩

private def data295_16_s0 : {v : ℕ // Piece 3698160658676859375 3419426614828903101 2147483648 1111174668680256 v} :=
  ⟨1, certify 3698160658676859375 3419426614828903101 2147483648 1111174668680256 1 (by decide +kernel)⟩

private def data295_16_s1 : {v : ℕ // Piece 3698160658676859375 1111174668680256 2147483648 2829544072608405186 v} :=
  ⟨0, certify 3698160658676859375 1111174668680256 2147483648 2829544072608405186 0 (by decide +kernel)⟩

private def data295_16_s2 : {v : ℕ // Piece 3698160658676859375 2829544072608405186 2147483648 3559173513955254891 v} :=
  ⟨0, certify 3698160658676859375 2829544072608405186 2147483648 3559173513955254891 0 (by decide +kernel)⟩

private def data295_16_s3 : {v : ℕ // Piece 3698160658676859375 3559173513955254891 2147483648 1803763101217825746 v} :=
  ⟨1, certify 3698160658676859375 3559173513955254891 2147483648 1803763101217825746 1 (by decide +kernel)⟩

private def data295_16_s4 : {v : ℕ // Piece 3698160658676859375 1803763101217825746 468365961 490327218632807442 v} :=
  ⟨0, certify 3698160658676859375 1803763101217825746 468365961 490327218632807442 0 (by decide +kernel)⟩

private def data295_16 : Record := (3698160658676859375, 3419426614828903101, 9058300553, 490327218632807442, 0)

private def data295_16_cert : {o : Record // Valid o} :=
  ⟨data295_16, finish data295_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_16_s0.property data295_16_s1.property) data295_16_s2.property) data295_16_s3.property) data295_16_s4.property) (by decide +kernel)⟩

private def data295_17_s0 : {v : ℕ // Piece 3698160658676859375 3540491885296702782 2147483648 2454901399060790742 v} :=
  ⟨1, certify 3698160658676859375 3540491885296702782 2147483648 2454901399060790742 1 (by decide +kernel)⟩

private def data295_17_s1 : {v : ℕ // Piece 3698160658676859375 2454901399060790742 2147483648 2488261996195371252 v} :=
  ⟨1, certify 3698160658676859375 2454901399060790742 2147483648 2488261996195371252 1 (by decide +kernel)⟩

private def data295_17_s2 : {v : ℕ // Piece 3698160658676859375 2488261996195371252 2147483648 294332797765645812 v} :=
  ⟨1, certify 3698160658676859375 2488261996195371252 2147483648 294332797765645812 1 (by decide +kernel)⟩

private def data295_17_s3 : {v : ℕ // Piece 3698160658676859375 294332797765645812 2147483648 1665647819033501547 v} :=
  ⟨0, certify 3698160658676859375 294332797765645812 2147483648 1665647819033501547 0 (by decide +kernel)⟩

private def data295_17_s4 : {v : ℕ // Piece 3698160658676859375 1665647819033501547 468365961 3427673046861037869 v} :=
  ⟨0, certify 3698160658676859375 1665647819033501547 468365961 3427673046861037869 0 (by decide +kernel)⟩

private def data295_17 : Record := (3698160658676859375, 3540491885296702782, 9058300553, 3427673046861037869, 1)

private def data295_17_cert : {o : Record // Valid o} :=
  ⟨data295_17, finish data295_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_17_s0.property data295_17_s1.property) data295_17_s2.property) data295_17_s3.property) data295_17_s4.property) (by decide +kernel)⟩

private def data295_18_s0 : {v : ℕ // Piece 3698160658676859375 2735503741987820424 2147483648 2583201278104649019 v} :=
  ⟨0, certify 3698160658676859375 2735503741987820424 2147483648 2583201278104649019 0 (by decide +kernel)⟩

private def data295_18_s1 : {v : ℕ // Piece 3698160658676859375 2583201278104649019 2147483648 2861218275806155464 v} :=
  ⟨0, certify 3698160658676859375 2583201278104649019 2147483648 2861218275806155464 0 (by decide +kernel)⟩

private def data295_18_s2 : {v : ℕ // Piece 3698160658676859375 2861218275806155464 2147483648 2643098272755556509 v} :=
  ⟨0, certify 3698160658676859375 2861218275806155464 2147483648 2643098272755556509 0 (by decide +kernel)⟩

private def data295_18_s3 : {v : ℕ // Piece 3698160658676859375 2643098272755556509 2147483648 3536173686222946404 v} :=
  ⟨0, certify 3698160658676859375 2643098272755556509 2147483648 3536173686222946404 0 (by decide +kernel)⟩

private def data295_18_s4 : {v : ℕ // Piece 3698160658676859375 3536173686222946404 468365961 2600967298013101233 v} :=
  ⟨0, certify 3698160658676859375 3536173686222946404 468365961 2600967298013101233 0 (by decide +kernel)⟩

private def data295_18 : Record := (3698160658676859375, 2735503741987820424, 9058300553, 2600967298013101233, 0)

private def data295_18_cert : {o : Record // Valid o} :=
  ⟨data295_18, finish data295_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_18_s0.property data295_18_s1.property) data295_18_s2.property) data295_18_s3.property) data295_18_s4.property) (by decide +kernel)⟩

private def data295_19_s0 : {v : ℕ // Piece 3698160658676859375 3482222385050115768 2147483648 70889718419978058 v} :=
  ⟨1, certify 3698160658676859375 3482222385050115768 2147483648 70889718419978058 1 (by decide +kernel)⟩

private def data295_19_s1 : {v : ℕ // Piece 3698160658676859375 70889718419978058 2147483648 572404947921277173 v} :=
  ⟨1, certify 3698160658676859375 70889718419978058 2147483648 572404947921277173 1 (by decide +kernel)⟩

private def data295_19_s2 : {v : ℕ // Piece 3698160658676859375 572404947921277173 2147483648 3467322977376958488 v} :=
  ⟨0, certify 3698160658676859375 572404947921277173 2147483648 3467322977376958488 0 (by decide +kernel)⟩

private def data295_19_s3 : {v : ℕ // Piece 3698160658676859375 3467322977376958488 2147483648 920288974838078628 v} :=
  ⟨0, certify 3698160658676859375 3467322977376958488 2147483648 920288974838078628 0 (by decide +kernel)⟩

private def data295_19_s4 : {v : ℕ // Piece 3698160658676859375 920288974838078628 468365961 1623643019333104356 v} :=
  ⟨1, certify 3698160658676859375 920288974838078628 468365961 1623643019333104356 1 (by decide +kernel)⟩

private def data295_19 : Record := (3698160658676859375, 3482222385050115768, 9058300553, 1623643019333104356, 1)

private def data295_19_cert : {o : Record // Valid o} :=
  ⟨data295_19, finish data295_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_19_s0.property data295_19_s1.property) data295_19_s2.property) data295_19_s3.property) data295_19_s4.property) (by decide +kernel)⟩

private def data295_20_s0 : {v : ℕ // Piece 3698160658676859375 319256216443981350 2147483648 1118550594885381225 v} :=
  ⟨0, certify 3698160658676859375 319256216443981350 2147483648 1118550594885381225 0 (by decide +kernel)⟩

private def data295_20_s1 : {v : ℕ // Piece 3698160658676859375 1118550594885381225 2147483648 2056359172166761725 v} :=
  ⟨0, certify 3698160658676859375 1118550594885381225 2147483648 2056359172166761725 0 (by decide +kernel)⟩

private def data295_20_s2 : {v : ℕ // Piece 3698160658676859375 2056359172166761725 2147483648 3111901370264400975 v} :=
  ⟨1, certify 3698160658676859375 2056359172166761725 2147483648 3111901370264400975 1 (by decide +kernel)⟩

private def data295_20_s3 : {v : ℕ // Piece 3698160658676859375 3111901370264400975 2147483648 2203483011174545850 v} :=
  ⟨0, certify 3698160658676859375 3111901370264400975 2147483648 2203483011174545850 0 (by decide +kernel)⟩

private def data295_20_s4 : {v : ℕ // Piece 3698160658676859375 2203483011174545850 468365961 3581444640029749200 v} :=
  ⟨0, certify 3698160658676859375 2203483011174545850 468365961 3581444640029749200 0 (by decide +kernel)⟩

private def data295_20 : Record := (3698160658676859375, 319256216443981350, 9058300553, 3581444640029749200, 1)

private def data295_20_cert : {o : Record // Valid o} :=
  ⟨data295_20, finish data295_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_20_s0.property data295_20_s1.property) data295_20_s2.property) data295_20_s3.property) data295_20_s4.property) (by decide +kernel)⟩

private def data295_21_s0 : {v : ℕ // Piece 3698160658676859375 3233151009798270750 2147483648 3156666273380158875 v} :=
  ⟨1, certify 3698160658676859375 3233151009798270750 2147483648 3156666273380158875 1 (by decide +kernel)⟩

private def data295_21_s1 : {v : ℕ // Piece 3698160658676859375 3156666273380158875 2147483648 3084795271241003250 v} :=
  ⟨0, certify 3698160658676859375 3156666273380158875 2147483648 3084795271241003250 0 (by decide +kernel)⟩

private def data295_21_s2 : {v : ℕ // Piece 3698160658676859375 3084795271241003250 2147483648 186170033216569500 v} :=
  ⟨0, certify 3698160658676859375 3084795271241003250 2147483648 186170033216569500 0 (by decide +kernel)⟩

private def data295_21_s3 : {v : ℕ // Piece 3698160658676859375 186170033216569500 2147483648 1609664804449513875 v} :=
  ⟨0, certify 3698160658676859375 186170033216569500 2147483648 1609664804449513875 0 (by decide +kernel)⟩

private def data295_21_s4 : {v : ℕ // Piece 3698160658676859375 1609664804449513875 468365961 1129684690243021500 v} :=
  ⟨1, certify 3698160658676859375 1609664804449513875 468365961 1129684690243021500 1 (by decide +kernel)⟩

private def data295_21 : Record := (3698160658676859375, 3233151009798270750, 9058300553, 1129684690243021500, 0)

private def data295_21_cert : {o : Record // Valid o} :=
  ⟨data295_21, finish data295_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_21_s0.property data295_21_s1.property) data295_21_s2.property) data295_21_s3.property) data295_21_s4.property) (by decide +kernel)⟩

private def data295_22_s0 : {v : ℕ // Piece 3698160658676859375 659652486915200625 2147483648 2225316534353797500 v} :=
  ⟨1, certify 3698160658676859375 659652486915200625 2147483648 2225316534353797500 1 (by decide +kernel)⟩

private def data295_22_s1 : {v : ℕ // Piece 3698160658676859375 2225316534353797500 2147483648 2948490115097113125 v} :=
  ⟨0, certify 3698160658676859375 2225316534353797500 2147483648 2948490115097113125 0 (by decide +kernel)⟩

private def data295_22_s2 : {v : ℕ // Piece 3698160658676859375 2948490115097113125 2147483648 431008145796256875 v} :=
  ⟨1, certify 3698160658676859375 2948490115097113125 2147483648 431008145796256875 1 (by decide +kernel)⟩

private def data295_22_s3 : {v : ℕ // Piece 3698160658676859375 431008145796256875 2147483648 3260678426271275625 v} :=
  ⟨0, certify 3698160658676859375 431008145796256875 2147483648 3260678426271275625 0 (by decide +kernel)⟩

private def data295_22_s4 : {v : ℕ // Piece 3698160658676859375 3260678426271275625 468365961 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 3260678426271275625 468365961 1682138752218973125 1 (by decide +kernel)⟩

private def data295_22 : Record := (3698160658676859375, 659652486915200625, 9058300553, 1682138752218973125, 1)

private def data295_22_cert : {o : Record // Valid o} :=
  ⟨data295_22, finish data295_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_22_s0.property data295_22_s1.property) data295_22_s2.property) data295_22_s3.property) data295_22_s4.property) (by decide +kernel)⟩

private def data295_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data295_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data295_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data295_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 v} :=
  ⟨0, certify 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 0 (by decide +kernel)⟩

private def data295_23_s4 : {v : ℕ // Piece 3698160658676859375 1923043542511966875 468365961 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 1923043542511966875 468365961 147926426347074375 1 (by decide +kernel)⟩

private def data295_23 : Record := (3698160658676859375, 443779279041223125, 9058300553, 147926426347074375, 0)

private def data295_23_cert : {o : Record // Valid o} :=
  ⟨data295_23, finish data295_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data295_23_s0.property data295_23_s1.property) data295_23_s2.property) data295_23_s3.property) data295_23_s4.property) (by decide +kernel)⟩


private def runs295 : List Record := [data295_0, data295_1, data295_2, data295_3, data295_4, data295_5, data295_6, data295_7, data295_8, data295_9, data295_10, data295_11, data295_12, data295_13, data295_14, data295_15, data295_16, data295_17, data295_18, data295_19, data295_20, data295_21, data295_22, data295_23]

private lemma cert295 : ∀ o ∈ runs295, Valid o :=
  valid_cons (o := data295_0) data295_0_cert.property (
    valid_cons (o := data295_1) data295_1_cert.property (
    valid_cons (o := data295_2) data295_2_cert.property (
    valid_cons (o := data295_3) data295_3_cert.property (
    valid_cons (o := data295_4) data295_4_cert.property (
    valid_cons (o := data295_5) data295_5_cert.property (
    valid_cons (o := data295_6) data295_6_cert.property (
    valid_cons (o := data295_7) data295_7_cert.property (
    valid_cons (o := data295_8) data295_8_cert.property (
    valid_cons (o := data295_9) data295_9_cert.property (
    valid_cons (o := data295_10) data295_10_cert.property (
    valid_cons (o := data295_11) data295_11_cert.property (
    valid_cons (o := data295_12) data295_12_cert.property (
    valid_cons (o := data295_13) data295_13_cert.property (
    valid_cons (o := data295_14) data295_14_cert.property (
    valid_cons (o := data295_15) data295_15_cert.property (
    valid_cons (o := data295_16) data295_16_cert.property (
    valid_cons (o := data295_17) data295_17_cert.property (
    valid_cons (o := data295_18) data295_18_cert.property (
    valid_cons (o := data295_19) data295_19_cert.property (
    valid_cons (o := data295_20) data295_20_cert.property (
    valid_cons (o := data295_21) data295_21_cert.property (
    valid_cons (o := data295_22) data295_22_cert.property (
    valid_cons (o := data295_23) data295_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row295 : Covered 295 25 17325 :=
  col25 295 (by decide) runs295 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert295 (by decide +kernel)

private def data299_0_s0 : {v : ℕ // Piece 3698160658676859375 1 2147483648 2003467896301271656 v} :=
  ⟨1, certify 3698160658676859375 1 2147483648 2003467896301271656 1 (by decide +kernel)⟩

private def data299_0_s1 : {v : ℕ // Piece 3698160658676859375 2003467896301271656 2147483648 902143351100857336 v} :=
  ⟨0, certify 3698160658676859375 2003467896301271656 2147483648 902143351100857336 0 (by decide +kernel)⟩

private def data299_0_s2 : {v : ℕ // Piece 3698160658676859375 902143351100857336 2147483648 116600054547687166 v} :=
  ⟨1, certify 3698160658676859375 902143351100857336 2147483648 116600054547687166 1 (by decide +kernel)⟩

private def data299_0_s3 : {v : ℕ // Piece 3698160658676859375 116600054547687166 2147483648 2757232345826985646 v} :=
  ⟨0, certify 3698160658676859375 116600054547687166 2147483648 2757232345826985646 0 (by decide +kernel)⟩

private def data299_0_s4 : {v : ℕ // Piece 3698160658676859375 2757232345826985646 590837961 1387620654282925367 v} :=
  ⟨0, certify 3698160658676859375 2757232345826985646 590837961 1387620654282925367 0 (by decide +kernel)⟩

private def data299_0 : Record := (3698160658676859375, 1, 9180772553, 1387620654282925367, 0)

private def data299_0_cert : {o : Record // Valid o} :=
  ⟨data299_0, finish data299_0 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_0_s0.property data299_0_s1.property) data299_0_s2.property) data299_0_s3.property) data299_0_s4.property) (by decide +kernel)⟩

private def data299_1_s0 : {v : ℕ // Piece 3698160658676859375 342892829121016907 2147483648 2950477681460966117 v} :=
  ⟨1, certify 3698160658676859375 342892829121016907 2147483648 2950477681460966117 1 (by decide +kernel)⟩

private def data299_1_s1 : {v : ℕ // Piece 3698160658676859375 2950477681460966117 2147483648 1570927632837917252 v} :=
  ⟨0, certify 3698160658676859375 2950477681460966117 2147483648 1570927632837917252 0 (by decide +kernel)⟩

private def data299_1_s2 : {v : ℕ // Piece 3698160658676859375 1570927632837917252 2147483648 3160092067259149937 v} :=
  ⟨0, certify 3698160658676859375 1570927632837917252 2147483648 3160092067259149937 0 (by decide +kernel)⟩

private def data299_1_s3 : {v : ℕ // Piece 3698160658676859375 3160092067259149937 2147483648 450035304291363797 v} :=
  ⟨1, certify 3698160658676859375 3160092067259149937 2147483648 450035304291363797 1 (by decide +kernel)⟩

private def data299_1_s4 : {v : ℕ // Piece 3698160658676859375 450035304291363797 590837961 2106982244394554869 v} :=
  ⟨1, certify 3698160658676859375 450035304291363797 590837961 2106982244394554869 1 (by decide +kernel)⟩

private def data299_1 : Record := (3698160658676859375, 342892829121016907, 9180772553, 2106982244394554869, 1)

private def data299_1_cert : {o : Record // Valid o} :=
  ⟨data299_1, finish data299_1 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_1_s0.property data299_1_s1.property) data299_1_s2.property) data299_1_s3.property) data299_1_s4.property) (by decide +kernel)⟩

private def data299_2_s0 : {v : ℕ // Piece 3698160658676859375 707860123260148799 2147483648 2977690783610656769 v} :=
  ⟨1, certify 3698160658676859375 707860123260148799 2147483648 2977690783610656769 1 (by decide +kernel)⟩

private def data299_2_s1 : {v : ℕ // Piece 3698160658676859375 2977690783610656769 2147483648 2329926474575645714 v} :=
  ⟨1, certify 3698160658676859375 2977690783610656769 2147483648 2329926474575645714 1 (by decide +kernel)⟩

private def data299_2_s2 : {v : ℕ // Piece 3698160658676859375 2329926474575645714 2147483648 1537891695471473009 v} :=
  ⟨1, certify 3698160658676859375 2329926474575645714 2147483648 1537891695471473009 1 (by decide +kernel)⟩

private def data299_2_s3 : {v : ℕ // Piece 3698160658676859375 1537891695471473009 2147483648 3211541773058811029 v} :=
  ⟨1, certify 3698160658676859375 1537891695471473009 2147483648 3211541773058811029 1 (by decide +kernel)⟩

private def data299_2_s4 : {v : ℕ // Piece 3698160658676859375 3211541773058811029 590837961 356786603671137358 v} :=
  ⟨0, certify 3698160658676859375 3211541773058811029 590837961 356786603671137358 0 (by decide +kernel)⟩

private def data299_2 : Record := (3698160658676859375, 707860123260148799, 9180772553, 356786603671137358, 0)

private def data299_2_cert : {o : Record // Valid o} :=
  ⟨data299_2, finish data299_2 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_2_s0.property data299_2_s1.property) data299_2_s2.property) data299_2_s3.property) data299_2_s4.property) (by decide +kernel)⟩

private def data299_3_s0 : {v : ℕ // Piece 3698160658676859375 311698807036011268 2147483648 763693907912347933 v} :=
  ⟨0, certify 3698160658676859375 311698807036011268 2147483648 763693907912347933 0 (by decide +kernel)⟩

private def data299_3_s1 : {v : ℕ // Piece 3698160658676859375 763693907912347933 2147483648 1663134969261946423 v} :=
  ⟨1, certify 3698160658676859375 763693907912347933 2147483648 1663134969261946423 1 (by decide +kernel)⟩

private def data299_3_s2 : {v : ℕ // Piece 3698160658676859375 1663134969261946423 2147483648 1839392497852877113 v} :=
  ⟨0, certify 3698160658676859375 1663134969261946423 2147483648 1839392497852877113 0 (by decide +kernel)⟩

private def data299_3_s3 : {v : ℕ // Piece 3698160658676859375 1839392497852877113 2147483648 2925599550155571628 v} :=
  ⟨1, certify 3698160658676859375 1839392497852877113 2147483648 2925599550155571628 1 (by decide +kernel)⟩

private def data299_3_s4 : {v : ℕ // Piece 3698160658676859375 2925599550155571628 590837961 210012378746722856 v} :=
  ⟨1, certify 3698160658676859375 2925599550155571628 590837961 210012378746722856 1 (by decide +kernel)⟩

private def data299_3 : Record := (3698160658676859375, 311698807036011268, 9180772553, 210012378746722856, 1)

private def data299_3_cert : {o : Record // Valid o} :=
  ⟨data299_3, finish data299_3 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_3_s0.property data299_3_s1.property) data299_3_s2.property) data299_3_s3.property) data299_3_s4.property) (by decide +kernel)⟩

private def data299_4_s0 : {v : ℕ // Piece 3698160658676859375 1929756581969323971 2147483648 2459510050744509726 v} :=
  ⟨1, certify 3698160658676859375 1929756581969323971 2147483648 2459510050744509726 1 (by decide +kernel)⟩

private def data299_4_s1 : {v : ℕ // Piece 3698160658676859375 2459510050744509726 2147483648 3398988012703001256 v} :=
  ⟨0, certify 3698160658676859375 2459510050744509726 2147483648 3398988012703001256 0 (by decide +kernel)⟩

private def data299_4_s2 : {v : ℕ // Piece 3698160658676859375 3398988012703001256 2147483648 3121122579210231186 v} :=
  ⟨0, certify 3698160658676859375 3398988012703001256 2147483648 3121122579210231186 0 (by decide +kernel)⟩

private def data299_4_s3 : {v : ℕ // Piece 3698160658676859375 3121122579210231186 2147483648 3363032550163907766 v} :=
  ⟨0, certify 3698160658676859375 3121122579210231186 2147483648 3363032550163907766 0 (by decide +kernel)⟩

private def data299_4_s4 : {v : ℕ // Piece 3698160658676859375 3363032550163907766 590837961 1038053853464978607 v} :=
  ⟨1, certify 3698160658676859375 3363032550163907766 590837961 1038053853464978607 1 (by decide +kernel)⟩

private def data299_4 : Record := (3698160658676859375, 1929756581969323971, 9180772553, 1038053853464978607, 0)

private def data299_4_cert : {o : Record // Valid o} :=
  ⟨data299_4, finish data299_4 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_4_s0.property data299_4_s1.property) data299_4_s2.property) data299_4_s3.property) data299_4_s4.property) (by decide +kernel)⟩

private def data299_5_s0 : {v : ℕ // Piece 3698160658676859375 3569596510563132747 2147483648 1550765670434878407 v} :=
  ⟨0, certify 3698160658676859375 3569596510563132747 2147483648 1550765670434878407 0 (by decide +kernel)⟩

private def data299_5_s1 : {v : ℕ // Piece 3698160658676859375 1550765670434878407 2147483648 87067118623672617 v} :=
  ⟨0, certify 3698160658676859375 1550765670434878407 2147483648 87067118623672617 0 (by decide +kernel)⟩

private def data299_5_s2 : {v : ℕ // Piece 3698160658676859375 87067118623672617 2147483648 530838364202303127 v} :=
  ⟨1, certify 3698160658676859375 87067118623672617 2147483648 530838364202303127 1 (by decide +kernel)⟩

private def data299_5_s3 : {v : ℕ // Piece 3698160658676859375 530838364202303127 2147483648 3595964628180533937 v} :=
  ⟨0, certify 3698160658676859375 530838364202303127 2147483648 3595964628180533937 0 (by decide +kernel)⟩

private def data299_5_s4 : {v : ℕ // Piece 3698160658676859375 3595964628180533937 590837961 1254814261469115024 v} :=
  ⟨1, certify 3698160658676859375 3595964628180533937 590837961 1254814261469115024 1 (by decide +kernel)⟩

private def data299_5 : Record := (3698160658676859375, 3569596510563132747, 9180772553, 1254814261469115024, 0)

private def data299_5_cert : {o : Record // Valid o} :=
  ⟨data299_5, finish data299_5 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_5_s0.property data299_5_s1.property) data299_5_s2.property) data299_5_s3.property) data299_5_s4.property) (by decide +kernel)⟩

private def data299_6_s0 : {v : ℕ // Piece 3698160658676859375 1003290694496800804 2147483648 1772212687431945799 v} :=
  ⟨0, certify 3698160658676859375 1003290694496800804 2147483648 1772212687431945799 0 (by decide +kernel)⟩

private def data299_6_s1 : {v : ℕ // Piece 3698160658676859375 1772212687431945799 2147483648 3656613138221332519 v} :=
  ⟨1, certify 3698160658676859375 1772212687431945799 2147483648 3656613138221332519 1 (by decide +kernel)⟩

private def data299_6_s2 : {v : ℕ // Piece 3698160658676859375 3656613138221332519 2147483648 40593411997781464 v} :=
  ⟨0, certify 3698160658676859375 3656613138221332519 2147483648 40593411997781464 0 (by decide +kernel)⟩

private def data299_6_s3 : {v : ℕ // Piece 3698160658676859375 40593411997781464 2147483648 2325376569159681259 v} :=
  ⟨0, certify 3698160658676859375 40593411997781464 2147483648 2325376569159681259 0 (by decide +kernel)⟩

private def data299_6_s4 : {v : ℕ // Piece 3698160658676859375 2325376569159681259 590837961 1417694802364141943 v} :=
  ⟨0, certify 3698160658676859375 2325376569159681259 590837961 1417694802364141943 0 (by decide +kernel)⟩

private def data299_6 : Record := (3698160658676859375, 1003290694496800804, 9180772553, 1417694802364141943, 1)

private def data299_6_cert : {o : Record // Valid o} :=
  ⟨data299_6, finish data299_6 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_6_s0.property data299_6_s1.property) data299_6_s2.property) data299_6_s3.property) data299_6_s4.property) (by decide +kernel)⟩

private def data299_7_s0 : {v : ℕ // Piece 3698160658676859375 2841955232691438803 2147483648 518269922613561518 v} :=
  ⟨0, certify 3698160658676859375 2841955232691438803 2147483648 518269922613561518 0 (by decide +kernel)⟩

private def data299_7_s1 : {v : ℕ // Piece 3698160658676859375 518269922613561518 2147483648 1568071407063171308 v} :=
  ⟨0, certify 3698160658676859375 518269922613561518 2147483648 1568071407063171308 0 (by decide +kernel)⟩

private def data299_7_s2 : {v : ℕ // Piece 3698160658676859375 1568071407063171308 2147483648 1255882943371767923 v} :=
  ⟨1, certify 3698160658676859375 1568071407063171308 2147483648 1255882943371767923 1 (by decide +kernel)⟩

private def data299_7_s3 : {v : ℕ // Piece 3698160658676859375 1255882943371767923 2147483648 1891219406337156113 v} :=
  ⟨0, certify 3698160658676859375 1255882943371767923 2147483648 1891219406337156113 0 (by decide +kernel)⟩

private def data299_7_s4 : {v : ℕ // Piece 3698160658676859375 1891219406337156113 590837961 1385962361045925076 v} :=
  ⟨1, certify 3698160658676859375 1891219406337156113 590837961 1385962361045925076 1 (by decide +kernel)⟩

private def data299_7 : Record := (3698160658676859375, 2841955232691438803, 9180772553, 1385962361045925076, 0)

private def data299_7_cert : {o : Record // Valid o} :=
  ⟨data299_7, finish data299_7 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_7_s0.property data299_7_s1.property) data299_7_s2.property) data299_7_s3.property) data299_7_s4.property) (by decide +kernel)⟩

private def data299_8_s0 : {v : ℕ // Piece 3698160658676859375 3068860992984365981 2147483648 557421369228075161 v} :=
  ⟨0, certify 3698160658676859375 3068860992984365981 2147483648 557421369228075161 0 (by decide +kernel)⟩

private def data299_8_s1 : {v : ℕ // Piece 3698160658676859375 557421369228075161 2147483648 2780983558373358491 v} :=
  ⟨0, certify 3698160658676859375 557421369228075161 2147483648 2780983558373358491 0 (by decide +kernel)⟩

private def data299_8_s2 : {v : ℕ // Piece 3698160658676859375 2780983558373358491 2147483648 1497839741646590471 v} :=
  ⟨1, certify 3698160658676859375 2780983558373358491 2147483648 1497839741646590471 1 (by decide +kernel)⟩

private def data299_8_s3 : {v : ℕ // Piece 3698160658676859375 1497839741646590471 2147483648 353775149639146226 v} :=
  ⟨1, certify 3698160658676859375 1497839741646590471 2147483648 353775149639146226 1 (by decide +kernel)⟩

private def data299_8_s4 : {v : ℕ // Piece 3698160658676859375 353775149639146226 590837961 1870753201470818152 v} :=
  ⟨1, certify 3698160658676859375 353775149639146226 590837961 1870753201470818152 1 (by decide +kernel)⟩

private def data299_8 : Record := (3698160658676859375, 3068860992984365981, 9180772553, 1870753201470818152, 1)

private def data299_8_cert : {o : Record // Valid o} :=
  ⟨data299_8, finish data299_8 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_8_s0.property data299_8_s1.property) data299_8_s2.property) data299_8_s3.property) data299_8_s4.property) (by decide +kernel)⟩

private def data299_9_s0 : {v : ℕ // Piece 3698160658676859375 3124604786732836192 2147483648 2904914507053370827 v} :=
  ⟨0, certify 3698160658676859375 3124604786732836192 2147483648 2904914507053370827 0 (by decide +kernel)⟩

private def data299_9_s1 : {v : ℕ // Piece 3698160658676859375 2904914507053370827 2147483648 3436637643986973262 v} :=
  ⟨1, certify 3698160658676859375 2904914507053370827 2147483648 3436637643986973262 1 (by decide +kernel)⟩

private def data299_9_s2 : {v : ℕ // Piece 3698160658676859375 3436637643986973262 2147483648 735828107161961872 v} :=
  ⟨1, certify 3698160658676859375 3436637643986973262 2147483648 735828107161961872 1 (by decide +kernel)⟩

private def data299_9_s3 : {v : ℕ // Piece 3698160658676859375 735828107161961872 2147483648 2904016161491393782 v} :=
  ⟨0, certify 3698160658676859375 735828107161961872 2147483648 2904016161491393782 0 (by decide +kernel)⟩

private def data299_9_s4 : {v : ℕ // Piece 3698160658676859375 2904016161491393782 590837961 3265498580931685589 v} :=
  ⟨1, certify 3698160658676859375 2904016161491393782 590837961 3265498580931685589 1 (by decide +kernel)⟩

private def data299_9 : Record := (3698160658676859375, 3124604786732836192, 9180772553, 3265498580931685589, 1)

private def data299_9_cert : {o : Record // Valid o} :=
  ⟨data299_9, finish data299_9 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_9_s0.property data299_9_s1.property) data299_9_s2.property) data299_9_s3.property) data299_9_s4.property) (by decide +kernel)⟩

private def data299_10_s0 : {v : ℕ // Piece 3698160658676859375 1607810199913263669 2147483648 3158078951331437739 v} :=
  ⟨0, certify 3698160658676859375 1607810199913263669 2147483648 3158078951331437739 0 (by decide +kernel)⟩

private def data299_10_s1 : {v : ℕ // Piece 3698160658676859375 3158078951331437739 2147483648 1217082317542644534 v} :=
  ⟨1, certify 3698160658676859375 3158078951331437739 2147483648 1217082317542644534 1 (by decide +kernel)⟩

private def data299_10_s2 : {v : ℕ // Piece 3698160658676859375 1217082317542644534 2147483648 2688356969288153304 v} :=
  ⟨0, certify 3698160658676859375 1217082317542644534 2147483648 2688356969288153304 0 (by decide +kernel)⟩

private def data299_10_s3 : {v : ℕ // Piece 3698160658676859375 2688356969288153304 2147483648 997208568881388924 v} :=
  ⟨0, certify 3698160658676859375 2688356969288153304 2147483648 997208568881388924 0 (by decide +kernel)⟩

private def data299_10_s4 : {v : ℕ // Piece 3698160658676859375 997208568881388924 590837961 1149747454387513398 v} :=
  ⟨0, certify 3698160658676859375 997208568881388924 590837961 1149747454387513398 0 (by decide +kernel)⟩

private def data299_10 : Record := (3698160658676859375, 1607810199913263669, 9180772553, 1149747454387513398, 1)

private def data299_10_cert : {o : Record // Valid o} :=
  ⟨data299_10, finish data299_10 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_10_s0.property data299_10_s1.property) data299_10_s2.property) data299_10_s3.property) data299_10_s4.property) (by decide +kernel)⟩

private def data299_11_s0 : {v : ℕ // Piece 3698160658676859375 389681946007878108 2147483648 1822970401508994348 v} :=
  ⟨1, certify 3698160658676859375 389681946007878108 2147483648 1822970401508994348 1 (by decide +kernel)⟩

private def data299_11_s1 : {v : ℕ // Piece 3698160658676859375 1822970401508994348 2147483648 3430549770688819038 v} :=
  ⟨1, certify 3698160658676859375 1822970401508994348 2147483648 3430549770688819038 1 (by decide +kernel)⟩

private def data299_11_s2 : {v : ℕ // Piece 3698160658676859375 3430549770688819038 2147483648 1706593687435446303 v} :=
  ⟨0, certify 3698160658676859375 3430549770688819038 2147483648 1706593687435446303 0 (by decide +kernel)⟩

private def data299_11_s3 : {v : ℕ // Piece 3698160658676859375 1706593687435446303 2147483648 1591643711083606518 v} :=
  ⟨1, certify 3698160658676859375 1706593687435446303 2147483648 1591643711083606518 1 (by decide +kernel)⟩

private def data299_11_s4 : {v : ℕ // Piece 3698160658676859375 1591643711083606518 590837961 151678609186618761 v} :=
  ⟨1, certify 3698160658676859375 1591643711083606518 590837961 151678609186618761 1 (by decide +kernel)⟩

private def data299_11 : Record := (3698160658676859375, 389681946007878108, 9180772553, 151678609186618761, 0)

private def data299_11_cert : {o : Record // Valid o} :=
  ⟨data299_11, finish data299_11 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_11_s0.property data299_11_s1.property) data299_11_s2.property) data299_11_s3.property) data299_11_s4.property) (by decide +kernel)⟩

private def data299_12_s0 : {v : ℕ // Piece 3698160658676859375 3244105240019898721 2147483648 2215565193813014476 v} :=
  ⟨1, certify 3698160658676859375 3244105240019898721 2147483648 2215565193813014476 1 (by decide +kernel)⟩

private def data299_12_s1 : {v : ℕ // Piece 3698160658676859375 2215565193813014476 2147483648 752975730902789131 v} :=
  ⟨0, certify 3698160658676859375 2215565193813014476 2147483648 752975730902789131 0 (by decide +kernel)⟩

private def data299_12_s2 : {v : ℕ // Piece 3698160658676859375 752975730902789131 2147483648 3479902628864358436 v} :=
  ⟨1, certify 3698160658676859375 752975730902789131 2147483648 3479902628864358436 1 (by decide +kernel)⟩

private def data299_12_s3 : {v : ℕ // Piece 3698160658676859375 3479902628864358436 2147483648 1555685962840149391 v} :=
  ⟨0, certify 3698160658676859375 3479902628864358436 2147483648 1555685962840149391 0 (by decide +kernel)⟩

private def data299_12_s4 : {v : ℕ // Piece 3698160658676859375 1555685962840149391 590837961 2282546193509521232 v} :=
  ⟨0, certify 3698160658676859375 1555685962840149391 590837961 2282546193509521232 0 (by decide +kernel)⟩

private def data299_12 : Record := (3698160658676859375, 3244105240019898721, 9180772553, 2282546193509521232, 0)

private def data299_12_cert : {o : Record // Valid o} :=
  ⟨data299_12, finish data299_12 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_12_s0.property data299_12_s1.property) data299_12_s2.property) data299_12_s3.property) data299_12_s4.property) (by decide +kernel)⟩

private def data299_13_s0 : {v : ℕ // Piece 3698160658676859375 757691714117965622 2147483648 3449027922148494407 v} :=
  ⟨1, certify 3698160658676859375 757691714117965622 2147483648 3449027922148494407 1 (by decide +kernel)⟩

private def data299_13_s1 : {v : ℕ // Piece 3698160658676859375 3449027922148494407 2147483648 3113734829363502992 v} :=
  ⟨0, certify 3698160658676859375 3449027922148494407 2147483648 3113734829363502992 0 (by decide +kernel)⟩

private def data299_13_s2 : {v : ℕ // Piece 3698160658676859375 3113734829363502992 2147483648 471440691611919752 v} :=
  ⟨1, certify 3698160658676859375 3113734829363502992 2147483648 471440691611919752 1 (by decide +kernel)⟩

private def data299_13_s3 : {v : ℕ // Piece 3698160658676859375 471440691611919752 2147483648 1978612821300524312 v} :=
  ⟨0, certify 3698160658676859375 471440691611919752 2147483648 1978612821300524312 0 (by decide +kernel)⟩

private def data299_13_s4 : {v : ℕ // Piece 3698160658676859375 1978612821300524312 590837961 3474420019115217649 v} :=
  ⟨0, certify 3698160658676859375 1978612821300524312 590837961 3474420019115217649 0 (by decide +kernel)⟩

private def data299_13 : Record := (3698160658676859375, 757691714117965622, 9180772553, 3474420019115217649, 0)

private def data299_13_cert : {o : Record // Valid o} :=
  ⟨data299_13, finish data299_13 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_13_s0.property data299_13_s1.property) data299_13_s2.property) data299_13_s3.property) data299_13_s4.property) (by decide +kernel)⟩

private def data299_14_s0 : {v : ℕ // Piece 3698160658676859375 28265218120079429 2147483648 1268801005252395674 v} :=
  ⟨1, certify 3698160658676859375 28265218120079429 2147483648 1268801005252395674 1 (by decide +kernel)⟩

private def data299_14_s1 : {v : ℕ // Piece 3698160658676859375 1268801005252395674 2147483648 787550376179872394 v} :=
  ⟨0, certify 3698160658676859375 1268801005252395674 2147483648 787550376179872394 0 (by decide +kernel)⟩

private def data299_14_s2 : {v : ℕ // Piece 3698160658676859375 787550376179872394 2147483648 1989456942678658214 v} :=
  ⟨0, certify 3698160658676859375 787550376179872394 2147483648 1989456942678658214 0 (by decide +kernel)⟩

private def data299_14_s3 : {v : ℕ // Piece 3698160658676859375 1989456942678658214 2147483648 3547809040379235509 v} :=
  ⟨0, certify 3698160658676859375 1989456942678658214 2147483648 3547809040379235509 0 (by decide +kernel)⟩

private def data299_14_s4 : {v : ℕ // Piece 3698160658676859375 3547809040379235509 590837961 653075382050037943 v} :=
  ⟨0, certify 3698160658676859375 3547809040379235509 590837961 653075382050037943 0 (by decide +kernel)⟩

private def data299_14 : Record := (3698160658676859375, 28265218120079429, 9180772553, 653075382050037943, 1)

private def data299_14_cert : {o : Record // Valid o} :=
  ⟨data299_14, finish data299_14 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_14_s0.property data299_14_s1.property) data299_14_s2.property) data299_14_s3.property) data299_14_s4.property) (by decide +kernel)⟩

private def data299_15_s0 : {v : ℕ // Piece 3698160658676859375 1191833386508244178 2147483648 1948388470694668768 v} :=
  ⟨0, certify 3698160658676859375 1191833386508244178 2147483648 1948388470694668768 0 (by decide +kernel)⟩

private def data299_15_s1 : {v : ℕ // Piece 3698160658676859375 1948388470694668768 2147483648 32036750865527308 v} :=
  ⟨1, certify 3698160658676859375 1948388470694668768 2147483648 32036750865527308 1 (by decide +kernel)⟩

private def data299_15_s2 : {v : ℕ // Piece 3698160658676859375 32036750865527308 2147483648 2402304066703413298 v} :=
  ⟨0, certify 3698160658676859375 32036750865527308 2147483648 2402304066703413298 0 (by decide +kernel)⟩

private def data299_15_s3 : {v : ℕ // Piece 3698160658676859375 2402304066703413298 2147483648 599472560183287738 v} :=
  ⟨1, certify 3698160658676859375 2402304066703413298 2147483648 599472560183287738 1 (by decide +kernel)⟩

private def data299_15_s4 : {v : ℕ // Piece 3698160658676859375 599472560183287738 590837961 1053587589849138326 v} :=
  ⟨0, certify 3698160658676859375 599472560183287738 590837961 1053587589849138326 0 (by decide +kernel)⟩

private def data299_15 : Record := (3698160658676859375, 1191833386508244178, 9180772553, 1053587589849138326, 0)

private def data299_15_cert : {o : Record // Valid o} :=
  ⟨data299_15, finish data299_15 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_15_s0.property data299_15_s1.property) data299_15_s2.property) data299_15_s3.property) data299_15_s4.property) (by decide +kernel)⟩

private def data299_16_s0 : {v : ℕ // Piece 3698160658676859375 2138372068874594976 2147483648 2152183595739378381 v} :=
  ⟨0, certify 3698160658676859375 2138372068874594976 2147483648 2152183595739378381 0 (by decide +kernel)⟩

private def data299_16_s1 : {v : ℕ // Piece 3698160658676859375 2152183595739378381 2147483648 2638935317710593936 v} :=
  ⟨1, certify 3698160658676859375 2152183595739378381 2147483648 2638935317710593936 1 (by decide +kernel)⟩

private def data299_16_s2 : {v : ℕ // Piece 3698160658676859375 2638935317710593936 2147483648 3482579198336809266 v} :=
  ⟨0, certify 3698160658676859375 2638935317710593936 2147483648 3482579198336809266 0 (by decide +kernel)⟩

private def data299_16_s3 : {v : ℕ // Piece 3698160658676859375 3482579198336809266 2147483648 3259055097968292621 v} :=
  ⟨0, certify 3698160658676859375 3482579198336809266 2147483648 3259055097968292621 0 (by decide +kernel)⟩

private def data299_16_s4 : {v : ℕ // Piece 3698160658676859375 3259055097968292621 590837961 3526285331810171817 v} :=
  ⟨1, certify 3698160658676859375 3259055097968292621 590837961 3526285331810171817 1 (by decide +kernel)⟩

private def data299_16 : Record := (3698160658676859375, 2138372068874594976, 9180772553, 3526285331810171817, 0)

private def data299_16_cert : {o : Record // Valid o} :=
  ⟨data299_16, finish data299_16 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_16_s0.property data299_16_s1.property) data299_16_s2.property) data299_16_s3.property) data299_16_s4.property) (by decide +kernel)⟩

private def data299_17_s0 : {v : ℕ // Piece 3698160658676859375 785101172514495282 2147483648 1976458389396170742 v} :=
  ⟨1, certify 3698160658676859375 785101172514495282 2147483648 1976458389396170742 1 (by decide +kernel)⟩

private def data299_17_s1 : {v : ℕ // Piece 3698160658676859375 1976458389396170742 2147483648 3654049196944166877 v} :=
  ⟨0, certify 3698160658676859375 1976458389396170742 2147483648 3654049196944166877 0 (by decide +kernel)⟩

private def data299_17_s2 : {v : ℕ // Piece 3698160658676859375 3654049196944166877 2147483648 1918265932175482062 v} :=
  ⟨0, certify 3698160658676859375 3654049196944166877 2147483648 1918265932175482062 0 (by decide +kernel)⟩

private def data299_17_s3 : {v : ℕ // Piece 3698160658676859375 1918265932175482062 2147483648 3037746862287815922 v} :=
  ⟨0, certify 3698160658676859375 1918265932175482062 2147483648 3037746862287815922 0 (by decide +kernel)⟩

private def data299_17_s4 : {v : ℕ // Piece 3698160658676859375 3037746862287815922 590837961 3132070775352118494 v} :=
  ⟨0, certify 3698160658676859375 3037746862287815922 590837961 3132070775352118494 0 (by decide +kernel)⟩

private def data299_17 : Record := (3698160658676859375, 785101172514495282, 9180772553, 3132070775352118494, 1)

private def data299_17_cert : {o : Record // Valid o} :=
  ⟨data299_17, finish data299_17 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_17_s0.property data299_17_s1.property) data299_17_s2.property) data299_17_s3.property) data299_17_s4.property) (by decide +kernel)⟩

private def data299_18_s0 : {v : ℕ // Piece 3698160658676859375 764766247220529174 2147483648 1988989760864057769 v} :=
  ⟨1, certify 3698160658676859375 764766247220529174 2147483648 1988989760864057769 1 (by decide +kernel)⟩

private def data299_18_s1 : {v : ℕ // Piece 3698160658676859375 1988989760864057769 2147483648 2528446461821545464 v} :=
  ⟨0, certify 3698160658676859375 1988989760864057769 2147483648 2528446461821545464 0 (by decide +kernel)⟩

private def data299_18_s2 : {v : ℕ // Piece 3698160658676859375 2528446461821545464 2147483648 3154367417685224634 v} :=
  ⟨0, certify 3698160658676859375 2528446461821545464 2147483648 3154367417685224634 0 (by decide +kernel)⟩

private def data299_18_s3 : {v : ℕ // Piece 3698160658676859375 3154367417685224634 2147483648 161763918862439529 v} :=
  ⟨1, certify 3698160658676859375 3154367417685224634 2147483648 161763918862439529 1 (by decide +kernel)⟩

private def data299_18_s4 : {v : ℕ // Piece 3698160658676859375 161763918862439529 590837961 1483876374260547483 v} :=
  ⟨1, certify 3698160658676859375 161763918862439529 590837961 1483876374260547483 1 (by decide +kernel)⟩

private def data299_18 : Record := (3698160658676859375, 764766247220529174, 9180772553, 1483876374260547483, 1)

private def data299_18_cert : {o : Record // Valid o} :=
  ⟨data299_18, finish data299_18 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_18_s0.property data299_18_s1.property) data299_18_s2.property) data299_18_s3.property) data299_18_s4.property) (by decide +kernel)⟩

private def data299_19_s0 : {v : ℕ // Piece 3698160658676859375 573058351598815143 2147483648 2514139801468127433 v} :=
  ⟨1, certify 3698160658676859375 573058351598815143 2147483648 2514139801468127433 1 (by decide +kernel)⟩

private def data299_19_s1 : {v : ℕ // Piece 3698160658676859375 2514139801468127433 2147483648 1698433267280345298 v} :=
  ⟨1, certify 3698160658676859375 2514139801468127433 2147483648 1698433267280345298 1 (by decide +kernel)⟩

private def data299_19_s2 : {v : ℕ // Piece 3698160658676859375 1698433267280345298 2147483648 2148514199514757863 v} :=
  ⟨0, certify 3698160658676859375 1698433267280345298 2147483648 2148514199514757863 0 (by decide +kernel)⟩

private def data299_19_s3 : {v : ℕ // Piece 3698160658676859375 2148514199514757863 2147483648 2732074471108203003 v} :=
  ⟨1, certify 3698160658676859375 2148514199514757863 2147483648 2732074471108203003 1 (by decide +kernel)⟩

private def data299_19_s4 : {v : ℕ // Piece 3698160658676859375 2732074471108203003 590837961 715286222876619981 v} :=
  ⟨0, certify 3698160658676859375 2732074471108203003 590837961 715286222876619981 0 (by decide +kernel)⟩

private def data299_19 : Record := (3698160658676859375, 573058351598815143, 9180772553, 715286222876619981, 1)

private def data299_19_cert : {o : Record // Valid o} :=
  ⟨data299_19, finish data299_19 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_19_s0.property data299_19_s1.property) data299_19_s2.property) data299_19_s3.property) data299_19_s4.property) (by decide +kernel)⟩

private def data299_20_s0 : {v : ℕ // Piece 3698160658676859375 3094442842859309475 2147483648 2805797242096506225 v} :=
  ⟨1, certify 3698160658676859375 3094442842859309475 2147483648 2805797242096506225 1 (by decide +kernel)⟩

private def data299_20_s1 : {v : ℕ // Piece 3698160658676859375 2805797242096506225 2147483648 2753810137721855475 v} :=
  ⟨0, certify 3698160658676859375 2805797242096506225 2147483648 2753810137721855475 0 (by decide +kernel)⟩

private def data299_20_s2 : {v : ℕ // Piece 3698160658676859375 2753810137721855475 2147483648 2539740997323994725 v} :=
  ⟨0, certify 3698160658676859375 2753810137721855475 2147483648 2539740997323994725 0 (by decide +kernel)⟩

private def data299_20_s3 : {v : ℕ // Piece 3698160658676859375 2539740997323994725 2147483648 923430789961155225 v} :=
  ⟨1, certify 3698160658676859375 2539740997323994725 2147483648 923430789961155225 1 (by decide +kernel)⟩

private def data299_20_s4 : {v : ℕ // Piece 3698160658676859375 923430789961155225 590837961 2426683011431046075 v} :=
  ⟨0, certify 3698160658676859375 923430789961155225 590837961 2426683011431046075 0 (by decide +kernel)⟩

private def data299_20 : Record := (3698160658676859375, 3094442842859309475, 9180772553, 2426683011431046075, 0)

private def data299_20_cert : {o : Record // Valid o} :=
  ⟨data299_20, finish data299_20 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_20_s0.property data299_20_s1.property) data299_20_s2.property) data299_20_s3.property) data299_20_s4.property) (by decide +kernel)⟩

private def data299_21_s0 : {v : ℕ // Piece 3698160658676859375 3598581904924442625 2147483648 3609800583336612000 v} :=
  ⟨0, certify 3698160658676859375 3598581904924442625 2147483648 3609800583336612000 0 (by decide +kernel)⟩

private def data299_21_s1 : {v : ℕ // Piece 3698160658676859375 3609800583336612000 2147483648 1871564699422112625 v} :=
  ⟨0, certify 3698160658676859375 3609800583336612000 2147483648 1871564699422112625 0 (by decide +kernel)⟩

private def data299_21_s2 : {v : ℕ // Piece 3698160658676859375 1871564699422112625 2147483648 1048586945714335125 v} :=
  ⟨1, certify 3698160658676859375 1871564699422112625 2147483648 1048586945714335125 1 (by decide +kernel)⟩

private def data299_21_s3 : {v : ℕ // Piece 3698160658676859375 1048586945714335125 2147483648 16386101699404500 v} :=
  ⟨0, certify 3698160658676859375 1048586945714335125 2147483648 16386101699404500 0 (by decide +kernel)⟩

private def data299_21_s4 : {v : ℕ // Piece 3698160658676859375 16386101699404500 590837961 808105502531990250 v} :=
  ⟨0, certify 3698160658676859375 16386101699404500 590837961 808105502531990250 0 (by decide +kernel)⟩

private def data299_21 : Record := (3698160658676859375, 3598581904924442625, 9180772553, 808105502531990250, 1)

private def data299_21_cert : {o : Record // Valid o} :=
  ⟨data299_21, finish data299_21 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_21_s0.property data299_21_s1.property) data299_21_s2.property) data299_21_s3.property) data299_21_s4.property) (by decide +kernel)⟩

private def data299_22_s0 : {v : ℕ // Piece 3698160658676859375 1463600456192778750 2147483648 1742947752787250625 v} :=
  ⟨1, certify 3698160658676859375 1463600456192778750 2147483648 1742947752787250625 1 (by decide +kernel)⟩

private def data299_22_s1 : {v : ℕ // Piece 3698160658676859375 1742947752787250625 2147483648 1019014988830925625 v} :=
  ⟨0, certify 3698160658676859375 1742947752787250625 2147483648 1019014988830925625 0 (by decide +kernel)⟩

private def data299_22_s2 : {v : ℕ // Piece 3698160658676859375 1019014988830925625 2147483648 109428958085225625 v} :=
  ⟨0, certify 3698160658676859375 1019014988830925625 2147483648 109428958085225625 0 (by decide +kernel)⟩

private def data299_22_s3 : {v : ℕ // Piece 3698160658676859375 109428958085225625 2147483648 1974361675427150625 v} :=
  ⟨1, certify 3698160658676859375 109428958085225625 2147483648 1974361675427150625 1 (by decide +kernel)⟩

private def data299_22_s4 : {v : ℕ // Piece 3698160658676859375 1974361675427150625 590837961 1682138752218973125 v} :=
  ⟨1, certify 3698160658676859375 1974361675427150625 590837961 1682138752218973125 1 (by decide +kernel)⟩

private def data299_22 : Record := (3698160658676859375, 1463600456192778750, 9180772553, 1682138752218973125, 1)

private def data299_22_cert : {o : Record // Valid o} :=
  ⟨data299_22, finish data299_22 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_22_s0.property data299_22_s1.property) data299_22_s2.property) data299_22_s3.property) data299_22_s4.property) (by decide +kernel)⟩

private def data299_23_s0 : {v : ℕ // Piece 3698160658676859375 443779279041223125 2147483648 2662675674247338750 v} :=
  ⟨0, certify 3698160658676859375 443779279041223125 2147483648 2662675674247338750 0 (by decide +kernel)⟩

private def data299_23_s1 : {v : ℕ // Piece 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 v} :=
  ⟨0, certify 3698160658676859375 2662675674247338750 2147483648 1183411410776595000 0 (by decide +kernel)⟩

private def data299_23_s2 : {v : ℕ // Piece 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 v} :=
  ⟨1, certify 3698160658676859375 1183411410776595000 2147483648 3402307805982710625 1 (by decide +kernel)⟩

private def data299_23_s3 : {v : ℕ // Piece 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 v} :=
  ⟨0, certify 3698160658676859375 3402307805982710625 2147483648 1923043542511966875 0 (by decide +kernel)⟩

private def data299_23_s4 : {v : ℕ // Piece 3698160658676859375 1923043542511966875 590837961 147926426347074375 v} :=
  ⟨1, certify 3698160658676859375 1923043542511966875 590837961 147926426347074375 1 (by decide +kernel)⟩

private def data299_23 : Record := (3698160658676859375, 443779279041223125, 9180772553, 147926426347074375, 0)

private def data299_23_cert : {o : Record // Valid o} :=
  ⟨data299_23, finish data299_23 (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) (join (d := 3698160658676859375) (by decide) data299_23_s0.property data299_23_s1.property) data299_23_s2.property) data299_23_s3.property) data299_23_s4.property) (by decide +kernel)⟩


private def runs299 : List Record := [data299_0, data299_1, data299_2, data299_3, data299_4, data299_5, data299_6, data299_7, data299_8, data299_9, data299_10, data299_11, data299_12, data299_13, data299_14, data299_15, data299_16, data299_17, data299_18, data299_19, data299_20, data299_21, data299_22, data299_23]

private lemma cert299 : ∀ o ∈ runs299, Valid o :=
  valid_cons (o := data299_0) data299_0_cert.property (
    valid_cons (o := data299_1) data299_1_cert.property (
    valid_cons (o := data299_2) data299_2_cert.property (
    valid_cons (o := data299_3) data299_3_cert.property (
    valid_cons (o := data299_4) data299_4_cert.property (
    valid_cons (o := data299_5) data299_5_cert.property (
    valid_cons (o := data299_6) data299_6_cert.property (
    valid_cons (o := data299_7) data299_7_cert.property (
    valid_cons (o := data299_8) data299_8_cert.property (
    valid_cons (o := data299_9) data299_9_cert.property (
    valid_cons (o := data299_10) data299_10_cert.property (
    valid_cons (o := data299_11) data299_11_cert.property (
    valid_cons (o := data299_12) data299_12_cert.property (
    valid_cons (o := data299_13) data299_13_cert.property (
    valid_cons (o := data299_14) data299_14_cert.property (
    valid_cons (o := data299_15) data299_15_cert.property (
    valid_cons (o := data299_16) data299_16_cert.property (
    valid_cons (o := data299_17) data299_17_cert.property (
    valid_cons (o := data299_18) data299_18_cert.property (
    valid_cons (o := data299_19) data299_19_cert.property (
    valid_cons (o := data299_20) data299_20_cert.property (
    valid_cons (o := data299_21) data299_21_cert.property (
    valid_cons (o := data299_22) data299_22_cert.property (
    valid_cons (o := data299_23) data299_23_cert.property (
    valid_empty))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma row299 : Covered 299 25 17325 :=
  col25 299 (by decide) runs299 [0, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0] cert299 (by decide +kernel)


/-- Each triple contains the starting index, column and step. -/
def table : List (ℕ × ℕ × ℕ) :=
  [ (10, 27, 6081075),
    (18, 27, 6081075),
    (30, 26, 225225),
    (31, 25, 17325),
    (37, 25, 17325),
    (43, 25, 17325),
    (64, 25, 17325),
    (93, 25, 17325),
    (97, 26, 225225),
    (109, 26, 225225),
    (110, 26, 225225),
    (118, 25, 17325),
    (121, 28, 42567525),
    (124, 25, 17325),
    (125, 25, 17325),
    (138, 31, 638512875),
    (160, 25, 17325),
    (170, 27, 6081075),
    (187, 25, 17325),
    (188, 25, 17325),
    (193, 25, 17325),
    (198, 25, 17325),
    (220, 25, 17325),
    (240, 25, 17325),
    (241, 29, 42567525),
    (249, 26, 225225),
    (253, 28, 42567525),
    (261, 25, 17325),
    (268, 25, 17325),
    (270, 25, 17325),
    (278, 28, 42567525),
    (293, 26, 225225),
    (295, 25, 17325),
    (299, 25, 17325) ]

set_option maxHeartbeats 1800000 in
theorem progressions (i k p : ℕ) (h : (i, k, p) ∈ table) : Covered i k p := by
  simp only [table, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact row10
  · exact row18
  · exact row30
  · exact row31
  · exact row37
  · exact row43
  · exact row64
  · exact row93
  · exact row97
  · exact row109
  · exact row110
  · exact row118
  · exact row121
  · exact row124
  · exact row125
  · exact row138
  · exact row160
  · exact row170
  · exact row187
  · exact row188
  · exact row193
  · exact row198
  · exact row220
  · exact row240
  · exact row241
  · exact row249
  · exact row253
  · exact row261
  · exact row268
  · exact row270
  · exact row278
  · exact row293
  · exact row295
  · exact row299

def hit (n : ℕ) : Bool :=
  table.any fun r => decide (n % r.2.2 = r.1)

def allowed : List ℕ := [10, 18, 30, 31, 37, 43, 64, 93, 97, 109, 110, 118, 121, 124, 125, 138, 160, 170, 187,
      188, 193, 198, 220, 240, 241, 249, 253, 261, 268, 270, 278, 293, 295, 299, 306,
      320, 324, 325, 328, 340, 387, 391, 397, 417, 418, 419, 424, 429, 439, 451, 471,
      484, 493, 499, 502, 509, 526, 551, 555, 559, 571, 580, 583, 586, 587, 607, 618,
      642, 648, 650, 673]

def Answer (n : ℕ) : Prop :=
  ∃ k ∈ List.range' 1 (2 ^ (25990745 + 30618000*n)),
    OeisA249609.isEvil ((2 ^ (25990745 + 30618000*n)).choose k) = true


theorem of_hit (n : ℕ) (h : hit n = true) : n % 693 ∈ allowed ∧ Answer n := by
  simp only [hit, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨i, k, p⟩, hmem, hi⟩ := h
  change n % p = i at hi
  obtain ⟨hl, hu, _, hm, _, hv⟩ := progressions i k p hmem
  constructor
  · have ha : ∀ r ∈ table, r.1 % 693 ∈ allowed := by decide +kernel
    rw [← Nat.mod_mod_of_dvd n hm, hi]
    exact ha (i, k, p) hmem
  · have hb : k ≤ 2 ^ (25990745 + 30618000*n) :=
      le_trans (by omega : k ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
    apply witness _ k (by omega) hb
    have eq : i + p * (n / p) = n := by
      simpa only [hi] using Nat.mod_add_div n p
    have v := hv (n / p)
    rwa [eq] at v

set_option maxRecDepth 4096 in
theorem restrict (i : ℕ) (hi : i ≤ 300) (h : i % 693 ∈ allowed) : hit i = true := by
  rw [Nat.mod_eq_of_lt (by omega : i < 693)] at h
  have sub : ∀ j ∈ allowed, j ≤ 300 → hit j = true := by decide +kernel
  exact sub i h hi

/-- Remove the certified progressions from the unbounded sibling. -/

theorem suffices_tail
    (rest : ∀ n : ℕ, 300 < n → n % 693 ∈ allowed → hit n = false → Answer n) :
    OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn h
  cases e : hit n with
  | false => exact rest n hn h e
  | true => exact (of_hit n e).2

end PascalResidues

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn h
  exact (PascalResidues.of_hit n (PascalResidues.restrict n hn h)).2
