import OMAStatements.S_oeis_a239358_c2

/-!
Proof for oeis-a239358-c2.

Known result: @mariebks published a written proof in a comment to
https://github.com/lefttosolve2/open-math-agents/issues/148037.
This Lean proof, from the definitions of the statement, was written independently.

Idea: add the rows one by one. A state is the five column sums and the five diagonal sums modulo 3, stored as ten base-3 digits; it
decides which rows can follow (`G_cons`). Only 105 states occur, and one kernel evaluation checks which follow which. So the
counts satisfy a finite linear system (`u`), and a linear recurrence that holds at one index for all states at once holds from there
on (`rec0`).
-/

open OMA.S_oeis_a239358_c2

namespace OMA.P_oeis_a239358_c2

/-! ### Counting outputs of a finite machine

A set of nodes is stored as a number (bit `h` is set when `h` is in the set). `advAll` computes, in one number, the sets reached with
every output letter. -/

/-- Bitwise or of `f 0, …, f (l - 1)`. -/
def orB : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | l + 1, f => orB l f ||| f l

lemma orB_iff (l : ℕ) (f : ℕ → ℕ) (x : ℕ) : (orB l f).testBit x = true ↔ ∃ i < l, (f i).testBit x = true := by
  induction l with
  | zero => simp [orB]
  | succ l ih =>
    rw [orB, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨l, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact Or.inl ⟨i, h', h⟩
      · exact Or.inr h

def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | l + 1, f => f l && allN l f

lemma allN_iff (l : ℕ) (f : ℕ → Bool) (h : allN l f = true) : ∀ i < l, f i = true := by
  induction l with
  | zero => intro i hi; omega
  | succ l ih =>
    rw [allN, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact ih h.2 i h'
    · exact h.1

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | l + 1, f => sumN l f + f l

lemma sumN_eq (l : ℕ) (f : ℕ → ℕ) : sumN l f = ∑ i ∈ Finset.range l, f i := by
  induction l with
  | zero => rfl
  | succ l ih => rw [sumN, ih, Finset.sum_range_succ]

/-- Field number `i` of width `w` in `v`. -/
def fld (w v i : ℕ) : ℕ := (v >>> (w * i)) % 2 ^ w

/-- The set of nodes stored in `m`. -/
def St (B m : ℕ) : Finset ℕ := (Finset.range B).filter fun h => m.testBit h = true

lemma mem_St (B m h : ℕ) : h ∈ St B m ↔ h < B ∧ m.testBit h = true := by simp [St]

section Machine
variable (B N g : ℕ) (al : ℕ → ℕ → Bool) (lb nx : ℕ → ℕ → ℕ) (fl : ℕ → ℕ)

def adv (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  S.biUnion fun h => ((Finset.range N).filter fun c => al h c = true ∧ lb h c = d).image (nx h)

lemma mem_adv (S : Finset ℕ) (d x : ℕ) : x ∈ adv N al lb nx S d ↔ ∃ h ∈ S, ∃ c < N, al h c = true ∧ lb h c = d ∧ nx h c = x := by
  simp only [adv, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, hh, c, ⟨hc, h1, h2⟩, h3⟩; exact ⟨h, hh, c, hc, h1, h2, h3⟩
  · rintro ⟨h, hh, c, hc, h1, h2, h3⟩; exact ⟨h, hh, c, ⟨hc, h1, h2⟩, h3⟩

/-- Number of output words of length `k + 1` that can still be produced from the nodes in `S`. -/
def tl : ℕ → Finset ℕ → ℤ
  | 0, S => ((S.image fl).card : ℤ)
  | k + 1, S => ∑ d : Fin g, tl k (adv N al lb nx S d)

def advAll (m : ℕ) : ℕ := orB B fun h => if m.testBit h then
  orB N fun c => if al h c then 1 <<< (lb h c * B + nx h c) else 0 else 0

/-- Edges stay in range. -/
def rng : Bool := allN B fun h => allN N fun c => !(al h c) || (decide (nx h c < B) && decide (lb h c < g))

variable (ms : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (F : ℕ → ℕ)

def okStep (Ns : ℕ) : Bool := allN Ns fun i => (advAll B N al lb nx (ms i) == orB g fun d => (ms (T i d) % 2 ^ B) <<< (d * B)) &&
  allN g fun d => decide (T i d < Ns)

def okFin (Ns : ℕ) : Bool := allN Ns fun i =>
  (allN B fun h => !((ms i).testBit h) || decide (fl h < g)) &&
  sumN g (fun d => ((orB B fun h => if (ms i).testBit h then 1 <<< fl h else 0).testBit d).toNat) == F i

variable {B N g al lb nx fl ms T F}

lemma bit_pos (a b : ℕ) : (1 <<< a).testBit b = true ↔ a = b := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp

lemma adv_St {Ns : ℕ} (hr : rng B N g al lb nx = true) (hs : okStep B N g al lb nx ms T Ns = true) (i : ℕ) (hi : i < Ns) (d : ℕ) (hd : d < g) :
    adv N al lb nx (St B (ms i)) d = St B (ms (T i d)) := by
  have h := allN_iff _ _ hs i hi
  rw [Bool.and_eq_true, beq_iff_eq] at h
  ext x
  rw [mem_adv, mem_St]
  have R : ∀ h < B, ∀ c < N, al h c = true → nx h c < B ∧ lb h c < g := by
    intro h hh c hc ha
    have := allN_iff _ _ (allN_iff _ _ hr h hh) c hc
    simpa [ha] using this
  have key : ∀ x < B, ((∃ h ∈ St B (ms i), ∃ c < N, al h c = true ∧ lb h c = d ∧ nx h c = x) ↔ (ms (T i d)).testBit x = true) := by
    intro x hx
    have e := congrArg (fun z => Nat.testBit z (d * B + x) = true) h.1
    beta_reduce at e
    have L : (advAll B N al lb nx (ms i)).testBit (d * B + x) = true ↔ ∃ h ∈ St B (ms i), ∃ c < N, al h c = true ∧ lb h c = d ∧ nx h c = x := by
      rw [advAll, orB_iff]
      constructor
      · rintro ⟨h, hh, w⟩
        split_ifs at w with m1
        · rw [orB_iff] at w
          obtain ⟨c, hc, w⟩ := w
          split_ifs at w with m2
          · rw [bit_pos] at w
            have r := R h hh c hc m2
            have q1 : lb h c = d := by
              have := congrArg (· / B) w
              simpa [Nat.add_div_of_dvd_right, Nat.mul_add_div, Nat.mul_comm _ B, Nat.div_eq_of_lt r.1, Nat.div_eq_of_lt hx, Nat.mul_add_div (show 0 < B by omega)] using this
            exact ⟨h, (mem_St _ _ _).mpr ⟨hh, m1⟩, c, hc, m2, q1, by rw [q1] at w; omega⟩
          · simp at w
        · simp at w
      · rintro ⟨h, hh, c, hc, a1, a2, a3⟩
        rw [mem_St] at hh
        refine ⟨h, hh.1, ?_⟩
        rw [if_pos hh.2, orB_iff]
        refine ⟨c, hc, ?_⟩
        rw [if_pos a1, bit_pos, a2, a3]
    have Q : (orB g fun d => (ms (T i d) % 2 ^ B) <<< (d * B)).testBit (d * B + x) = true ↔ (ms (T i d)).testBit x = true := by
      rw [orB_iff]
      constructor
      · rintro ⟨d', hd', w⟩
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at w
        have : d' = d := by
          rcases lt_trichotomy d' d with l | l | l
          · have := Nat.mul_le_mul_right B (show d' + 1 ≤ d from l)
            rw [Nat.add_mul] at this; omega
          · exact l
          · have := Nat.mul_le_mul_right B (show d + 1 ≤ d' from l)
            rw [Nat.add_mul] at this; omega
        subst this
        simpa using w.2.2
      · intro w
        refine ⟨d, hd, ?_⟩
        rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
        simp [w, hx]
    rw [← L, ← Q]
    exact iff_of_eq e
  constructor
  · rintro ⟨h, hh, c, hc, a1, a2, a3⟩
    have hx : x < B := a3 ▸ (R h ((mem_St _ _ _).mp hh).1 c hc a1).1
    exact ⟨hx, (key x hx).mp ⟨h, hh, c, hc, a1, a2, a3⟩⟩
  · rintro ⟨hx, w⟩
    exact (key x hx).mpr w

variable (g T F) in
/-- The counts, computed on the numbers of the sets. -/
def u : ℕ → ℕ → ℤ
  | 0, i => F i
  | k + 1, i => ∑ d ∈ Finset.range g, u k (T i d)

lemma tl_eq {Ns : ℕ} (hr : rng B N g al lb nx = true) (hs : okStep B N g al lb nx ms T Ns = true) (hf : okFin B g fl ms F Ns = true) :
    ∀ k, ∀ i < Ns, tl N g al lb nx fl k (St B (ms i)) = u g T F k i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have h := allN_iff _ _ hf i hi
    rw [Bool.and_eq_true, beq_iff_eq, sumN_eq] at h
    rw [tl, u, ← h.2]
    congr 1
    have e : (St B (ms i)).image fl = (Finset.range g).filter fun d =>
        (orB B fun h => if (ms i).testBit h then 1 <<< fl h else 0).testBit d = true := by
      ext d
      rw [Finset.mem_image, Finset.mem_filter, Finset.mem_range, orB_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_St] at hx
        have := allN_iff _ _ h.1 x hx.1
        rw [hx.2] at this
        exact ⟨by simpa using this, x, hx.1, by rw [if_pos hx.2, bit_pos]⟩
      · rintro ⟨_, x, hx, w⟩
        split_ifs at w with m1
        · exact ⟨x, (mem_St _ _ _).mpr ⟨hx, m1⟩, (bit_pos _ _).mp w⟩
        · simp at w
    rw [e, Finset.card_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases (orB B fun h => if (ms i).testBit h then 1 <<< fl h else 0).testBit d <;> simp
  | succ k ih =>
    intro i hi
    have h := allN_iff _ _ hs i hi
    rw [Bool.and_eq_true] at h
    rw [tl, u, Finset.sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [adv_St hr hs i hi d d.2, ih _ (by simpa using allN_iff _ _ h.2 d d.2)]

end Machine
/-! ### Tables of counts and linear recurrences -/

section Count
variable {Ns g w M : ℕ} {T : ℕ → ℕ → ℕ} {F V : ℕ → ℕ}

variable (Ns g w M T F V) in
def okTab : Bool := (allN Ns fun i => fld w (V 0) i == F i) && allN M fun n => allN Ns fun i =>
  fld w (V (n + 1)) i == sumN g fun d => fld w (V n) (T i d)

lemma u_tab (hT : ∀ i < Ns, ∀ d < g, T i d < Ns) (h : okTab Ns g w M T F V = true) :
    ∀ n ≤ M, ∀ i < Ns, u g T F n i = fld w (V n) i := by
  rw [okTab, Bool.and_eq_true] at h
  intro n
  induction n with
  | zero =>
    intro _ i hi
    rw [u, beq_iff_eq.mp (allN_iff _ _ h.1 i hi)]
  | succ n ih =>
    intro hn i hi
    rw [u, beq_iff_eq.mp (allN_iff _ _ (allN_iff _ _ h.2 n (by omega)) i hi), sumN_eq]
    push_cast
    exact Finset.sum_congr rfl fun d hd => ih (by omega) _ (hT i hi d (Finset.mem_range.mp hd))

/-- `c 0 * f 0 + c 1 * f 1 + …`. -/
def cb : List ℤ → (ℕ → ℤ) → ℤ
  | [], _ => 0
  | a :: c, f => a * f 0 + cb c fun j => f (j + 1)

lemma cb_congr (c : List ℤ) : ∀ f f' : ℕ → ℤ, (∀ j < c.length, f j = f' j) → cb c f = cb c f' := by
  induction c with
  | nil => intro f f' _; rfl
  | cons a c ih =>
    intro f f' h
    rw [cb, cb, h 0 (by simp), ih _ _ fun j hj => h (j + 1) (by simpa using hj)]

lemma cb_sum (c : List ℤ) (s : Finset ℕ) : ∀ f : ℕ → ℕ → ℤ, cb c (fun j => ∑ d ∈ s, f d j) = ∑ d ∈ s, cb c (f d) := by
  induction c with
  | nil => intro f; simp [cb]
  | cons a c ih =>
    intro f
    simp only [cb]
    rw [ih fun d j => f d (j + 1), Finset.mul_sum, ← Finset.sum_add_distrib]

variable (Ns w V) in
def okRec (c : List ℤ) (n0 : ℕ) : Bool := allN Ns fun i => cb c (fun j => (fld w (V (n0 + j)) i : ℤ)) == 0

lemma rec0 (hT : ∀ i < Ns, ∀ d < g, T i d < Ns) (h : okTab Ns g w M T F V = true) (c : List ℤ) (n0 : ℕ)
    (hc : okRec Ns w V c n0 = true) (hM : n0 + c.length ≤ M + 1) :
    ∀ n, ∀ i < Ns, cb c (fun j => u g T F (n0 + n + j) i) = 0 := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [← beq_iff_eq.mp (allN_iff _ _ hc i hi)]
    exact cb_congr _ _ _ fun j hj => u_tab hT h _ (by omega) i hi
  | succ n ih =>
    intro i hi
    have e : (fun j => u g T F (n0 + (n + 1) + j) i) = fun j => ∑ d ∈ Finset.range g, u g T F (n0 + n + j) (T i d) := by
      funext j
      rw [show n0 + (n + 1) + j = (n0 + n + j) + 1 by omega, u]
    rw [e, cb_sum c _ fun d j => u g T F (n0 + n + j) (T i d)]
    exact Finset.sum_eq_zero fun d hd => ih _ (hT i hi d (Finset.mem_range.mp hd))

end Count

lemma okStep_T {B N g Ns : ℕ} {al : ℕ → ℕ → Bool} {lb nx : ℕ → ℕ → ℕ} {ms : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (hs : okStep B N g al lb nx ms T Ns = true) : ∀ i < Ns, ∀ d < g, T i d < Ns := by
  intro i hi d hd
  have h := allN_iff _ _ hs i hi
  rw [Bool.and_eq_true] at h
  simpa using allN_iff _ _ h.2 d hd

/-! ### This problem -/

def dg (s j : ℕ) : ℕ := s / 3 ^ j % 3

/-- Row `k` may follow state `s`. -/
def ok (s k : ℕ) : Bool := allN 5 fun j => dg k j != (1 + sumN j (dg k)) % 3 && (dg k j != (1 + dg s j) % 3 && dg k j != (1 + dg s (5 + j)) % 3)

/-- The state after row `k`. -/
def nxt (s k : ℕ) : ℕ := (dg s 0 + dg k 0) % 3 + (dg s 1 + dg k 1) % 3 * 3 + (dg s 2 + dg k 2) % 3 * 9 + (dg s 3 + dg k 3) % 3 * 27 +
  (dg s 4 + dg k 4) % 3 * 81 + (dg s 5 + dg k 0) % 3 * 729 + (dg s 6 + dg k 1) % 3 * 2187 + (dg s 7 + dg k 2) % 3 * 6561 +
  (dg s 8 + dg k 3) % 3 * 19683

lemma nxt_up (s k : ℕ) : ∀ j < 5, dg (nxt s k) j = (dg s j + dg k j) % 3 := by
  intro j hj
  unfold nxt
  generalize dg s = A, dg k = K
  interval_cases j <;> simp only [dg, Nat.reduceAdd, Nat.reducePow] <;> omega

lemma nxt_d0 (s k : ℕ) : dg (nxt s k) 5 = 0 := by
  unfold nxt
  generalize dg s = A, dg k = K
  simp only [dg]
  omega

lemma nxt_dg (s k : ℕ) : ∀ j < 4, dg (nxt s k) (6 + j) = (dg s (5 + j) + dg k j) % 3 := by
  intro j hj
  unfold nxt
  generalize dg s = A, dg k = K
  interval_cases j <;> simp only [dg, Nat.reduceAdd, Nat.reducePow] <;> omega

/-- What the state adds to the diagonal sum at row `i`, column `j`. -/
def dt (s i j : ℕ) : ℕ := if i ≤ j then dg s (5 + (j - i)) else 0

/-- The array may follow state `s`. -/
def G (s : ℕ) {n : ℕ} (x : Fin n → Fin 5 → Fin 3) : Prop :=
  ∀ i j, (x i j : ℕ) ≠ (1 + leftSum x i j) % 3 ∧ (x i j : ℕ) ≠ (1 + (dg s j + aboveSum x i j)) % 3 ∧
    (x i j : ℕ) ≠ (1 + (dt s i j + nwSum x i j)) % 3

lemma G_zero {n : ℕ} (x : Fin n → Fin 5 → Fin 3) : good x ↔ G 0 x := by
  have h : ∀ j, dg 0 j = 0 := fun j => by simp [dg]
  have h' : ∀ i j, dt 0 i j = 0 := fun i j => by simp [dt, h]
  simp only [good, G, h, h', Nat.zero_add]

/-- The row with number `k`. -/
def row (k : ℕ) : Fin 5 → Fin 3 := fun j => ⟨dg k j, Nat.mod_lt _ (by norm_num)⟩

lemma above_zero {n : ℕ} (x : Fin (n + 1) → Fin 5 → Fin 3) (j : Fin 5) : aboveSum x 0 j = 0 := by
  simp [aboveSum]

lemma nw_zero {n : ℕ} (x : Fin (n + 1) → Fin 5 → Fin 3) (j : Fin 5) : nwSum x 0 j = 0 := by
  simp [nwSum]

lemma above_succ {n : ℕ} (r : Fin 5 → Fin 3) (y : Fin n → Fin 5 → Fin 3) (i : Fin n) (j : Fin 5) :
    aboveSum (Fin.cons r y : Fin (n + 1) → Fin 5 → Fin 3) i.succ j = r j + aboveSum y i j := by
  unfold aboveSum
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]

lemma nw_succ {n : ℕ} (r : Fin 5 → Fin 3) (y : Fin n → Fin 5 → Fin 3) (i : Fin n) (j : Fin 5) :
    nwSum (Fin.cons r y : Fin (n + 1) → Fin 5 → Fin 3) i.succ j =
      (∑ j' : Fin 5, if (j : ℕ) = j' + (i + 1) then (r j' : ℕ) else 0) + nwSum y i j := by
  unfold nwSum
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [Fin.cons_zero, Fin.succ_pos, true_and, Fin.val_zero, Fin.val_succ, Nat.zero_add]
  · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    simp only [Fin.cons_succ, Fin.succ_lt_succ_iff, Fin.val_succ]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    omega

lemma dt_succ (s k i : ℕ) (j : Fin 5) :
    (dt s (i + 1) j + ∑ j' : Fin 5, if (j : ℕ) = j' + (i + 1) then ((row k j' : Fin 3) : ℕ) else 0) % 3 = dt (nxt s k) i j % 3 := by
  obtain ⟨j, hj⟩ := j
  simp only [dt, row, Fin.sum_univ_five]
  show (_ + ((if j = 0 + (i + 1) then dg k 0 else 0) + (if j = 1 + (i + 1) then dg k 1 else 0) + (if j = 2 + (i + 1) then dg k 2 else 0) +
    (if j = 3 + (i + 1) then dg k 3 else 0) + (if j = 4 + (i + 1) then dg k 4 else 0))) % 3 = _
  by_cases h : i + 1 ≤ j
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have ht : t < 4 := by omega
    have q : ∀ c, (i + 1 + t = c + (i + 1)) = (t = c) := fun c => propext (by omega)
    simp only [q]
    rw [if_pos h, if_pos (show i ≤ i + 1 + t by omega), show i + 1 + t - (i + 1) = t by omega, show 5 + (i + 1 + t - i) = 6 + t by omega, nxt_dg s k t ht,
      Nat.mod_mod]
    congr 2
    interval_cases t <;> simp
  · rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases h' : i ≤ j
    · rw [if_pos h', show 5 + (j - i) = 5 by omega, nxt_d0]
    · rw [if_neg h']

lemma left_sum {n : ℕ} (x : Fin n → Fin 5 → Fin 3) (i : Fin n) (k : ℕ) (h : x i = row k) (j : Fin 5) : leftSum x i j = sumN j (dg k) := by
  unfold leftSum
  rw [Finset.sum_filter, h, Fin.sum_univ_five]
  fin_cases j <;> simp [sumN, row]

lemma ok_iff (s k : ℕ) : ok s k = true ↔ ∀ j : Fin 5, dg k j ≠ (1 + sumN j (dg k)) % 3 ∧ dg k j ≠ (1 + dg s j) % 3 ∧ dg k j ≠ (1 + dg s (5 + j)) % 3 := by
  simp only [ok, allN, Bool.and_eq_true, bne_iff_ne, Fin.forall_fin_succ]
  simp
  tauto

lemma G_cons (s k : ℕ) {n : ℕ} (y : Fin n → Fin 5 → Fin 3) :
    G s (Fin.cons (row k) y : Fin (n + 1) → Fin 5 → Fin 3) ↔ ok s k = true ∧ G (nxt s k) y := by
  rw [G, Fin.forall_fin_succ, ok_iff]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun i => forall_congr' fun j => ?_)
  · rw [left_sum _ 0 k rfl, above_zero, nw_zero]
    simp only [Fin.cons_zero, dt, Fin.val_zero, Nat.zero_le, if_true, Nat.sub_zero, Nat.add_zero]
    rfl
  · rw [above_succ, nw_succ]
    have e0 : leftSum (Fin.cons (row k) y : Fin (n + 1) → Fin 5 → Fin 3) i.succ j = leftSum y i j := rfl
    have e1 := nxt_up s k j j.2
    have e2 := dt_succ s k i j
    have e3 : ((row k j : Fin 3) : ℕ) = dg k j := rfl
    rw [e0, e3]
    simp only [Fin.cons_succ, Fin.val_succ]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [show (1 + (dg s j + (dg k j + aboveSum y i j))) % 3 = (1 + (dg (nxt s k) j + aboveSum y i j)) % 3 by omega]
    · generalize (∑ j' : Fin 5, if (j : ℕ) = j' + (↑i + 1) then ((row k j' : Fin 3) : ℕ) else 0) = q at *
      rw [show (1 + (dt s (↑i + 1) j + (q + nwSum y i j))) % 3 = (1 + (dt (nxt s k) i j + nwSum y i j)) % 3 by omega]

open Classical in
/-- The number of arrays that may follow state `s`. -/
noncomputable def cnt (n s : ℕ) : ℤ := ∑ x : Fin n → Fin 5 → Fin 3, if G s x then 1 else 0

lemma cnt_zero (s : ℕ) : cnt 0 s = 1 := by
  have h : ∀ x : Fin 0 → Fin 5 → Fin 3, G s x := fun x i => i.elim0
  simp [cnt, h]

lemma cnt_succ (n s : ℕ) : cnt (n + 1) s = ∑ k ∈ Finset.range 243, if ok s k = true then cnt n (nxt s k) else 0 := by
  classical
  unfold cnt
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 5 → Fin 3).sum_comp, Fintype.sum_prod_type, ← (finFunctionFinEquiv (m := 3) (n := 5)).symm.sum_comp,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hr : finFunctionFinEquiv.symm k = row k := by
    funext j
    apply Fin.ext
    simp [row, dg, finFunctionFinEquiv]
  rw [hr]
  by_cases h : ok s k = true
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
    exact (G_cons s k y).trans (and_iff_right h)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun y _ => if_neg fun q => h ((G_cons s k y).mp q).1

/-- The states that occur; number 105 stands for "impossible". -/
def S (i : ℕ) : ℕ := [0, 5840, 17520, 52560, 162, 39582, 47458, 25574, 24276, 13293, 17673, 81, 39501, 39393, 52533, 39474, 54853, 47437, 45975, 19827, 24213, 5921, 17601, 52641, 39555, 52695, 189, 13347, 17727, 6029, 17709, 37255, 37336, 54904, 52716, 39564, 46047, 46128, 47539, 25655, 33003, 5867, 17547, 108, 17565, 13266, 17646, 5930, 19800, 5936, 24186, 5972, 11082, 6574, 26284, 6655, 26365, 26446, 19722, 19803, 5876, 117, 47518, 47599, 5903, 5891, 6053, 11163, 5948, 17628, 5855, 25565, 6017, 24267, 25646, 43168, 5957, 6038, 47536, 19696, 19858, 19723, 19777, 19804, 39, 120, 35194, 35032, 54742, 54823, 43060, 47455, 13, 39433, 40, 94, 39595, 121, 201, 175, 39568, 202, 39406, 39487, 39514].getD i 0
def T (i d : ℕ) : ℕ := fld 8 17999774195282204205539795544098628514132575849812477905350504664400563397341199700344276281810684841871910163067828166568237456070094355682576596191200244584824556280603150566034184699440756880163920864604024708495235468426770002352603422864646264192921891601045637493673923466580097558014694476365937525713522811856176015374980384327494076059410505381971398277643142742159991515005781743059179742208791695229742788444986951078358200984032823144097614631671224634282672387628603716552838789675054298196757150532941499317985796029893931645782980835181058002016850842506419138811184366171758452924958832961789165914312725431638463361894939652699451523854146291774532100638745765619827935881178635137019257777052989656996133061954840269337759203545727917969067164980919389398465797925843649142004242710462883850946456829000379093279491519629080613310221874046211550877330911441376708854777374230618558178764347347869714072311015147336567372371001588521237254897010637586465352001095892245620962228147502500827615833363807410611574206939282863450434528437904197052762943455385744665783142175749882940560599922014197756751826733946254973503460310314460994177084584379506418803352071247841208018296504750469569968928735029480653494805632416210832690135441756412338149017112725418092235209204798734375675309409716488617060185632546825381183453080093075409777619292746888567904987432374558177554220984757013628849182072680256671715445028687579588738396535207511812703521700834068117042686024183770631540718738493012689561754718796593103104 (i * 6 + d)
/-- Row `n`: the number of ways to add `n` rows, for each state. -/
def V (n : ℕ) : ℕ := [1993885406852066300154711200967084188338524429984872161924349114699418464019607762092352600536896766957795726586364353667814294166861484323175292988854055659731092968766170874222938580501109423642176768905034870617562089784636609124688808253365625415963114025119096691935765230028326684013192670307913688486647994945735537401650278123000057954294399104947082913190767612008907678721690306668208165387937378392496270635887183157267840122881, 1993763717172516451859923699978558471286418159266826545908192683966687134191316419256936800843095604740193759919475558147304679638610857622787744329269978302283474134902757760052105367618878135506640467909174929108920097059210878542674753666177830752262329583754170279886882753169413706792374092990241119263236525086483780165899594541281846494150584074125328484319837453450759618491982610622104595992172226173959146329769349168037984485382, 1993763717172516451859923699978558087301496526729454310457280662700921147321868794400151317449610121691110549250561637906032651604083415169482147248893647946634626789295315758537682412149901498732846682703806892709727591637918816226480028826031761713344058110550013598821944836020385541891778648989882447252098713858323727922025653223950381085630276358561482561364807565823345437542888125580717413991065934807856854856695860811818204151824, 1993763717172516451859923699978558087301497957184778939252323742780532519501612371207652243006970032987102206580564553123000212773837072625434221471152661924461495153821492170906484262711725825108017126233222474684272387028707531991629221025565123070536777960161051526825153943280393084866212349472608982669009867243487131275548395076831338402601956932780075513002458693775292894599957113448812526715649224346913677061180328161871247999008, 1993763717172516451859923699978558087301499387640103568047366822860143891681355948015153168568153214751395936441510901340474594364247568509613039397363151837229405628216596171545929454264065206070916655581940809072111181447542855178555966325872559586521694512743647627187511350291469689281674838291481132863984654675791716701917159825797431654248117914146385543017202189918880427515604056310447409175143965295330703888515183721900484411452, 1993763717172516451859923699978558087301500818095428196842409902939755263861099524822654094129336396515689666302457249557948975954658064393791857323573641749997316102611700172187342696307974766370901744093596932162947754286660477620820445794657762623469759437372064646391975546528147806694457945032324197493549358861973227824918022714171705948300267855297398736826879707336554261926529688306469019046997624411826752620514746381206588309610, 1993763717172516451859923699978558087301502248550752825637452983019366636040843101630155019690519578279983396163403597775423357545068560277970675249784131662765226585662381770955495334588619362743094913810047645029599345670372538822721113304365699667511252853432224899271182423190205630666998840269590869384076614351225601253611841659047909431520856059577850468250660783243563240120004627182861246980997969048611839064758959524387108257948, 1993763717172516451859923699978558087301503679006077454432496063098978008220586678437655945251702760044277126024349945992897739135479056162149493176618321672262737009855679842547660024765342478001368565246044371157879653263135870582421145030522293301972260908303552981216210007396773291946627397361251258130524209041665499036650966896369002639480934939116714400680706394387896210540181407383298076644303376031246679172317393490807017865434, 1993763717172516451859923699978558087301505109461402083227539143178589380400330255245156870812885941808570855885296294210372120725889552046328311103452511681760247434048977914139824714942065593259642216682041097286159960855899202342121176756678886936433268979772943338685209425652972407990900558502696575846719403714734715582301337785322821430315595719833915326044833978502770158889096976032923721958517390602674673197110939097368465998123, 1993763717172516451859923699978558087301506539916726712022582223258200752580073832052657796374069123572864585746242642427846502316300047930507129030286701691257757858242275985731989405118788708517915868118037823414440268448662534101821208482835480570894277067840395971678180677958802978799818323693926822532662198370433250890562991902590690185356484633419001873735481546508965972780125328955384962455570436207629574763797524004062946951567, 1993763717172516451859923699978558087301507970372051340817625303337812124759817408860158721935252305337158315607188990645320883906710543814685946957120891700755268282435574057324154095295511823776189519554034549542720576041425865861521240208992074205355285172505910880195123764314265004373380692934941998188352593008761104961435929248172608904603601679871974043752649098406483652213272596132845261690895946234219985107931103604255821758988, 1993763717172516451859923699978558087301509400827375969612668383417423496939560985667659647496435487101452045468135338862795265497121039698864764883955081710252778706628872128916318785472234939034463170990031275671000883634189197621221271935148667839816293293769488064236038684719358484711587666225742102813790587629718277794920149822068577588056946859192831836096336634195323197188538777565304619664493920682445904230692269518664501723816, 1993763717172516451859923699978558087301510831282700598407711463497034869119304562475160573057618668865745775329081687080269647087531535583043582810789271719750289130822170200508483475648958054292736822426028001799281191226952529380921303661305261474277301431631127523800925439174083419814439243566327136408976182233304769391015653624278596235716520171381575250766544153875484607705923873252763036376364359552307332132081021747288986846058, 1993763717172516451859923699978558087301512261738025227202754543576646241299048139282661498618801850630039505190028035297744028677942031467222400737623461729247799555015468272100648165825681169551010473862024727927561498819715861140621335387461855108738309586090829258889784027678439809681935424956697098973909376819520579749722440654802664847582321616438204287763271657446967883765427883195220511826507262843804268812097360290129277125721, 1993763717172516451859923699978558087301513692193349855997797623656257613478791716090162424179985032394333235050974383515218410268352527351401218664457651738745309979208766343692812856002404284809284125298021454055841806412479192900321367113618448743199317757148593269502614450232427654314076210396851990508590171388365708871040510913640783423654351194362718947086519144909773025367050807392677046014922630556936714270741285147185372562812, 1993763717172516451859923699978558087301515122648674484792840703735868985658535292897663349741168214158626964911920731732692791858763023235580036591291841748242820403402064415284977546179127400067557776734018180184122114005242524660021398839775042377660325944804419555639416706836046953710861599886791811013018565939840156754969864400792951963932608905155119228736286616263900032510792645845132638941610462691704668508012796318457273157338, 1993763717172516451859923699978558087301516553103999113587883783815480357838278869705164275302351395922920694772867079950167173449173519119758854518126031757740330827595362486877142236355850515325831428170014906312402421598005856419721430565931636012121334149058308117300190797489297707872291593426516560487194560473943923401510501116259170468417094748815405132712574071509348905196653398552587290606570759248108131523911893803944978909306, 1993763717172516451859923699978558087301517983559323742382926863895091730018022446512665200863534577687214424633813428167641555039584015003937672444960221767237841251788660558469306926532573630584105079606011632440682729190769188179421462292088229646582342369910258954484936722192179916798366191016026238931118154990677008810662421060039438937107808725343576659015381510646119643424633065515041001009803520226147103318438577603648489818723, 1993763717172516451859923699978558087301519414014648371177969943974703102197766023320166126424717759451508154494759776385115936629994510888116490371794411776735351675981958630061471616709296745842378731042008358568963036783532519939121494018244823281043350607360272067193654480944693580489085392655320846344789349490039412982425624232133757370004750834739633807644708933674212247194731646732493770151308745625821583891592847717567805885596, 1993763717172516451859923699978558087301520844469972999973013024054314474377509600127667051985900941215801884355706124602590318220405006772295308298628601786232862100175256701653636306886019861100652382478005084697243344376295851698821525744401416915504358861408347455426344073746838698944449198344400382728208143972031135916800110632542125767107921077003576578600556340593626716506949142204945598031086435447131573243374704145702927109932, 1993763717172516451859923699978558087301522274925297628768056104133925846557253176935167977547084122980095614216652472820064699810815502656474126225462791795730372524368554773245800997062742976358926033914001810825523651969059183458521557470558010549965367132054485119183005500598615272164457608083264848081374538436652177613785880261264544128417319452135404971882923731404363051361285551932396484649136589690077071373784146888053853491738].getD n 0
def F (i : ℕ) : ℕ := if i < 105 then 1 else 0

lemma list_sum (f : ℕ → ℤ) (p : ℕ → Option ℕ) (l : ℕ) : ((List.range l).filterMap p |>.map f).sum = ∑ k ∈ Finset.range l, ((p k).map f).getD 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    congr 1
    cases h : p l <;> simp [h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_step : allN 105 (fun i => (List.range 243).filterMap (fun k => if ok (S i) k = true then some (nxt (S i) k) else none) ==
    (List.range 6).filterMap fun d => if T i d < 105 then some (S (T i d)) else none) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_T : allN 106 (fun i => allN 6 fun d => decide (T i d < 106)) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_dead : allN 6 (fun d => T 105 d == 105) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_tab : okTab 106 6 14 20 T F V = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_rec : okRec 106 14 V [1, -4, 6, -4, 1] 9 = true := by decide +kernel

lemma hT : ∀ i < 106, ∀ d < 6, T i d < 106 := fun i hi d hd => of_decide_eq_true (allN_iff _ _ (allN_iff _ _ c_T i hi) d hd)

lemma u_dead (n : ℕ) : u 6 T F n 105 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [u]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [beq_iff_eq.mp (allN_iff _ _ c_dead d (Finset.mem_range.mp hd)), ih]

lemma cnt_u (n : ℕ) : ∀ i < 105, cnt n (S i) = u 6 T F n i := by
  induction n with
  | zero => intro i hi; rw [cnt_zero, u, F, if_pos hi]; rfl
  | succ n ih =>
    intro i hi
    have h := congrArg (fun l => (List.map (cnt n) l).sum) (beq_iff_eq.mp (allN_iff _ _ c_step i hi))
    simp only [list_sum] at h
    rw [cnt_succ, u]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h.trans (Finset.sum_congr rfl fun d hd => ?_))
    · split_ifs <;> rfl
    · have := hT i (by omega) d (Finset.mem_range.mp hd)
      by_cases q : T i d < 105
      · rw [if_pos q]; exact ih _ q
      · rw [if_neg q, show T i d = 105 by omega, u_dead]; rfl

lemma a_u (n : ℕ) : (a n : ℤ) = u 6 T F n 0 := by
  classical
  rw [← cnt_u n 0 (by norm_num)]
  unfold a cnt
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => if_congr (G_zero x) rfl rfl

lemma R (m : ℕ) : (a (m + 13) : ℤ) = 4 * a (m + 12) - 6 * a (m + 11) + 4 * a (m + 10) - a (m + 9) := by
  have h : 1 * u 6 T F (9 + m + 0) 0 + ((-4) * u 6 T F (9 + m + 1) 0 + (6 * u 6 T F (9 + m + 2) 0 + ((-4) * u 6 T F (9 + m + 3) 0 +
    (1 * u 6 T F (9 + m + 4) 0 + 0)))) = 0 := rec0 hT c_tab [1, -4, 6, -4, 1] 9 c_rec (by decide) m 0 (by norm_num)
  simp only [← a_u] at h
  rw [show 9 + m + 0 = m + 9 by omega, show 9 + m + 1 = m + 10 by omega, show 9 + m + 2 = m + 11 by omega, show 9 + m + 3 = m + 12 by omega,
    show 9 + m + 4 = m + 13 by omega] at h
  linarith

lemma sm (n : ℕ) (h : n ≤ 20) : a n = fld 14 (V n) 0 := by
  have := (a_u n).trans (u_tab hT c_tab n h 0 (by norm_num))
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma vals : a 1 = 6 ∧ a 2 = 16 ∧ a 3 = 32 ∧ a 4 = 60 ∧ a 5 = 106 ∧ a 6 = 156 ∧ a 7 = 218 ∧ a 8 = 299 ∧ a 9 = 399 ∧ a 10 = 524 ∧ a 11 = 680 ∧ a 12 = 874 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [sm _ (by norm_num)] <;> decide +kernel

open PowerSeries in
theorem result :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 =
      X * (6 - 8 * X + 4 * X ^ 2 + 4 * X ^ 3 - 20 * X ^ 5 + 22 * X ^ 6 - X ^ 7 - 7 * X ^ 8 + 6 * X ^ 9 + X ^ 11) ∧
    ∀ n : ℕ, 12 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  refine ⟨?_, fun n hn => ?_⟩
  · set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hf
    have n4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm
    have n6 : (6 : ℚ⟦X⟧) = C 6 := (map_ofNat C 6).symm
    have n7 : (7 : ℚ⟦X⟧) = C 7 := (map_ofNat C 7).symm
    have n8 : (8 : ℚ⟦X⟧) = C 8 := (map_ofNat C 8).symm
    have n20 : (20 : ℚ⟦X⟧) = C 20 := (map_ofNat C 20).symm
    have n22 : (22 : ℚ⟦X⟧) = C 22 := (map_ofNat C 22).symm
    have e : mk f * (1 - X) ^ 4 = mk f - 4 * (X ^ 1 * mk f) + 6 * (X ^ 2 * mk f) - 4 * (X ^ 3 * mk f) + X ^ 4 * mk f := by ring
    have e' : (X * (6 - 8 * X + 4 * X ^ 2 + 4 * X ^ 3 - 20 * X ^ 5 + 22 * X ^ 6 - X ^ 7 - 7 * X ^ 8 + 6 * X ^ 9 + X ^ 11) : ℚ⟦X⟧) =
      6 * X ^ 1 - 8 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 - 20 * X ^ 6 + 22 * X ^ 7 - X ^ 8 - 7 * X ^ 9 + 6 * X ^ 10 + X ^ 12 := by ring
    rw [e, e', n4, n6, n7, n8, n20, n22]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    by_cases hn : n < 13
    · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := vals
      interval_cases n <;> norm_num [hf, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
      have h : (a (m + 13) : ℚ) = 4 * a (m + 12) - 6 * a (m + 11) + 4 * a (m + 10) - a (m + 9) := by exact_mod_cast R m
      have z : ∀ t < 13, ¬ (m + 13 = t) := fun t ht => by omega
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (z 1 (by norm_num)), if_neg (z 2 (by norm_num)), if_neg (z 3 (by norm_num)),
        if_neg (z 4 (by norm_num)), if_neg (z 6 (by norm_num)), if_neg (z 7 (by norm_num)), if_neg (z 8 (by norm_num)), if_neg (z 9 (by norm_num)),
        if_neg (z 10 (by norm_num)), if_neg (z 12 (by norm_num)), show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega,
        show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega]
      have g : ∀ t, f (m + (t + 1)) = a (m + (t + 1)) := fun t => if_neg (by omega)
      rw [g 12, g 11, g 10, g 9, g 8, h]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    exact R m

end OMA.P_oeis_a239358_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a239358_c2.main :=
  OMA.P_oeis_a239358_c2.result
