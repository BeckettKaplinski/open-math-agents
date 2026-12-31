import OMAStatements.S_oeis_a219520_c2

/-!
Proof for oeis-a219520-c2.

Known result: @mariebks published a written proof with certificates (2 Dec 2026),
https://github.com/lefttosolve2/open-math-agents/issues/184173.
The idea is the same (read one output column at a time, follow the sets of nodes that can still occur, and check the counts); this
Lean proof, from the definitions of the statement, was written independently.

Idea: a node stores the previous column, the current column and which adjacent rows are already strictly sorted. Sorted arrays are
the paths of this machine (`okp_iff`), the minima are its output (`outs_eq`, `sInf_lo`), so distinct arrays of minima are distinct
output words (`card_out`). Only 39 nonempty sets of nodes occur. Each is stored as a number, and one kernel evaluation (`okStep`)
checks which set follows which. So the counts satisfy a finite linear system (`u`), and a linear recurrence that holds at one index
for all sets at once holds from there on (`rec0`).
-/

open OMA.S_oeis_a219520_c2

namespace OMA.P_oeis_a219520_c2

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
/-! ### Words of outputs -/

section Words
variable (B N g : ℕ) (al : ℕ → ℕ → Bool) (lb nx : ℕ → ℕ → ℕ) (fl : ℕ → ℕ)

/-- The output word along the columns `cs`, starting in node `h`. -/
def outs : ℕ → List ℕ → List ℕ
  | h, [] => [fl h]
  | h, c :: cs => lb h c :: outs (nx h c) cs

def okp : ℕ → List ℕ → Prop
  | _, [] => True
  | h, c :: cs => c < N ∧ al h c = true ∧ okp (nx h c) cs

/-- All output words of length `k + 1` from the nodes in `S`. -/
def WF : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, S => S.image fun h => [fl h]
  | k + 1, S => (Finset.range g).biUnion fun d => (WF k (adv N al lb nx S d)).image (List.cons d)

lemma card_WF : ∀ k S, ((WF N g al lb nx fl k S).card : ℤ) = tl N g al lb nx fl k S := by
  intro k
  induction k with
  | zero =>
    intro S
    rw [WF, tl, show (S.image fun h => [fl h]) = (S.image fl).image (fun x => [x]) by rw [Finset.image_image]; rfl,
      Finset.card_image_of_injective _ fun a b h => by simpa using h]
  | succ k ih =>
    intro S
    rw [WF, tl, Finset.card_biUnion]
    · push_cast
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.card_image_of_injective _ (List.cons_injective), ih]
    · intro d _ d' _ hd
      rw [Function.onFun, Finset.disjoint_left]
      intro l h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨a, _, rfl⟩ := h1
      obtain ⟨b, _, e⟩ := h2
      exact hd (List.cons.inj e).1.symm

variable {B N g al lb nx fl}

lemma mem_WF (hr : rng B N g al lb nx = true) : ∀ k S, (∀ h ∈ S, h < B) → ∀ l, l ∈ WF N g al lb nx fl k S ↔
    ∃ h ∈ S, ∃ cs : List ℕ, cs.length = k ∧ okp N al nx h cs ∧ outs lb nx fl h cs = l := by
  have Rg : ∀ h < B, ∀ c < N, al h c = true → nx h c < B ∧ lb h c < g := by
    intro h hh c hc ha
    have := allN_iff _ _ (allN_iff _ _ hr h hh) c hc
    simpa [ha] using this
  intro k
  induction k with
  | zero =>
    intro S _ l
    rw [WF, Finset.mem_image]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, [], rfl, trivial, rfl⟩
    · rintro ⟨h, hh, cs, hl, _, rfl⟩
      rw [List.length_eq_zero_iff] at hl
      subst hl
      exact ⟨h, hh, rfl⟩
  | succ k ih =>
    intro S hS l
    rw [WF, Finset.mem_biUnion]
    have hS' : ∀ d, ∀ x ∈ adv N al lb nx S d, x < B := by
      intro d x hx
      obtain ⟨h, hh, c, hc, a1, _, rfl⟩ := (mem_adv _ _ _ _ _ _ _).mp hx
      exact (Rg h (hS h hh) c hc a1).1
    constructor
    · rintro ⟨d, _, hl⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨x, hx, cs, e1, e2, e3⟩ := (ih _ (hS' d) l').mp hl'
      obtain ⟨h, hh, c, hc, a1, a2, rfl⟩ := (mem_adv _ _ _ _ _ _ _).mp hx
      exact ⟨h, hh, c :: cs, by simp [e1], ⟨hc, a1, e2⟩, by rw [outs, a2, e3]⟩
    · rintro ⟨h, hh, cs, e1, e2, rfl⟩
      cases cs with
      | nil => simp at e1
      | cons c cs =>
        obtain ⟨hc, a1, a2⟩ := e2
        refine ⟨lb h c, Finset.mem_range.mpr (Rg h (hS h hh) c hc a1).2, Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
        exact (ih _ (hS' _) _).mpr ⟨nx h c, (mem_adv _ _ _ _ _ _ _).mpr ⟨h, hh, c, hc, a1, rfl, rfl⟩, cs, by simpa using e1, a2, rfl⟩

end Words

/-! ### Sorted arrays and neighbourhood minima -/

section Arrays
variable {H b : ℕ}

/-- Lexicographic order on words. -/
def lx {n : ℕ} (x y : Fin n → Fin b) : Prop := x = y ∨ ∃ k, x k < y k ∧ ∀ j, j < k → x j = y j

lemma lx_iff {n : ℕ} (x y : Fin n → Fin b) : lx x y ↔ toLex x ≤ toLex y := by
  rw [le_iff_eq_or_lt, lx]
  refine or_congr (by simp) ⟨?_, ?_⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k, h2, h1⟩
  · rintro ⟨k, h2, h1⟩; exact ⟨k, h1, h2⟩

lemma lx_cons {n : ℕ} (x y : Fin (n + 1) → Fin b) :
    lx x y ↔ x 0 < y 0 ∨ (x 0 = y 0 ∧ lx (fun j => x j.succ) (fun j => y j.succ)) := by
  constructor
  · rintro (rfl | ⟨k, h1, h2⟩)
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · cases k using Fin.cases with
      | zero => exact Or.inl h1
      | succ k => exact Or.inr ⟨h2 0 (Fin.succ_pos k), Or.inr ⟨k, h1, fun j hj => h2 j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩⟩
  · rintro (h | ⟨h0, h | ⟨k, h1, h2⟩⟩)
    · exact Or.inr ⟨0, h, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    · refine Or.inl (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun h j
    · refine Or.inr ⟨k.succ, h1, fun j hj => ?_⟩
      cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact h2 j (Fin.succ_lt_succ_iff.mp hj)

/-- The minimum of `b` and `f 0, …, f (l - 1)`. -/
def mn (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => b
  | l + 1, f => min (mn b l f) (f l)

lemma mn_le (b l : ℕ) (f : ℕ → ℕ) : ∀ i < l, mn b l f ≤ f i := by
  induction l with
  | zero => intro i hi; omega
  | succ l ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact (min_le_left _ _).trans (ih i h)
    · exact min_le_right _ _

lemma mn_mem (b l : ℕ) (f : ℕ → ℕ) : mn b l f = b ∨ ∃ i < l, mn b l f = f i := by
  induction l with
  | zero => exact Or.inl rfl
  | succ l ih =>
    rw [mn]
    rcases min_choice (mn b l f) (f l) with h | h
    · rw [h]
      rcases ih with e | ⟨i, hi, e⟩
      · exact Or.inl e
      · exact Or.inr ⟨i, by omega, e⟩
    · exact Or.inr ⟨l, by omega, h⟩

/-- Digit `i` (counted from the top) of a column code. -/
def dg (H b c i : ℕ) : ℕ := c / b ^ (H - i) % b

/-- The code of a column. -/
def cd (H b : ℕ) (f : ℕ → ℕ) : ℕ := sumN (H + 1) fun i => f i * b ^ (H - i)

variable (H b) in
/-- The minimum in row `i`, from the codes of the previous, current and next column (`b ^ (H + 1)` stands for a missing column).
`nb d i r` tells whether the cell in row `r` of the previous (`d = 0`), same (1) or next (2) column is a neighbour. -/
def lo (nb : ℕ → ℕ → ℕ → Bool) (p c n i : ℕ) : ℕ :=
  min (mn b (H + 1) fun r => if nb 1 i r then dg H b c r else b)
    (min (mn b (H + 1) fun r => if nb 0 i r && decide (p < b ^ (H + 1)) then dg H b p r else b)
      (mn b (H + 1) fun r => if nb 2 i r && decide (n < b ^ (H + 1)) then dg H b n r else b))

variable (H b) in
def lcd (nb : ℕ → ℕ → ℕ → Bool) (p c n : ℕ) : ℕ := cd H b (lo H b nb p c n)

/-- Nodes: previous column, current column, and one bit for each pair of adjacent rows that is already strictly sorted. -/
def nd (H N p c f : ℕ) : ℕ := (p * N + c) * 2 ^ H + f
def prv (H N h : ℕ) : ℕ := h / 2 ^ H / N
def cur (H N h : ℕ) : ℕ := h / 2 ^ H % N
def fg (H h : ℕ) : ℕ := h % 2 ^ H

variable (H b) in
/-- The bits after the column `c`. -/
def nf (f c : ℕ) : ℕ := orB H fun i => if f.testBit i || decide (dg H b c i < dg H b c (i + 1)) then 1 <<< i else 0

variable (H b) in
/-- The rows stay sorted. -/
def rok (f c : ℕ) : Bool := allN H fun i => f.testBit i || decide (dg H b c i ≤ dg H b c (i + 1))

end Arrays
section Arrays2
variable {H b : ℕ}

instance {n : ℕ} (x y : Fin n → Fin b) : Decidable (lx x y) := by unfold lx; infer_instance

lemma chain_up {n k : ℕ} (x : Fin (k + 1) → Fin n → Fin b) :
    (∀ i j, i < j → lx (x i) (x j)) ↔ ∀ i : Fin k, lx (x i.castSucc) (x i.succ) := by
  simp only [lx_iff]
  exact (monotone_iff_forall_lt (f := fun i => toLex (x i))).symm.trans Fin.monotone_iff_le_succ

lemma chain_down {n k : ℕ} (x : Fin (k + 1) → Fin n → Fin b) :
    (∀ i j, i < j → lx (x j) (x i)) ↔ ∀ i : Fin k, lx (x i.succ) (x i.castSucc) := by
  simp only [lx_iff]
  exact (antitone_iff_forall_lt (f := fun i => toLex (x i))).symm.trans Fin.antitone_iff_succ_le

/-- The code of a column. -/
def cl (v : Fin (H + 1) → Fin b) : ℕ := cd H b fun i => if h : i < H + 1 then (v ⟨i, h⟩ : ℕ) else 0

variable (H b) in
/-- Facts about codes, checked for the given height and alphabet. -/
structure Codes : Prop where
  lt : ∀ v : Fin (H + 1) → Fin b, cl v < b ^ (H + 1)
  dig : ∀ v : Fin (H + 1) → Fin b, ∀ r : Fin (H + 1), dg H b (cl v) r = v r
  sur : ∀ c < b ^ (H + 1), ∃ v : Fin (H + 1) → Fin b, cl v = c
  flag : ∀ f < 2 ^ H, ∀ c < b ^ (H + 1), nf H b f c < 2 ^ H
  mono : ∀ v v' : Fin (H + 1) → Fin b, cl v ≤ cl v' ↔ lx v v'

variable (H b) in
def alA (dec : Bool) (h c : ℕ) : Bool :=
  (if dec then decide (c ≤ cur H (b ^ (H + 1)) h) else decide (cur H (b ^ (H + 1)) h ≤ c)) && rok H b (fg H h) c
variable (H b) in
def lbA (nb : ℕ → ℕ → ℕ → Bool) (h c : ℕ) : ℕ := lcd H b nb (prv H (b ^ (H + 1)) h) (cur H (b ^ (H + 1)) h) c
variable (H b) in
def nxA (h c : ℕ) : ℕ := nd H (b ^ (H + 1)) (cur H (b ^ (H + 1)) h) c (nf H b (fg H h) c)
variable (H b) in
def flA (nb : ℕ → ℕ → ℕ → Bool) (h : ℕ) : ℕ := lbA H b nb h (b ^ (H + 1))

lemma fg_nd (N p c f : ℕ) (hf : f < 2 ^ H) : fg H (nd H N p c f) = f := by
  rw [fg, nd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
lemma cur_nd (N p c f : ℕ) (hf : f < 2 ^ H) (hc : c < N) : cur H N (nd H N p c f) = c := by
  rw [cur, nd, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hf, Nat.add_zero, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
lemma prv_nd (N p c f : ℕ) (hf : f < 2 ^ H) (hc : c < N) : prv H N (nd H N p c f) = p := by
  rw [prv, nd, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hf, Nat.add_zero, Nat.mul_comm, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hc, Nat.add_zero]

lemma nf_bit (f c i : ℕ) (hi : i < H) : (nf H b f c).testBit i = true ↔ f.testBit i = true ∨ dg H b c i < dg H b c (i + 1) := by
  rw [nf, orB_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    split_ifs at h with m
    · rw [bit_pos] at h
      subst h
      simpa using m
    · simp at h
  · intro h
    exact ⟨i, hi, by rw [if_pos (by simpa using h), bit_pos]⟩

def Dr (dec : Bool) (v v' : Fin (H + 1) → Fin b) : Prop := if dec then cl v' ≤ cl v else cl v ≤ cl v'

lemma okp_iff (C : Codes H b) (dec : Bool) : ∀ (k : ℕ) (W : Fin (k + 1) → Fin (H + 1) → Fin b) (p f : ℕ), f < 2 ^ H →
    (okp (b ^ (H + 1)) (alA H b dec) (nxA H b) (nd H (b ^ (H + 1)) p (cl (W 0)) f) (List.ofFn fun j : Fin k => cl (W j.succ)) ↔
      (∀ j : Fin k, Dr dec (W j.castSucc) (W j.succ)) ∧
      ∀ i : Fin H, f.testBit i = true ∨ lx (fun j : Fin k => W j.succ i.castSucc) (fun j : Fin k => W j.succ i.succ)) := by
  intro k
  induction k with
  | zero =>
    intro W p f _
    simp only [List.ofFn_zero, okp, true_iff]
    exact ⟨fun j => j.elim0, fun i => Or.inr (Or.inl (funext fun j => j.elim0))⟩
  | succ k ih =>
    intro W p f hf
    have hc := C.lt (W 0)
    have h1 := C.lt (W 1)
    have I := ih (fun j => W j.succ) (cl (W 0)) (nf H b f (cl (W 1))) (C.flag f hf _ h1)
    rw [List.ofFn_succ, okp, nxA, cur_nd _ _ _ _ hf hc, fg_nd _ _ _ _ hf]
    have e : cl (W (Fin.succ 0)) = cl (W 1) := rfl
    rw [e]
    rw [show okp (b ^ (H + 1)) (alA H b dec) (nxA H b) (nd H (b ^ (H + 1)) (cl (W 0)) (cl (W 1)) (nf H b f (cl (W 1))))
      (List.ofFn fun j : Fin k => cl (W j.succ.succ)) ↔ _ from I]
    rw [Fin.forall_fin_succ (P := fun j : Fin (k + 1) => Dr dec (W j.castSucc) (W j.succ))]
    have a : (alA H b dec (nd H (b ^ (H + 1)) p (cl (W 0)) f) (cl (W 1)) = true) ↔
        Dr dec (W 0) (W 1) ∧ ∀ i : Fin H, f.testBit i = true ∨ W 1 i.castSucc ≤ W 1 i.succ := by
      rw [alA, cur_nd _ _ _ _ hf hc, fg_nd _ _ _ _ hf, Bool.and_eq_true]
      refine and_congr ?_ ?_
      · unfold Dr; cases dec <;> simp
      · rw [rok]
        constructor
        · intro h i
          have := allN_iff _ _ h i i.2
          rw [Bool.or_eq_true, decide_eq_true_eq] at this
          have d1 := C.dig (W 1) i.castSucc
          have d2 := C.dig (W 1) i.succ
          simp only [Fin.val_castSucc, Fin.val_succ] at d1 d2
          rw [d1, d2] at this
          exact this
        · intro h
          have G : ∀ l ≤ H, allN l (fun i => f.testBit i || decide (dg H b (cl (W 1)) i ≤ dg H b (cl (W 1)) (i + 1))) = true := by
            intro l
            induction l with
            | zero => intro _; rfl
            | succ l il =>
              intro hl
              rw [allN, il (by omega), Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
              have d1 := C.dig (W 1) (Fin.castSucc ⟨l, hl⟩)
              have d2 := C.dig (W 1) (Fin.succ ⟨l, hl⟩)
              simp only [Fin.val_castSucc, Fin.val_succ] at d1 d2
              rw [d1, d2]
              exact h ⟨l, hl⟩
          exact G H le_rfl
    rw [a]
    have r : ∀ i : Fin H, (f.testBit i = true ∨ lx (fun j : Fin (k + 1) => W j.succ i.castSucc) (fun j : Fin (k + 1) => W j.succ i.succ)) ↔
        (f.testBit i = true ∨ W 1 i.castSucc ≤ W 1 i.succ) ∧
        ((nf H b f (cl (W 1))).testBit i = true ∨ lx (fun j : Fin k => W j.succ.succ i.castSucc) (fun j : Fin k => W j.succ.succ i.succ)) := by
      intro i
      have d1 := C.dig (W 1) i.castSucc
      have d2 := C.dig (W 1) i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at d1 d2
      rw [nf_bit _ _ _ i.2, d1, d2, lx_cons, Fin.val_fin_lt, le_iff_lt_or_eq]
      have e : W (Fin.succ 0) = W 1 := rfl
      rw [e]
      tauto
    constructor
    · rintro ⟨_, ⟨x1, x2⟩, x3, x4⟩
      exact ⟨⟨x1, x3⟩, fun i => (r i).mpr ⟨x2 i, x4 i⟩⟩
    · rintro ⟨⟨x1, x3⟩, x⟩
      exact ⟨h1, ⟨x1, fun i => ((r i).mp (x i)).1⟩, x3, fun i => ((r i).mp (x i)).2⟩

/-- Code of the previous column (`p` for the first one) and of the next one (`b ^ (H + 1)` for the last one). -/
def pc {k : ℕ} (W : Fin (k + 1) → Fin (H + 1) → Fin b) (p : ℕ) (j : Fin (k + 1)) : ℕ :=
  if j.val = 0 then p else cl (W ⟨j.val - 1, by omega⟩)
def nc {k : ℕ} (W : Fin (k + 1) → Fin (H + 1) → Fin b) (j : Fin (k + 1)) : ℕ :=
  if h : j.val + 1 < k + 1 then cl (W ⟨j.val + 1, h⟩) else b ^ (H + 1)

lemma outs_eq (C : Codes H b) (nb : ℕ → ℕ → ℕ → Bool) : ∀ (k : ℕ) (W : Fin (k + 1) → Fin (H + 1) → Fin b) (p f : ℕ), f < 2 ^ H →
    outs (lbA H b nb) (nxA H b) (flA H b nb) (nd H (b ^ (H + 1)) p (cl (W 0)) f) (List.ofFn fun j : Fin k => cl (W j.succ)) =
      List.ofFn fun j : Fin (k + 1) => lcd H b nb (pc W p j) (cl (W j)) (nc W j) := by
  intro k
  induction k with
  | zero =>
    intro W p f hf
    have hc := C.lt (W 0)
    simp [outs, flA, lbA, cur_nd _ _ _ _ hf hc, prv_nd _ _ _ _ hf hc, pc, nc]
  | succ k ih =>
    intro W p f hf
    have hc := C.lt (W 0)
    have h1 := C.lt (W 1)
    rw [List.ofFn_succ, outs, nxA, cur_nd _ _ _ _ hf hc, fg_nd _ _ _ _ hf, lbA, cur_nd _ _ _ _ hf hc, prv_nd _ _ _ _ hf hc,
      List.ofFn_succ (n := k + 1)]
    congr 1
    refine (ih (fun j => W j.succ) (cl (W 0)) (nf H b f (cl (W 1))) (C.flag f hf _ h1)).trans ?_
    congr 1
    funext j
    congr 1
    · unfold pc
      by_cases hj : j.val = 0
      · rw [if_pos hj, if_neg (by simp)]
        congr 1; congr 1; ext; simp [hj]
      · rw [if_neg hj, if_neg (by simp)]
        exact congrArg (fun t => cl (W t)) (Fin.ext (by simp only [Fin.val_succ]; omega))
    · unfold nc
      by_cases hj : j.val + 1 < k + 1
      · rw [dif_pos hj, dif_pos (by simpa using hj)]
        rfl
      · rw [dif_neg hj, dif_neg (by simpa using hj)]

lemma lo_lt (C : Codes H b) (nb : ℕ → ℕ → ℕ → Bool) (p n : ℕ) (v : Fin (H + 1) → Fin b) (i : Fin (H + 1)) (hs : nb 1 i i = true) :
    lo H b nb p (cl v) n i < b := by
  refine lt_of_le_of_lt ((min_le_left _ _).trans (mn_le b (H + 1) _ i i.2)) ?_
  rw [if_pos hs, C.dig]
  exact (v i).2

/-- The minimum over the neighbours, computed from the column codes. -/
lemma sInf_lo (C : Codes H b) (nb : ℕ → ℕ → ℕ → Bool) {k : ℕ} (W : Fin (k + 1) → Fin (H + 1) → Fin b) (i : Fin (H + 1)) (j : Fin (k + 1))
    (Q : Fin (H + 1) → Fin (k + 1) → Prop) (hself : nb 1 i i = true)
    (hQ : ∀ r c, Q r c ↔ (c = j ∧ nb 1 i r = true) ∨ (c.val + 1 = j.val ∧ nb 0 i r = true) ∨ (c.val = j.val + 1 ∧ nb 2 i r = true)) :
    sInf {v : ℕ | ∃ (r : Fin (H + 1)) (c : Fin (k + 1)), Q r c ∧ v = (W c r).val} = lo H b nb (pc W (b ^ (H + 1)) j) (cl (W j)) (nc W j) i ∧
      lo H b nb (pc W (b ^ (H + 1)) j) (cl (W j)) (nc W j) i < b := by
  set P := pc W (b ^ (H + 1)) j with hP
  set X := nc W j with hX
  have ltb : lo H b nb P (cl (W j)) X i < b := lo_lt C nb _ _ _ _ hself
  have G : IsLeast {v : ℕ | ∃ (r : Fin (H + 1)) (c : Fin (k + 1)), Q r c ∧ v = (W c r).val} (lo H b nb P (cl (W j)) X i) := by
    constructor
    · rw [Set.mem_setOf_eq]
      have pick : ∀ f : ℕ → ℕ, lo H b nb P (cl (W j)) X i = mn b (H + 1) f → ∃ r < H + 1, lo H b nb P (cl (W j)) X i = f r := by
        intro f hf
        rcases mn_mem b (H + 1) f with h | ⟨r, hr, h⟩
        · omega
        · exact ⟨r, hr, by omega⟩
      have ch : ∀ x y z : ℕ, min x (min y z) = x ∨ min x (min y z) = y ∨ min x (min y z) = z := by intro x y z; omega
      rcases ch _ _ _ with h | h | h
      · obtain ⟨r, hr, e⟩ := pick _ h
        split_ifs at e with m
        · exact ⟨⟨r, hr⟩, j, (hQ _ _).mpr (Or.inl ⟨rfl, m⟩), by rw [e]; exact C.dig (W j) ⟨r, hr⟩⟩
        · omega
      · obtain ⟨r, hr, e⟩ := pick _ h
        split_ifs at e with m
        · rw [Bool.and_eq_true, decide_eq_true_eq] at m
          by_cases hj : j.val = 0
          · rw [hP, pc, if_pos hj] at m; omega
          · rw [hP, pc, if_neg hj] at e
            exact ⟨⟨r, hr⟩, ⟨j.val - 1, by omega⟩, (hQ _ _).mpr (Or.inr (Or.inl ⟨by simp; omega, m.1⟩)), by rw [hP, pc, if_neg hj, e]; exact C.dig _ ⟨r, hr⟩⟩
        · omega
      · obtain ⟨r, hr, e⟩ := pick _ h
        split_ifs at e with m
        · rw [Bool.and_eq_true, decide_eq_true_eq] at m
          by_cases hj : j.val + 1 < k + 1
          · rw [hX, nc, dif_pos hj] at e
            exact ⟨⟨r, hr⟩, ⟨j.val + 1, hj⟩, (hQ _ _).mpr (Or.inr (Or.inr ⟨rfl, m.1⟩)), by rw [hX, nc, dif_pos hj, e]; exact C.dig _ ⟨r, hr⟩⟩
          · rw [hX, nc, dif_neg hj] at m; omega
        · omega
    · rintro v ⟨r, c, hq, rfl⟩
      rcases (hQ r c).mp hq with ⟨rfl, m⟩ | ⟨hc, m⟩ | ⟨hc, m⟩
      · refine (min_le_left _ _).trans ((mn_le b (H + 1) _ r r.2).trans ?_)
        rw [if_pos m, C.dig]
      · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ((mn_le b (H + 1) _ r r.2).trans ?_)
        have e : P = cl (W c) := by
          rw [hP, pc, if_neg (by omega)]
          congr 2; ext; simp; omega
        rw [e, m, decide_eq_true (C.lt (W c)), Bool.and_true, if_pos rfl, C.dig]
      · refine ((min_le_right _ _).trans (min_le_right _ _)).trans ((mn_le b (H + 1) _ r r.2).trans ?_)
        have e : X = cl (W c) := by
          rw [hX, nc, dif_pos (by omega)]
          congr 2; ext; simp; omega
        rw [e, m, decide_eq_true (C.lt (W c)), Bool.and_true, if_pos rfl, C.dig]
  exact ⟨G.csInf_eq, ltb⟩

variable (H b) in
/-- Nodes at the first column. -/
def iniA : Finset ℕ := ((Finset.range (b ^ (H + 1))).filter fun c => rok H b 0 c = true).image fun c => nd H (b ^ (H + 1)) (b ^ (H + 1)) c (nf H b 0 c)

/-- The number of distinct arrays of minima is the number of output words of the machine. -/
theorem card_out (C : Codes H b) (dec : Bool) (nb : ℕ → ℕ → ℕ → Bool) (hs : ∀ i : Fin (H + 1), nb 1 i i = true) {B g : ℕ}
    (hr : rng B (b ^ (H + 1)) g (alA H b dec) (lbA H b nb) (nxA H b) = true) (hB : ∀ h ∈ iniA H b, h < B) (k : ℕ)
    (A : Finset (Fin (H + 1) → Fin (k + 1) → ℕ))
    (hA : ∀ O, O ∈ A ↔ ∃ W : Fin (k + 1) → Fin (H + 1) → Fin b, (∀ j : Fin k, Dr dec (W j.castSucc) (W j.succ)) ∧
      (∀ i : Fin H, lx (fun j => W j i.castSucc) (fun j => W j i.succ)) ∧
      ∀ i j, O i j = lo H b nb (pc W (b ^ (H + 1)) j) (cl (W j)) (nc W j) i ∧ O i j < b) :
    (A.card : ℤ) = tl (b ^ (H + 1)) g (alA H b dec) (lbA H b nb) (nxA H b) (flA H b nb) k (iniA H b) := by
  rw [← card_WF]
  congr 1
  have f0 : (0 : ℕ) < 2 ^ H := by positivity
  -- what `rok 0` and `lx` say about the first column
  have st : ∀ W : Fin (k + 1) → Fin (H + 1) → Fin b, (∀ i : Fin H, lx (fun j => W j i.castSucc) (fun j => W j i.succ)) ↔
      rok H b 0 (cl (W 0)) = true ∧ ∀ i : Fin H, (nf H b 0 (cl (W 0))).testBit i = true ∨
        lx (fun j : Fin k => W j.succ i.castSucc) (fun j : Fin k => W j.succ i.succ) := by
    intro W
    have key : ∀ i : Fin H, lx (fun j => W j i.castSucc) (fun j => W j i.succ) ↔ dg H b (cl (W 0)) i ≤ dg H b (cl (W 0)) (i + 1) ∧
        ((nf H b 0 (cl (W 0))).testBit i = true ∨ lx (fun j : Fin k => W j.succ i.castSucc) (fun j : Fin k => W j.succ i.succ)) := by
      intro i
      have d1 := C.dig (W 0) i.castSucc
      have d2 := C.dig (W 0) i.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at d1 d2
      rw [nf_bit _ _ _ i.2, d1, d2, lx_cons, Fin.val_fin_lt, Fin.val_fin_le, le_iff_lt_or_eq, Nat.zero_testBit]
      simp only [Bool.false_eq_true, false_or]
      tauto
    have rk : rok H b 0 (cl (W 0)) = true ↔ ∀ i : Fin H, dg H b (cl (W 0)) i ≤ dg H b (cl (W 0)) (i + 1) := by
      rw [rok]
      constructor
      · intro h i
        simpa using allN_iff _ _ h i i.2
      · intro h
        have G : ∀ l ≤ H, allN l (fun i => (0 : ℕ).testBit i || decide (dg H b (cl (W 0)) i ≤ dg H b (cl (W 0)) (i + 1))) = true := by
          intro l
          induction l with
          | zero => intro _; rfl
          | succ l il =>
            intro hl
            rw [allN, il (by omega), Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr (h ⟨l, hl⟩)
        exact G H le_rfl
    rw [rk]
    constructor
    · intro h; exact ⟨fun i => ((key i).mp (h i)).1, fun i => ((key i).mp (h i)).2⟩
    · rintro ⟨h1, h2⟩ i; exact (key i).mpr ⟨h1 i, h2 i⟩
  let en : (Fin (H + 1) → Fin (k + 1) → ℕ) → List ℕ := fun O => List.ofFn fun j => cd H b fun i => if h : i < H + 1 then O ⟨i, h⟩ j else 0
  -- the encoding of an array of minima is the word of the machine
  have en_eq : ∀ (O : Fin (H + 1) → Fin (k + 1) → ℕ) (W : Fin (k + 1) → Fin (H + 1) → Fin b),
      (∀ i j, O i j = lo H b nb (pc W (b ^ (H + 1)) j) (cl (W j)) (nc W j) i ∧ O i j < b) →
      en O = List.ofFn fun j : Fin (k + 1) => lcd H b nb (pc W (b ^ (H + 1)) j) (cl (W j)) (nc W j) := by
    intro O W h
    change List.ofFn _ = _
    congr 1
    funext j
    rw [lcd, cd, cd, sumN_eq, sumN_eq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    beta_reduce
    rw [dif_pos hi', (h ⟨i, hi'⟩ j).1]
  refine Finset.card_bij (fun O _ => en O) ?_ ?_ ?_
  · intro O hO
    obtain ⟨W, w1, w2, w3⟩ := (hA O).mp hO
    obtain ⟨s1, s2⟩ := (st W).mp w2
    have hf := C.flag 0 f0 _ (C.lt (W 0))
    refine (mem_WF hr k _ hB _).mpr ⟨nd H (b ^ (H + 1)) (b ^ (H + 1)) (cl (W 0)) (nf H b 0 (cl (W 0))), ?_,
      List.ofFn fun j : Fin k => cl (W j.succ), by simp, (okp_iff C dec k W _ _ hf).mpr ⟨w1, s2⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨cl (W 0), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (C.lt _), s1⟩, rfl⟩
    · rw [outs_eq C nb k W _ _ hf, en_eq O W w3]
  · intro O hO O' hO' e
    obtain ⟨W, _, _, w3⟩ := (hA O).mp hO
    obtain ⟨W', _, _, w3'⟩ := (hA O').mp hO'
    funext i j
    have e' := congrFun (List.ofFn_injective e) j
    have a1 := C.dig (fun r => ⟨O r j, (w3 r j).2⟩) i
    have a2 := C.dig (fun r => ⟨O' r j, (w3' r j).2⟩) i
    have q1 : cl (fun r => (⟨O r j, (w3 r j).2⟩ : Fin b)) = cl (fun r => (⟨O' r j, (w3' r j).2⟩ : Fin b)) := e'
    rw [q1, a2] at a1
    exact a1.symm
  · intro l hl
    obtain ⟨h, hh, cs, e1, e2, rfl⟩ := (mem_WF hr k _ hB _).mp hl
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hc0, hrk⟩ := Finset.mem_filter.mp hc0
    have hlt : ∀ (cs : List ℕ) (h : ℕ), okp (b ^ (H + 1)) (alA H b dec) (nxA H b) h cs → ∀ c ∈ cs, c < b ^ (H + 1) := by
      intro cs
      induction cs with
      | nil => intro _ _ c hc; simp at hc
      | cons x cs ih =>
        intro h hx c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hx.1
        · exact ih _ hx.2.2 c hc
    have ex : ∀ j : Fin k, ∃ v : Fin (H + 1) → Fin b, cl v = cs[j.val]'(by omega) := fun j => C.sur _ (hlt cs _ e2 _ (List.getElem_mem _))
    choose v hv using ex
    obtain ⟨v0, hv0⟩ := C.sur c0 (Finset.mem_range.mp hc0)
    let W : Fin (k + 1) → Fin (H + 1) → Fin b := Fin.cons v0 v
    have W0 : W 0 = v0 := rfl
    have Ws : (List.ofFn fun j : Fin k => cl (W j.succ)) = cs := by
      have : (fun j : Fin k => cl (W j.succ)) = fun j : Fin k => cs[j.val]'(by omega) := funext fun j => hv j
      rw [this]
      subst e1
      exact List.ofFn_getElem
    have hf := C.flag 0 f0 _ (C.lt (W 0))
    rw [← hv0, ← W0] at e2 hrk ⊢
    rw [← Ws] at e2 ⊢
    obtain ⟨w1, w2⟩ := (okp_iff C dec k W _ _ hf).mp e2
    let O : Fin (H + 1) → Fin (k + 1) → ℕ := fun i j => lo H b nb (pc W (b ^ (H + 1)) j) (cl (W j)) (nc W j) i
    have hO : ∀ i j, O i j = lo H b nb (pc W (b ^ (H + 1)) j) (cl (W j)) (nc W j) i ∧ O i j < b :=
      fun i j => ⟨rfl, lo_lt C nb _ _ _ _ (hs i)⟩
    exact ⟨O, (hA O).mpr ⟨W, w1, (st W).mpr ⟨hrk, w2⟩, hO⟩, by rw [en_eq O W hO, outs_eq C nb k W _ _ hf]⟩
end Arrays2

/-! ### This problem -/

/-- Which rows are neighbours, in the previous (0), same (1) and next (2) column. -/
def nb : ℕ → ℕ → ℕ → Bool := fun d i r => if d = 1 then decide (i = r) else decide (i ≤ r + 1) && decide (r ≤ i + 1)

/-- The sets of nodes that occur, as numbers. -/
def ms (i : ℕ) : ℕ := [31083658370892497654537002934799519242333653875097616534166272357093621901994772922368, 674998591609527591997203970189697089, 649037107316858065393067956895744, 0, 42535295865117307932921825928971026432, 7237005577332262213973186563042994240829374041602535252466099000494570602496, 7237005584493498047643494652244767809641081424299793206012563363010652938305, 3138550867693340381917894711603833208051177722232017256448, 28948022309329048855892746252171976963498990306951796642205865235918006255616, 42535944902224624786375392241012178944, 14474011154664524427946373126085988481658748083205070504932198000989141204992, 108555083681467640713330434794233480479123841075939738880940273033254138814529, 14474011154664524431084923993779328863619178739711128337769751115462170640384, 28948022316490284689354634947630402845807085564095007497101735567271428882432, 57896044618658097711785492504343953926634992332820282019728792003956564819968, 14322471667132196785436800602063056233465915187579224460723310559232, 57896044618658097714924043372037294308723030824033013726925471295152630792192, 28948022309329048855892746252171976963317496166410141009864396001978282409984, 674998591609527591708964522798612480, 14474011154664524427946373126085988481701284028107295129718573393230153383936, 72370055773322622142870416498123282790424314852140308856644044688382784176128, 86844066949470854068063904842891208537421256692285022491305206701814286647296, 108555083659983933209597798445644913612440610624038028786991485007418559037440, 57896044618658097711785492504343953926635667331411891547320500968479363432448, 72370055787645093810002613283560083392263351384756060856750681583918017150976, 57896044632980569378709269895260805691614171128190014994203471134542857764864, 57896044618658097711785492504343953926646332309159322083269502607939581509632, 57896044618658097711785492504343953926805136112429180518874293572920613535744, 208419393743347686278907041476302296437128185069738917888, 57896044618658097711785492504343953926646342693753039152924759668932239949824, 72370055773322622139731865630429942408506420140536475648592866966150766919680, 72370055773322622139731865630429942408293740416025352524660990004945706024960, 86844066927987146567678238756515930889952488499230423029593188005934847229952, 14322471667132196785254068295894956331105131448512433182560290340864, 11339976339040063540710603983016689664, 14474011168986996098217120778439528314834728631654938983895183038877190324224, 14322471667132196785436800602051716257126875124038513856740293869568, 11350360932757133195967664975675129856, 57896044632980569382056240157291362604447843375529246676292402908748872417280, 72370055787645093810002613282783482241469720964475221003623975042833755144192].getD i 0
/-- `T i d`: the set reached from set `i` with output letter `d`. -/
def T (i d : ℕ) : ℕ := fld 8 52489862250948785516940606554465569248765996094182479315855049433425664436427602639546130588973509538600882153158863069843948689652885861580290524071781262820230122449410125728779409672663040510272141605443030272089198957220735788125873360179533534284270395189644439872760720132991758486044027873361027897449116004957592574974331244410277572884703678611048836313587398849767614588632343683365500288567749241442624113162107194371578558593952478593796995395161965828122661242567622702629418913632050466060548616643858381537915881126673465087117376131481199429986398645014904197061679993009936977933006997948097685656564850972284522544625623557797889573921849935932145114717042200541761424482630642714847377086999658546782246163690916899533295777784781311513662762067886593 (i * 8 + d)
/-- Row `n`: for each set the number of output words with `n + 1` letters. -/
def V (n : ℕ) : ℕ := [691075337874962979988294457821687826087021726492443338099339267053046368195757063097708656242774136040425975125967358573793229800572883195291545879787068424798109700, 1382150674891878626709793942163962289584477129252582840738419817949592187304957126469428321807585347708174127758557829764673071280064544584042904352412304809937420294, 2303584459011265668199328794048882156580477111685353953805533588307300903635064423261759650644868487632992701986683371744262371814127928333936055998642117620397162507, 3455376689375024396940377689819315077680801377037553942124239422795610984382099452486239056813929632198630724934292712053609640317606060331791247976476194954845437976, 4837527365983154812932940629475261052888157610557348279612191185179962351585200926411041403884992913556658660077182195244608252022557739316912299175147802962654969899, 6450036488835656916177017613016720082205253497492902440187042739225794927283507557304341555428282463858646970891148165891987545244331929828696411980567433546056990790, 8292904057932530706672608640443692165634796723092381897766447948698548633516158057434314375014022415256166120851986968593312821381572954503492707102951334855933558895, 10366130073273776184419713711756177303179494972603952126268060677363663392322291139069134726212436899900786573435494947968985344916220494074602223576821511292085993644, 12669714534859393349418332826954175494842055931275778599609534788986579125741045514476977472593750049944078792117468448662242343413509587372277918761005723503234875652, 15203657442689382201668465986037686740625187284356026791708524147332735755811559895926017477728185997537613240373703815339157007521970631323724668338637488387020046719, 17967958796763742741170113189006711040531596717092862176482682616167573204572972995684429605185968874832960381679997392688638490973429380953099266317156079090000609830, 20962618597082474967923274435861248394563991914734450227849664059256531394064423526020388718537322813981690679512145525422431910583006949381510425028306525007654929155, 24187636843645578881927949726601298802725080562528956419727122340365050246325050199202069681352471947135374597345944558275118346249119807827018775128139611784380630049, 27643013536453054483184139061226862265017570345724546226032711323258569683393991727497647357201640406445582598657190836004114840953479785604636865597011881313494599052, 31328748675504901771691842439737938781444168949569385120684084871702529627310386823175296609655052324063885146921680703389674400761094070126329163739585631737232983889, 35244842260801120747451059862134528352007584059311638577598896849462370000113374198503192302282931832141852705615210505234885994820265206901012055184828917446751193470, 39391294292341711410461791328416630976710523360199472070694801120303530723842092565749509298655503062831055738213576586365674555362591099534553843886015549082123897890, 43768104770126673760724036838584246655555694537481051073889451547991451720535680637182422462342990148283064708192575291630800977702965009729774752120725093532345028429, 48375273694156007798237796392637375388545805276404541061100501996291572912233277125070106656915617220649450079028002965901862120239575557286446920490842873935327777552].getD n 0
def F (i : ℕ) : ℕ := fld 14 (V 0) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma codes : Codes 2 2 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_rng : rng 288 (2 ^ (2 + 1)) 8 (alA 2 2 false) (lbA 2 2 nb) (nxA 2 2) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_step : okStep 288 (2 ^ (2 + 1)) 8 (alA 2 2 false) (lbA 2 2 nb) (nxA 2 2) ms T 40 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_fin : okFin 288 8 (flA 2 2 nb) ms F 40 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_tab : okTab 40 8 14 18 T F V = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_rec : okRec 40 14 V [-1, 5, -10, 10, -5, 1] 4 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_ini : iniA 2 2 = St 288 (ms 0) := by decide +kernel

lemma ini_lt : ∀ h ∈ iniA 2 2, h < 288 := by
  intro h hh
  rw [c_ini] at hh
  exact ((mem_St _ _ _).mp hh).1

lemma srt {k : ℕ} (W : Fin (k + 1) → Fin 3 → Fin 2) : sorted (fun i j => W j i) ↔ (∀ j : Fin k, Dr false (W j.castSucc) (W j.succ)) ∧
    ∀ i : Fin 2, lx (fun j => W j i.castSucc) (fun j => W j i.succ) := by
  have h1 := chain_up W
  have h2 := chain_up fun (i : Fin 3) j => W j i
  have h3 : (∀ j : Fin k, Dr false (W j.castSucc) (W j.succ)) ↔ ∀ j : Fin k, lx (W j.castSucc) (W j.succ) := by
    simp only [Dr, codes.mono, Bool.false_eq_true, if_false]
  rw [h3, ← h1, ← h2]
  exact and_comm

lemma out_lo {k : ℕ} (W : Fin (k + 1) → Fin 3 → Fin 2) (i : Fin 3) (j : Fin (k + 1)) :
    output (fun i j => W j i) i j = lo 2 2 nb (pc W (2 ^ (2 + 1)) j) (cl (W j)) (nc W j) i ∧ output (fun i j => W j i) i j < 2 := by
  have h := sInf_lo codes nb W i j (fun r c => (r = i ∧ c = j) ∨ (Nat.dist c.val j.val = 1 ∧ Nat.dist r.val i.val ≤ 1)) (by revert i; decide) (by
    intro r c
    have hi := i.2
    have hr := r.2
    simp only [nb, Fin.ext_iff, Nat.dist]
    simp
    omega)
  have e : output (fun i j => W j i) i j = sInf {v : ℕ | ∃ (r : Fin 3) (c : Fin (k + 1)), ((r = i ∧ c = j) ∨ (Nat.dist c.val j.val = 1 ∧ Nat.dist r.val i.val ≤ 1)) ∧ v = (W c r).val} := by
    unfold output
    rfl
  rw [e]
  exact ⟨h.1, by rw [h.1]; exact h.2⟩

lemma a_tl (k : ℕ) : a (k + 1) = tl (2 ^ (2 + 1)) 8 (alA 2 2 false) (lbA 2 2 nb) (nxA 2 2) (flA 2 2 nb) k (iniA 2 2) := by
  classical
  refine Eq.trans ?_ (card_out codes false nb (by decide) c_rng ini_lt k
    ((Finset.univ.filter (@sorted (k + 1))).image (@output (k + 1))) ?_)
  · unfold a
    show ((_ : ℕ) : ℤ) = ((_ : ℕ) : ℤ)
    congr
  intro O
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨h1, h2⟩ := (srt fun j i => m i j).mp (Finset.mem_filter.mp hm).2
    exact ⟨fun j i => m i j, h1, h2, fun i j => out_lo (fun j i => m i j) i j⟩
  · rintro ⟨W, h1, h2, h3⟩
    refine ⟨fun i j => W j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (srt W).mpr ⟨h1, h2⟩⟩, ?_⟩
    funext i j
    exact (out_lo W i j).1.trans (h3 i j).1.symm

lemma seq_u (n : ℕ) : a (n + 1) = u 8 T F n 0 := by
  rw [a_tl, c_ini]
  exact tl_eq c_rng c_step c_fin n 0 (by norm_num)

def sqT (n : ℕ) : ℤ := (fld 14 (V (n - 1)) 0 : ℤ)

lemma seq_small (n : ℕ) (h0 : 0 < n) (h : n ≤ 18) : a n = sqT n := by
  cases n with
  | zero => omega
  | succ n => rw [seq_u, u_tab (okStep_T c_step) c_tab n (by omega) 0 (by norm_num)]; rfl

lemma R (m : ℕ) : (-1) * a (m + 5) + 5 * a (m + 6) + (-10) * a (m + 7) + 10 * a (m + 8) + (-5) * a (m + 9) + 1 * a (m + 10) = 0 := by
  have h : (-1) * u 8 T F (4 + m + 0) 0 + (5 * u 8 T F (4 + m + 1) 0 + ((-10) * u 8 T F (4 + m + 2) 0 + (10 * u 8 T F (4 + m + 3) 0 + ((-5) * u 8 T F (4 + m + 4) 0 + (1 * u 8 T F (4 + m + 5) 0 + (0)))))) = 0 := rec0 (okStep_T c_step) c_tab [-1, 5, -10, 10, -5, 1] 4 c_rec (by decide) m 0 (by norm_num)
  simp only [Nat.add_zero] at h
  rw [show m + 5 = (4 + m) + 1 by omega, seq_u, show m + 6 = (4 + m + 1) + 1 by omega, seq_u, show m + 7 = (4 + m + 2) + 1 by omega, seq_u, show m + 8 = (4 + m + 3) + 1 by omega, seq_u, show m + 9 = (4 + m + 4) + 1 by omega, seq_u, show m + 10 = (4 + m + 5) + 1 by omega, seq_u]
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma small : ∀ n < 11, (if 0 < n then sqT (n - 0) else 0) - 5*(if 1 < n then sqT (n - 1) else 0) + 10*(if 2 < n then sqT (n - 2) else 0) - 10*(if 3 < n then sqT (n - 3) else 0) +
      5*(if 4 < n then sqT (n - 4) else 0) - (if 5 < n then sqT (n - 5) else 0) = numerator n := by decide +kernel

theorem result :
    (∀ n : ℕ, lag n 0 - 5*lag n 1 + 10*lag n 2 - 10*lag n 3 +
      5*lag n 4 - lag n 5 = numerator n) ∧
    (∀ n : ℕ, 9 < n → a n =
      5*a (n-1) - 10*a (n-2) + 10*a (n-3) - 5*a (n-4) + a (n-5)) := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · by_cases hn : n < 11
    · have e : ∀ d, lag n d = if d < n then sqT (n - d) else 0 := by
        intro d
        unfold lag
        split_ifs
        · exact seq_small _ (by omega) (by omega)
        · rfl
      simp only [e]
      exact small n hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have h := R (m + 1)
      have z : numerator (m + 11) = 0 := by
        unfold numerator
        exact List.getD_eq_default _ _ (by simp only [List.length_cons, List.length_nil]; omega)
      rw [z]
      simp only [lag]
      rw [if_pos (show 0 < m + 11 by omega), if_pos (show 1 < m + 11 by omega), if_pos (show 2 < m + 11 by omega), if_pos (show 3 < m + 11 by omega), if_pos (show 4 < m + 11 by omega), if_pos (show 5 < m + 11 by omega)]
      rw [show m + 11 - 0 = m + 1 + 10 by omega, show m + 11 - 1 = m + 1 + 9 by omega, show m + 11 - 2 = m + 1 + 8 by omega, show m + 11 - 3 = m + 1 + 7 by omega, show m + 11 - 4 = m + 1 + 6 by omega, show m + 11 - 5 = m + 1 + 5 by omega]
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have h := R m
    rw [show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega]
    linarith

end OMA.P_oeis_a219520_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a219520_c2.main :=
  OMA.P_oeis_a219520_c2.result
