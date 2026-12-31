import OMAStatements.S_oeis_a219687_c2

/-!
Proof for oeis-a219687-c2.

Known result: @mariebks published a written proof with certificates (2 Dec 2026),
https://github.com/lefttosolve2/open-math-agents/issues/184173.
The idea is the same (read one output column at a time, follow the sets of nodes that can still occur, and check the counts); this
Lean proof, from the definitions of the statement, was written independently.

Idea: a node stores the previous column, the current column and which adjacent rows are already strictly sorted. Sorted arrays are
the paths of this machine (`okp_iff`), the minima are its output (`outs_eq`, `sInf_lo`), so distinct arrays of minima are distinct
output words (`card_out`). Only 105 nonempty sets of nodes occur. Each is stored as a number, and one kernel evaluation (`okStep`)
checks which set follows which. So the counts satisfy a finite linear system (`u`), and a linear recurrence that holds at one index
for all sets at once holds from there on (`rec0`).
-/

open OMA.S_oeis_a219687_c2

namespace OMA.P_oeis_a219687_c2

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
def nb : ℕ → ℕ → ℕ → Bool := fun d i r => if d = 1 then decide (i ≤ r + 1) && decide (r ≤ i + 1) else if d = 0 then decide (r = i) || decide (r = i + 1) else decide (r = i) || decide (r + 1 = i)

/-- The sets of nodes that occur, as numbers. -/
def ms (i : ℕ) : ℕ := [1289991668049577922035022121290604563066215967288992306940748318295155584833678475118067625105673573890401722282263812527068702112981138749160934950249073964355119572076945034971998079814010049750183493447267013229797190893680786566297603621911484216544355616825065593008935758949764552092894746601616459521276495187348980996162802882250622928951377193705857156485999139395502650855580801808845974852184350847825997943309978773616489185579845119585969626849059801274480517074050780348096575269707052130281072315317105977770024191293989930358657120902554325793755316025227816568320821693509144104010884830634679290847305004535950382586410638507907977487367246972575297828622962084165228273222985227953419880622608420193128058956633573389761176670648038860178086022931533807934441832433962337623308535065805038009517474281940386582035860793001591926790700659021039362075847198549110017652233538468010558796857344, 213430117864885502716312284757794254179900530752359555342981684440435999887486581003929511448234035465687316775090518836252387406016923173715216432457672605971680056150679345962540634357575337169157443212659229117558399147392533428905152727875878641506116483467666305989132747317972376735622094559877328603516321173302208725146209172004967147905752552489912336936774828713048924145039651422237198293295604640855317696520980102270000595157638122249174655136714119640899763841133956342262370385727202786962243512094570147493678900807193228537827018557710505011073422397082019354637446184040431566256050889521451918758285349089699075806504240831758208245685411492681478108761468275717038470627422704793205044420179071942337407243963916736695311582984873917739775658099840612330628974502969913431216016140481152714301631694282857410557611711229142761473, 1669748674537288998881645037837726860836928332268377095008718271160233039046300894809511643797328326240869530746008440329515830978231643732450004715593190218222959725239503957952376668249354865540245441496812287537447146049639319746165887596537709590878632214756480508548663438631756564395725253467624856105998449244276320484797787457142943826583450774176970642312516000248053703876377065989988276877966759908513425261595091620167611585271179692944880746174236427765108622524629216780792101762869276587872448286145198229165911723458217709246212067769468122739528553900281784209525814952249983356602489224181902733855416951972475535663624925553097725313297550855545292408462722028306965880123417299476640790688223923993695384185153648458947074565093681511773814808564804958706512281882694630744419873227714129986690518936672019849306440102445089084669952, 1683517678991934951241653679995896423873983618208313250746020932596262037645205776034402385967718602900332701030313986852848453830605984671536053985247927909868613670050709713667183958929072622585315773137462924246986710207833268598226578608103005165351108320404318563203772417141089203142126926326988654919426374918044506758333966135251076409522661999022491507916816132188560731342188416198617391654500432503914751688227334971297989223339860439238527089432051726519001584807149574614566410904165276484673129238491619261835124239976391542691472852910231376021466116560529091116744723285458828040134160979046699308993800040973033908211709188853809661657194425874516168635486024680307898037542085065421852423348534078487823466656849928263472023052611800432049642028822644413687956985903018077215424550315089100651417434102763499687880553022267392487311015936, 0, 734868714160650249244758083227812991252847755569434384404631838407391669578401980018541923468416736132356997017428384640609769374896387328203336571923004430955752374350727957481551695631690645673109312692810895631242509565412944886617035897279810292866569201790776418150606394116526035791058430299762822758296780646130402780115393459453095438060670752648600472576625105997464663509803780899098464178617101865552088725409189548324933746360900394271075594740561336840878318216490057437860717024564360338971284611978482432776545886685117799453447837016238167010089893888, 161753328855753514726590998418095711952698309731705519223099047280825045417329064508466335887256607447801629027311898912540007791741241742116053562136995642939155314083547331308111845640615090957129471503413092531501772449939083066611365341628327274489955170171913233622144169791217745703316830545707842355806720777770952959569922200688411584291308404602262167064677561026483725948018453730832569872327295526300592767518304784667539116142550225947300519908963800689147904, 57372127597416033461577968097549755378202803009508008944463438476086887027540426983859109278725811307031626025255781870041903660526148781945569153668148265820597722049830522133344135324835365764750652344335120505794270940893891767243756068943532044188554122140729059106223663147474379448903665164050610778410996297595029212715744019868618661326941199975751325319191827505465764796904867860362405118140211614767640575155302747799639362537204059761368768373724430319162876351047570027064008483608472274059040962924405724490185141417149768162567823321693060215790533158650405185093910010953160335362902467793786769619741302318214834431121870564875182832728304381313693076077950468706629518815573942502716448161355142262550390424611651052306459719581298723327167545772155922105279135721615982825123791204204561857879972957752289021026260047425801343875747547965292544, 115690453976130989813476114376646792875873812247111288436441720122117853176519674548128941098171531379003835175112705250309729178345898048417994463224485069194421301915621326108641269312258785561806115447333737152853333550228372026402670699516409724552033321495840603618014584247165567125026169415286682800671452725645373388791925759949998174843150980106617359919047206019121299942792662922289573401166443021154708007566355070639391398156882247675738703877131670073271163669102046239197992640855802442887502965268846225594648312876727319807213819541140194940884409033593543212848363271793237173105557198605291991204511104196223060924543588895154193231062438655502320503791963130813906130365417559206173763403097015633724833762976120872454571979691689255105683466839070699066110736938982899149264049218214234593960754128703822653399430464988003653250029791462559842304, 3975093730295006126887912410598827212361310488193498034455521300275850445207053738278219040062056421368474025085468017313342245532900667949644086059665904629042692458986685977254121557536639167013074020312790491751721765462483449477765753451843382258298810929015113540546175326340903131994241026678030431654521871997687718812281819742413421814107213413930559932634027420077986048364271797568870619032399240953644282977355326969340025301123712231678703159144100274124274945631705066017332884926606905365501700687707631518664614363066465106035280748814647004216775902238631073280479856151821187369235587785976231280008999267296143787398514963634628587898154131037035169397606032186122594562392959980156686223114420965856996434312041768666384834068243030962329368473624128192519373343182465321510452037652634067941099424840248141211907416285224698182891860517048918966476363268096, 167215216380845396188469573182701335269412402621404225953763868272624650059757212220747170569735883586534825581579055561729352777025797641034232249990862708512138792310190319524391865777534426243187867663, 16513503550294685451544898818327514239840767176853975167802383315690690846092520039889051487222451822273670098539358955461416998768827163827303360525804893815254213361195036254759607765802490960266127288543104908046129959647965033374946056014885586301607177741274185728, 1321848764443422176610778400437021082599821877812183212865763029535370989186634234692484498507167696033034176753171432986644005337170180724030168723726500921737441960417474207924365888453459322883446353432990290997791814069676391999176017321716293232110197817835329159168, 4226356249085321970818718279332132852150778608288972177023685672213391220453798875795338047101257503157395159946057029431058780476021484298004311827703516615267093471992040673349852141411411528424193863265689507233184226342012493910707175190136291811916308647181903986688, 267900873164990662260771741054061141097464011075597413628059072480559293126814706235956583014530445270845860311601782744425757086043443786942324111026777512977473949489610519567387468530623425872411294671260744413415530142749869606269064463096346111454585341083648, 1047947525751289093411318543077806989249422491221554533029707217002374379461276729304111377950980139561579457841849162723613055156484208981972809863284029312104648878782206130095445210234610555067339329194144508247974299286769150177749505567012248869989624260203642880, 1056589062271330492704679569833033213037694652072243044255921418053347805113449718948834511775314375789348789986514257357764695119005371074501077956925879153816773367998010168337463035352852882106048465816422376808296056585503123477676793797534072952979077161795475996672, 631063945830608166671916133966409387692882168862020785633162856927179290889053304400373368328531167350009436294756241762040652288098850874173661623118939226908682547857352317419827868999472297963110009528243758573223182112562169580801099162906460885636801878734983223844443218571652393587286626408547078956910967938978539479140751766719947783204145463403430222171205533696, 49998035366739111332125766071521150397226685059718617457800344171867755823961698294288057272897884771814236978856354416579538986303410663050774390134797356268997078770669362165350506312559713494876319981487898396330636946579635474000937976692270343792832458417700630315610039640299363543522783210333759068938169776290264725512503227791098420533219652500519964239125759954966433092494398454826532864000, 1535939692251970808772428955073223962303885259211155496380582692808303981572072221954581190678699248743332846487752401879894078882858788182307154267594733017761103535183145337938103112216284351445584241592917738879710689582600860925890652572360286914717402900357673058925113105771201656151149713847369638084673575615422403601294933412637867246757329343063592771567448245122991420794112723584667752452849664, 19287677706040321061122702274271256065893859368410111772476956970370659824856031052471024621792585496481704514382812937940938537242389553756309782308754546129445797535364463430355749798838192947572936860299837579554291361239774063198962030437927308246545271658619922108763167094394258092294822714969689435195706686577872964968866920534508553600413688227943698756660638339315447311441514517615391368265684414848801239889150445064235766710596364029153589188974608384, 5246120319456968711313016921664584020286055711618634151366815495964074333616883816580087648234240217481381566408509907480191661901384264606548458272164169482996203484129557438555744837603302048755996599621152966820033594646399312479886785519341452885244656183516921765873409377461880574991784447330996730946005041597780834388356967149892271650027534384257904868740340093654125617713942149608410411067030263150792110188343421061409118516984644994535917169207848992768, 21561845106260112070487960238349738800600162625188254944307873498253778488757334079089471585430744404657023540958057962270765053332452292183125706245178293759940791199180889387337224556885262878763694498825987632212051284927350619041477436277051551464861318715611179858396970171956957206690016170673359627325094294821647580654404301034095829351689642838360560104875528207038185966742188680993853756426769688022466691058015957116779032532990529838391854751117713271160832, 485259986567260544179772995254287634299022365373738924530771834282359437247558123123797274364216509974213847549983279120015265623449632659932582445554147021004681147507259220804600374507201006735159582969977931073551404228413555501439396488542900029031952633647564801219606564687392093977886794221368888145938282970459834405679945657087794517798565045125592214641702499820623437443978095995649668911808966991720694584480789373142838762277598863059214605071765448683421696, 131990716346294868016898254709166114909747788954073129958170113969469997488416502667663681551669898931068780179391841819339713141011178669707063515959796927219592762039359904700066681495131874769203241463657765803118736751750988358799822531751136765739541858307972301445558516098418368486208750197656469472536791532501212929764221529302375526199597573432372488301311644666363543642380894818847631876074231401020213354188861204824638118360119533559081989515370934667592073216, 10693747232444733515800298238577859465336190704975661129059616918783164431492361182151099251763905866134984491763001782828502027767483193430283231601395592311102553130341809555561510142167253735142138796695666615141708601228499099475695924735625307844989135654625372526797675442016422105240903770023765140770363805439125321283287389952647142316864785282066448017963922844464318237584721368316946088141661339112791592566779429738015951390274864305262971825731239177415821442504094119618249780972318845145801382197219681006049299127845992908310259183290155008, 41830718283431931698757339254934351574671917917983030582197721336372153509502681228810411971197389132044492504491924255798132302998196149405011681639016528880190174404733933900057982887061298577693194244000062877727507775810109829118960999105423426419098732439852476496376317497630152011744179536912796783525460562866669980363084440051317174221371246038528868617854395858368118825705141849046152088254705820758709033681973999977217511818501816310497169790746521485328753731530431859058406930190195325349761763029388692320302154634309893875607322754221059604480, 42175660821892231935534784390944271766118443271891321418998613315392083883057964877097217829913724525502582473452042277353636901681381274575489931813762880564494511842902201416526153330560757901349248891919817242380768455315251657863695815959585071904646992756587259994869512977302917572948716155863339230848070514585078212816540028664663420458027476621246583595995472107292508236329418095678286511628621548757580849713566893269337336223651308211149884913944062031730849300762744343311565485799148320648030567721446420613897261632525126231258484677240482495987712, 2874585071928470484612295935038720746242911830197336426136112847127037033734490257632860998409274884523470734779359164396193865908134643339002480498200634706301700821261896218914796304058495023015737350396091428508532683147041945955745375754516461963236663129987530777864719138579744966303197744470286191826173515213601593185350558011310077200062780256164016746649045630424462692567128134091107072219137075492151891309501452713991263333423340620322955612029047571283973457365778701814597425904426303715668904537640421126206465775883133339599426293879937551291332721377280, 2898289342675449871993098867672270812704237995443271384973173716143346139120362361911187359873080597417387354992308956890291710710084799782536408645078104555572127154187994316966155239735038920436297892239357659365156891118839091848549676083815243864964276229028658723971418976399417940179174882793918090269540115277516830938386679535834111067435605644122538484744490068238424415693527836858381432076205651991594866905530572385602022058757416167592080292152856332794868992337287276955714721601115111389385805042750809829647183709050415792984430793780239805560442788125868032, 213430117864885502716312284757794254179900530752359555342981684440435999887486581003929511448234035465687316775090518836252387406016923173715216432457672605971680056150679345962540634357575337169157443212659229117558399147392533428905152727875878641506116483467666305989132747317972376735622083866130096158782805373003970147286743835814262172244623492872993553772343336351866773045787868229007123410636254321169472122319698887823091069664964781905736455911317305835179301080527820867708447871565898578943694602217238287800345189472510293341207990451265364531572231561269599170062931080444285537869463308113170362283978362513050510486471448040690710739588007673117858610033771816784487114552331014078084149034165608758295460918276584766804786908109296094290496776229944503710084856644688656027713241727379820524300865879045238925962550094958935670784, 1669748674537288998881645037837726860836928332268377095008718271160233039046300894809511643797328326240869530746008440329515830978231643732450004715593190218222959725239503957952376668249354865540245441496812287537447146049639319746165887596537709590878632214756480508548663438631756564395725211636906572674066750486937065550446212785225025843552868576455634270159006497566824893464405863354735912928493556671240705464724235280632353098625534575855523203579919030466354809761020445261890091058239260610702494057500606699547148672034119831013060506967710285484247300080732211806429524947143774666001569473705799147973888682768765999248283807569616009617863321590917132821609297586797483177327092281010809883235445411961317421924906018095547664761506526858223011546841812295104440543120864140483184528264392386891162168055449165447883029194692144220078080, 1683517678991934951241653679995896423873983618208313250746020932596262037645205776034402385967718602900332701030313986852848453830605984671536053985247927909868613670050709713667183958929072622585315773137462924246986710207833268598226578608103005165351108320404318563203772417141089203142126884151327833027194439383260115814062200016807804518201243000409176115832933074223683634124358502474091889072026980461637398051325653590023413733408046676357962594920208824317585058653819013856665061655273356667430748470036304010177260544160431957619568205917474788761471247047551788199171774568246375638631982415827434660947950287906674592719008117121266997020250625288959157178415183486897843961681666457358837484734125392589183054819548320029381719350924488372007742842058846316491763314368753112472399711451311068727680059164337177027576341558512990209339031552, 57372127597416033461577968097549755378202803009508008944463438476086887027540426983859109278725811307031626025255781870041903660526148781945569153668148265820597722049830522133344135324835365764750652344335120505794270940893891767243756068943532044188554122140729059106223663147474379448903662289465538849940511685299094173994997776956788463990515063862904198282158093015208131935906458585433884741956667299597611629719672577511402710064967468430533627042759218865448172290047075103897408769932797245329505596500795594197708012451490995762769131410363966433261325416184344075538879137414389126403760511793906714128740132435490949576385116301102864036693955389047358208919201081798615292973840240333723762167758533698936844353940037724751691386878737380372907706146527647142754184296644714069075417494630023544071364985844880641513206422596927809706806241331773440, 115690453976130989813476114376646792875873812247111288436441720122117853176519674548128941098171531379003835175112705250309729178345898048417994463224485069194421301915621326108641269312258785561806115447333737152853333550228372026402670699516409724552033321495840603618014584247165567125026166516997340125221580732546505716521113055712002731571766006932901216572908085656759388755432789841692156013811450712197817715855644985839608861748237169571183131749977482078954197513862311200277556342963563085228137808377727386502799763200643504563348855264911166282160437614617143794908184096910443255015287658490014474373572717516687226813476153289510070692577694165434082079376269602977047748933341353554182168536191485061339231740917363456286979899399536398772888597846733411789155022217381784037874663413171483784131106944994772237606446034194223413444469348674433974272, 167215216380845396188469573182701367473889841562004759984572960209428775549757469201609966424992883406004602782828306215165398191690528018079357418547517718786687114878857846724035722370768704946869108751, 167215216380845396188469573182701335269412402621404225953763868272624650059757212220747170569735883586534825581579055561729352777025797526033209747926414834385652561742056160029298915360483681926201212938, 267900873164990662260771741104947301898210480910484302200109865339466772680633649788772888865228630202121888240323350461498593021978201648800912996427969022616315349877845382367355554403560092639682983293497157140389817220340732198827466137254795079053245639819264, 1047947525751289093411318543078624334134367491650388805367121139947625140701392053868798087843127518529015149546035956347452558096144775735699873885257577662653425873574900202223528403301859601343165665281141863837252611687532627453702028302270517878967388713433169920, 16513503304288374005272481682632567987232637598920401919483679375036424702103055177038514064895863737008440134866012133249271326827512821316049594735519941634968162235612876220438112143549980254431843145953385636499569731535790892696127963849148559995572442759042170880, 265243579902464740996969425703324316725099981931954079652380663601893281398414226930942159846915773170263157544832345001982799745145818556483333351857674619119164359288074696189696378442766351568736409906185622303010356490245016288066690239822854129370296897367235887104, 230002045004128895748252972461136268318990185900834101488633973309442, 125796827957499039977595153536512374500469298123649928775254459273688382033943675908826890933780660905864062137380685785334126231401313794656410393829197139674597949440, 32078680610983101494053213938400287026471278964753524739845369328096874087615986617368197726990497885381057414557339334030151396881491858901815403669533783440223117508608, 631063945830608166671916133966409387692882168862020785633162856927202698016813504133812469816938795270938369475571298989809251200518739268373130801096973686299301414248149992437765394782349618777311711158388076619955202317972894230291669623271975353472113281027305518515105062946990119105219014312614742275231049238026155377972101139905329684761239850161344294828719996938, 4491599828987786711815687705035457986220763535221355090948403749738229752613453218050844893658065423706625753182593561226665419724106961967563923652369383684089190832265839356328955228411124566058807738229385900095937208762556846148918696427651191677939716239799112171520, 4508113332292075085820960186718090605094156973566745327754776001164226251439416672443015430112449839477088536996108906307436171992043035373675410960361569678608777203456242776738343699481483239425568309413143124752266467444319085714818222325657090673636460644195874373636, 5548205013528744147429496679769153934750600486101155389889448701748762209640433110487822545608425199190429336699228462417702785813191665022034480551430017537004535432409514881274218029864870851307640216698679798230976040411688885909883192511852585044026506465017233145856, 631063945830608166671916133966409387692882168862020785633162856927202698016813504133812469816938795269864218962223922522559615413324300734106345959356655112342547905661941906882381033668133474563641202039855944063455231122016191250688075499430585049182873293668068076593708739027106357846401950923709126933980798708170245668997194035441925263800566477116403208882447450112, 49998038346126770476135588433494689208398361722475780207651850590113895502711845159242648535533466636932640072430648969306235219362593983986527362423132379813630805661642804836736440240582704101821604796148252375669165820923459687967245677650581959303856628477846904196191806746420511117609347865081902894622785859696719154524818296264033883185406156578770846017292052914814475667616761052769837645824, 4812561037685984706978845998391053792042984232596672275524511298706487621947259496231712646770123573821272888628860919366836086030910568245051273894118848522936035832651486149193753745650340177356598671045777895698781003443139513946015780057048809146358190630661712899962134179557520032969691266483677230268237468127033966752690228373484958067598526559784704499584138373512810521111240892208404769282195456, 19287677706040321061122702274271256065897401004212064811855707938970579810024649573507400633814721964107771025107556773959815075882377824003379145192871794039060886885172204692078012407501418890220478757751515077172721336146853493752131927187141068448188053410968640861840064531136538879174404653336775348007090497056835404152851513039187745665125806485090676985589891130446998596519643415997416049192710972283462289252011323879043011193413801287644595303336640512, 21561845106260112070487960238349739043979521724884847896876952937921690745102827697057439489094048451351754478686596820855918980211468848547180599682259914898704079873622597017649853872112487358189364014675469396606116757036040221727808149394072019338670931568702891333178793441153118757895063193419573182539214470914004502298432708775806063611906752130996695707144898234743836484124963453846955299051196973380288427523800075778468593770221949850704995886540015051735040, 485259986567260544179772995254288631180877237730983658253721219162128039238699982320593807769109885235831768486078443884805750119901447527101425963840467205379111558020493674565130049677912474462701919889455238031643577985606168104649997415858736440156126879911215001925954675314869807713759399389859610302974524244753785459620303767132914047647844707763203641537042133302967956643823565601953587501463127817358527148332539411423281589977495233493840695761513541915377664, 131990716346294868016898254709166130859857466911789045697737304127546295120274772414812426086148192935254666914369364455576360892954407707581765012252378050169583648607571655960235156297863258252843918854369402714448211531866070160451192146588190148317528646248190704656860085868458011905982711880352321027049371392889916146627267259063097438677186048034574271131637078802081055949578422332548494573508697974230418675210489205437125203603317875486036006966406904159303368704, 19287520822969244324220302645671685073163979542794116609278977576360611069366613983823513928389963579999911675598336409127151922593199812213295459716126606167195111402423732413852933683720139969454578432392237390606281922462014685129289414715295289915552093963304252938246757901497915230723225970107898081523418588728964244339973038829948616585349849730173803363694937587995295887289538980390688395529378413807645550750545916111483999654659267135750543849845424128, 5246120319456968711313016921664567858143385853474964006100560477352419912663364853754780721710220324317510386015914292226720868781419789644090424992454806732462069317984778784877502051942251084545824521348368066105196501918372823358195514235728019565213707735969824441995407493062163916341348680264910448001487694415421592102981261165291496654511738319755159819432475771728425928883799405467766606930043376819995891962916237176379118181162091629399811934240483835904, 323506657711507029453181996836191423905396619463411038446198094561650090834658129016932671774513214895603258054623797825080015583482483484232107124273991285878310628167094662616223691281230181914258943006826185063003544899878166133222730683256654548979910340343826467244288339582435491406633661091415684711613441555541905919139844401376823168582616809204524334129355122052967451896036907461665139744654591052601185535036609569335078232285100451894601039817927601378295808, 87993810897529912011265503139444071289795299983476781392257679260287899114991578529392872856287167952650557874602053667480926176693042767179808511875670910496398212503502686046654962729177455351588601845534631564969332907795631638649425149555073382967032309558575399893271820808932364517547846237539029130187001068204574214221799109614676379973868890754181064590765951732336524992521420707998133684904665409610073795785364803012263050492346908397069987193235299947824283648, 115001022502064447874126486230568134159495092950417050744316986654721, 19287363939898167587317903017072173513731253479242261071944751127096672266471996164901250463968220818780375364608541403407201276103360593858015409947309888774038970790515106974393160370403762469274199558221390080826555342070690098962558089231907102118514377726358577520146769904448944533528723033663342313132218734247764214153085336359674133849296150032494266302208712627399817131096592943719334645149182658167425955913357297155662292893806051094392018509991247872, 43996905448764956005632751569722035644897649991738390696128839630143949557495789264696436428143583976325278937301026833740463088346521383589904255937835455248199106251751343023327481364588727675794300922767315782484666453897815819324712574777536691483516154779287699946635910404466182258773923118769514565093500534102287107110899554807338189986934445377090532295382975866168262496260710353999066842452332704805036897892682401506131525246173454198534993596617649973912141824, 32078680610983101494053213938400291387503624738394868035788216656124080209464150741276559415931692969216786094944879291176455679462885223476945041266601384647832889196544, 167215216380845396188469573182701367473889841562004759984572960209428775549757469201609966424992883406004602782828306215165398191690527903078334916483069844660200884310723687228942771953717960629882454026, 50886160800746469834886888572050792858907479553818943552816305850698184931276027928721567717072835935934757861858588885401191509638841400388234862799968085872936666767271688622236412726974287077590862592558401674158448967598660298735616, 817344884945000428834272337413922945250761240115324564686709892147378967435691704186793623839502939660566753727064021973548350548776994792694072128083193067249046275826336086997355589278312400763477275952522735258269008977764453229527040, 167215216380845396188469573182701335269412402621404225953763868272624650059757212220747170569735883586534825581579055561729352777025797526033209747926414834385652561742056160029298915360483681926201212936, 50886160800746469834886888572050792858907479553818943552816305850698184931276027928721567717072835935934735680501035918882314882325368255718607371303365079340335302930626771651773967721989967282342029475933622544470757739024028505473024, 817344884945000428834272337413922945250761240115324564686709892147378967435691704186793623839502939659113076278472808192449702933000985723986789406708556946686065877465057510770559742625930299335950144830997692045736653110695249972297728, 230002045004128895748252972461136268318990185900834101488633973309450, 1194512302072122387197932778784611198155544659575451390095996433561903900677945076904542622435688579082, 125796827957499039977595153536512738008556876138961278943667657168534237364590005979883162084335597805176000686122368818138664108516560675033732277683078205502585307136, 32078680610983101494053213938400292841181073329608649134435832432133148916746872115912679978912091330495362321740725943558557106990016345001988253798957251717036146425856, 631063945830608166671916133966409387692882168862020785633162856927202698016813504133812469816938795275428937479302961355440656991911782183096787212634664477399798990726562022585287509592033541232471554387828363263844456721134157930921192335352126173359442895057593605950953482137663051038804645968641268447236911595118830874719697540442119991697336022805000533567155994634, 4491615951257413654724817109936120721712905834028912345633527283695414404526983391538988033833110823401080546712714205059938090694186293947533402594504138383187762064411504712936754994512017969201591750882257421422679983826185762432206398714318512091047429303221757149184, 5282945311356652463523397849165166065188473260361215221279607090266739025567248594744172558876571878946743949932571286788823475595026855372505389784629395769083866839990050841687315176764264410530242329082111884041480282927515617388383968987670364764895385808977379983360, 16513503304288374005272481682632618873393438345390236806372251425829283609582608995982066881201714435193371410893940854816988399663448756051730095771438823949850487603868594827809415508629320589734773772725037410467291721503073234725603897471693030753311466787547643904, 265243579902464740996969425703325134069984926932382913924718077524838532159654342255506846556807920549230593236536531795606639248085477669559611824665867068822097360273798682979103086999713037634613874963696392862752982420544352238211521237514899866023407592617208184832, 16513503304288374005272481682632618873393438345390236806372251425996498825963454392170536454384415802541464424498446574823966206336364793615112046387054030307803027314483629873539212346918089298453540630545364605337445606470891489921017693941126163132230540863624708108, 265259702172091683906098830603987869562127225739940168609841611482023184073184515743649986731853320243685386766657175628879310218164809649529090766800621767920668592419464039586902853100606440777397887616567914189495757484173268521499223524182220279131120656039853162496, 4508113332292075085820960186718090605094156973566745327754776001164226251439416672443015430112449839477088536996108906307436171992043035373675410960361569678608777203456242776738343699481483239425568309643145169756395363192572058175954490644647276574470562132829847683084, 49998038346126770476135588434125753154228969889147696341618259977806777671573865944875811392460663505937398427815596402399046180282836937342401104712661157988944274140926728913290080434570543014635697950318272482665456534984577857080890408194082030315411759451924986842438510651741035695364265650960938254728814143097034787527084977835043659662219696718862411258838113956742013168990282606623103909888, 49998036856432940904130677252507919802812523391097198832726097380990825663336771726765352904215675704373438525643501692942887102833002323518650876278964868041313942216156083501043473276571208798348962388818075385999901383751547580984091827171426151548344543447773767255900923193359937330566065537707830981780477817993491940018660762027566151859312904539645405128208906434890454380055579753798185254912, 3276621345434013898206417043317829829739098973385516779143928605898183640375187274277131456091424325077940042141108517486942007148051780062744119626524115505174932297468340811255650633434055825911014429452860156819070313860538653020125127484688522231640787730304039841037021073786318376818541552636307592183563892511611563151395294960847090820841197216721111728016690128389819100317128168623737016829345792, 19287520822969244324220302645671744506462904122759232754832106005406681014545722494066949163381910969075201458755389850230426160072544470524564413981996452691097201598359708621757107789853428418716328934854829018583779768301989192308815653329146000550328946297848606067201627815716427788540110747708676623210198737336154154373971514316573666896716047658837650809639039774285744197787632930135049958349001937925912169733392265515817682191151866617040566906301448192, 323506657711507029453181996836192420787251491820655772169147479441418692825799988213729205179406590157221178990718962589870500079934298351400950642560311470252741038680329116376753366451941649641801279926303492021095718657070778736433331610572490960104084586607476667950636450209913205142506266259906406868649682829835856973080202511421942698431896471842135761024694755535311971095882377067969058334308751878239018098888359607615521059984996822329227130507675694610251776, 87993810897529912011265503139444087239904977941192697131824869418364196746849848276541617390765461956836444609579576303717573928636271805054510008168252033446389099071714437306823437531908838835229279236246268476298807687910713440300794764392126765545019097498793803104573390578972007937321807920234880684699580928593277431084844839375398292451457365356382847421091385868054037299718948221698996382339131982820279116806992803624750135735545250324024004644271269439535579136, 115001022502064447874126486230568134159495092950417050744316986654725, 167215216380845396188469573182701335269412402621404225953763868272624650059757212220747170569735883586534825581579055561729352777025797411032187245861966960259166331173922000534205964943432937609214558213, 19287363939898167587317903017072232947028407241306400697808504071842782219066795414626497692949099974042631892403222926501037244262711117045749682771121111343133516311547212551436203172205437947212179111958142959994838200457124890865499379471150932652469839184728571272563191100296316697905816842080577898413306977615472904595091515593959588128306288832584624633688188418124489799055622444272683867505292903568362050214773207152592353188889931946436538509266255872, 161753328855753514726590998418096210393625745910327886084573739720709346412899994106864602589703295078610589495359481294935250039967149175700475321280155735126370519340164558188376683225970824820900639963151746010547859328535389368216665805286245480052042293303738333975318225104956602571253133129953203434324841414917928486540101255710971349215948235921067880512347377767655985547941188533984529167154375939119509049444179803807760529992498411164613565253837847305125888, 43996905448764956005632751569722043619952488970596348565912434709182098373424924138270808695382730978418222304789788151858786964318135902527255004084126016723194549535857218653411718765954419417614639618123134238149403843955356720150397382196063382772509548749396901552286695289486003968660903960117440342349790464296638715542422419687699146225728682678191423710545692934027018649859474110849498191169565991410139558403496401812375067867772625162012002322135634719767789568, 125796827957499039977595153536512737986375518585994760067040343695389567737098509376876629482971761160259030223677363833818868859683444050254602589991849630870792044544, 167215216380845396188469573182701367473889841562004759984572960209428775549757469201609966424992883406004602782828306215165398191690527903078334916483069844660200884310723687228942771953717960629882454024, 16513503304288374005272481682632618873393438345390236806372251425829283609582608995982066881201714435193371410893940854816988399663448756073911453324405342826477801077013264455300912111635853191098610417642007872912296705822868483558720522250822718444540041419340906496, 265243579902464740996969425703325134069984926932382913924718077524838532159654342255506846556807920549230593236536531795606639248085479123237060415879648167469713136282867390261824461635833600615012236242272619658599634802645779765342642762558112398379274661820465414144, 16513503550294685451544898818327463353679966430384140280913811264897831938612966220945498670916601124088738822511430233893699925932891229069441501936919492623744574519794648019896807797716618023599360016854482671633402985360887442512353497613211427852639579080975450112, 265259702172091683906098830603987052217242280739511334337504197559077933311944400419085300021961172864717951074952988835255470715225149082775363702778648219570119815424671345514774769907539191731122061280480916833906479171772505044223271001446962010122142891586623635456, 167215216380845396188469573182701367473889841562004759984572960209428775549757469201609966424992883406004602782828306215165398191690528018079357418547517718786687114878857846724035722370768704946869108748, 631063945830608166671916133966409387692882168862020785633162856927196869004758355384947433092810960924751066688165817375349738362031559084378081050120385521742614913978319405609436779439306144173568008590733267539608977318991302966121118019922114865682094256363694989335278136844371982881798872427834991214154946233208903332663623417500551686574814075844083686683113947148, 4508113332292075085820960186718090605094156973566745327754776001164226251439416672443015430112449839477088536996108906307436171992043035373675410960361569678608777203456242776738343699481483239425568309528144147254330915318445571945386356485152183624053511388512861028360, 49998036856432940904130677253138983748643131557769114966692506768683707832198792512398515761142872573378196881028449126035698063753245276874524618568493646216627410695440007577597113470559047711163055542988095492996192097812665750097736557714926222559899674421851849902147627098680461908320983323586866341886506101393807573020927443598575928336126444679736970369754967476817991881429101307651451518976, 167215216380845396188469573182701367473889841562004759984572960209428775549757469201609966424992883406004602782828306215165398191690528018079357418547517718786687114878857846724035722370768704946869108749, 1194512302072122387197932778784611198155544659575451390095996433561903900677945076904542622435688579080, 16513503304288374005272481682632618873393438345390236806372251425996498825963454392170536454384415802541464424498446574823966206336364793615112046387054030307803027314483629873539212346918089298453540515544342103272997732344405259352883534446033212715179796546638053384, 631063945830608166671916133966409387692882168862020785633162856927196869004758355384947433092810960924751066688165817375349738362031559084378081050120385521742614913978319405609436779439306144173568008590733267539608977318991302966121118019922114865682094256363694989335278136844371982881798872427834991099153923731144455458537137186932417527079721125427032942366127292424].getD i 0
/-- `T i d`: the set reached from set `i` with output letter `d`. -/
def T (i d : ℕ) : ℕ := fld 8 378704559035737116479655756287997344598208614043957288763440737479434050690464270916731506678029384070781149373724492528608046635731264918829559889697146421376132746941426412313114123216455512696645660522153467329405883410441237625683904327603168380002630143680096121124739030309509114598100328454984108944862150388774610415594101050947403390384996444601956240434891727402355956329106050147360083343293114170229567855002730414143420720245910544815969422619303614429138276352703207632247310863951920076579761265257842416258693338447838513249917356290309145093991806042019524889325678928781839210887005986984920681423418699744535933333961245927470311871811655486463390111156232238069374201303158438325839863058335637818693730672523581856603265450619970876391054977576195652070957691996793150053220483041056446230642990972543092985836978528208186946704695779833036005970891453594418045565567554946995546052187067164428546607800655657870489006856038093127586940767429265232561741782890136139204479775386012478302562177679026422508937061150267601398835174803050803935563972033133164829409680497375097076597285548406127984898725617972792842762991790157966536540709165438944239576369115462452291999278507286823033882950553207240727985395223394075546720559231341967578926801827819208470301991620676119854464489212378351399758649099785715461156892352985467362159654249469678054735136858166696287453847364266889114895631218991719063110591615037714784542061951664256748710002216208106574066072603619193614443569170869598398104179756029909716919395197446780308152745496467705855252910029838908576875566464646181204015544061952079780419669659889950682174331168588781369316774253523547066275556584105970003214432627067981999926714213904959712228955328484777040434144820926344891634941978334452553009145657639527282881622519927667720875940233036535113823844441391461272065726478714444956605583032809671320883045591706385026450443109551433940086214037319734328806853744818215789840563474285098693423805090556004846308073841587447963568402631211772828103913201666929249152686731815961614712420271547525211126652757852439112300568145627139035382724149392002704377229786032023145275243345734828748017825553047068344250035207356924368056884410522774390743010669267953317526958072778871101579415413691226106563461640537317633604461580209058651067308308032697747352454349229677533008177664658911291148998805053195156018746937372953479613344954101425468707467191875983698671740616749328521117131655379368008112705467933330691244088627219259742597646829069368238641600523004531538877816697999667507532367850531542169568093186964809043087248423816960565559209295004700360049327499224218049026022059746296784313186752571840345526020345859512806402682056504790366972609136144936206618423115796378843073110834505104415847107485814552510634186925950780947337758816818778443935578336723713765199470724243608227390160827300255130332787099196494256564799113124098497007783539407296281608646264947770035513886600379544379785379367821759127397839433775938638056923242698045323402066674570511474213071650013552134623075911720377392719982943506365808976728489816520874258744618873479355773923936705025559451284370444053304838477070825998818372953661551923739271971749236843844820659263875364888071884037398099882063145404727902413778942921497645993111286189233447728080239408813652172195573440729837552471383145206484869122488472823391600460139151576904286623163453620659886018527944196169900604258682615459212673316924229662923187582669503916792280553137640604001274419519657594547167606733038739574488734147873791624071463044974929971266188346652660195575061240765655734550241830968479944727615040908694059504720977091613897495737192958434795231292711995104384036022398674040895253828384863607658917779335397416968349424413230358357907681205644726828192548146264472120381389443808101419236639424677584254392265429364296306536430452622012585333378008849352502687643248674021793211932185978485743213572770953782087704277391193540606272274640262738621721316453973005030803941936499487177931673969058671774197217371259991897814309074639626862964611756160508882362995237149480479273256443592140472369163784661306726016940201123423444486940257783075275516354716064222843642518611529993996412628195522007636972193536242728851316408539204090440773851377483366050916121512595669239334869251922236720658122040399784672363231015687762697841398191260225821519151618943435607570933152460501534688846544296993134559129573772234541009230431229494055915893045949497333510025585875196395434291246308618979772298580096294010908423555450610161680489157344165055293254371379809019692063282217182394269495742788852287063810426873006748483148657092992067094919927549534012660457927797548112006719127590840146997786474622003259631342742274603362491858027275562275637830167014613376974462691983567932657233652029521713412946199639507540275683548689949901626743179152273078841736408711058191725024375583818098118884656557497699823079630355731162193978059242061293092660376532762851564197966496934033765954854854219891129853129264129644463247956093844090491024437405998508431894869962621625786154020988532656522853612000286195361964441914240373275937432824356275215666111989257120502529303839222301392922606456061022760732911220491815152299214222461019196622978321332559467197396261365950862121699419710983544378499979648569309827013700731818528732712999578880787910698468404492951286775676669987116940426532277901092510601260968520299400657171403082724964642271189722797930795393515919090385275184140920576171163010338374516021579463878390902814331206997819435270045012780169117393814420047925048142422323282637460473604113995019530889206144459946026403960923690534350432114178726927462787332907773857439589353460864336903464383135386371166285241523798162327661877092052787927494028670962015780187727332888384024423779274690497925853212809278667318560118411520748547232776037850575497494370242530165936816897235585646291474855737727091777697246492724996245272092653267800134847337238126705612320655044852201098253348050166510404616130813482119604035022553006704293030863536325465500455880474067091493171254804880759844236160933286180582642310249295922828516687713975690092458015581771259577171033072153380748663701906046699886962410922640484858628930108566917232008296391121732967625607107426124273646679280505082163707668453423329871240612701197188477261869831791540469300993430790393107120634577049597886031152434077635132350995535997215795193765471137197654553164162665568889854605148262477532920997448562615823019013176641561329650998273923903943239540911355732069470744897462585399854234921374539992778224184146187369412160208302536351850108308202060682875419669018117718784352443922213311631479659682968326575012724980922522376074922112515457536654847024172810044158470545570179283863887260664155928871753213240721230481959243272029196697928193 (i * 27 + d)
/-- Row `n`: for each set the number of output words with `n + 1` letters. -/
def V (n : ℕ) : ℕ := [78914891594721457102032244524747549776958679012137136061287578160382660592803202916177890504273068717692505030696814989095098174140050813788337436839218116751148950364050454007164239203283468089502754478246089529434617478428893891625841046121105987808475204856360868595432078205176100975018688192121379224475975603224222394500077685542190488084140160757296809257932508941904022590291414249711497580362127248776391482258431722106781499862413140499507036857422029518339602991046109293114278983782630138809416523658558803365075880792803602052187210716418795358909290269379924817502355045676511309979913970852345943134461132644398714637677677618594479312726758490061542615855156619634038729453883872000827151530258299458313916759106530027537744921750291870361535750521776190814425927094889636522233300885042877959238758159504747408230315987411674915621830662, 157829782993455660342665214919701291687851824823440067510902032498965551925759754928537194601380119891679862572221499325782877887295171085943909836204536850353423094856176095959896979103934172297204754830479222267229115023385807884734610931777606228692164517741971196464998412211591332534196789577575881844238005706611965832447368468772630503001605073513349767329122941716644601453393527385417025090694424535887566523743894274650788954343986465661659410624630578799467377395471914209938924540001547234110403217975819234320747149155181887231363992015671902896808120278162389834906626716773785090963109918503082183997715912062405334575022671081653197268314716949337076683479489407710458719489298056664715506407331245917086309063717891051507544444897617446421918705025484020656311615850375520137813100459995197731125913316515030109730627380779449659514945545, 315659565790924066823931155709608775509639324310743906770474954651794855804146220191538671117641164321523589163407298652485071084290321128764408389507838209807995382000242000415022724449916841933321614047520676086522215214662529630420181877304269343828405428087073084279984522907080657645577183455757814356385903923885310786960708803045087424074738613523462861159532568404400235152890004171406350535914236159456938710020622113655717057368577429448017304454444231013688780811054793086990612478943074777336242283624565839292838094517979990285814667317447033278931688429108076997254731657712028262252257339386855069712570948998791468609698216938927182824617698978583879157740877345514695201258939356145586490101999873700952476386152010054287863653654649834824461673430261749059226302080757898566689389566852144746323174562140907977717339817914462837122531359, 631319131189873627385282583144277889286696796335152472409185446125940475077073078522307133231992063550101269589903500246417903086964677020051277072929781290528053613912032893076194871137657576921823158939611641983522448277481854038575599747193711094455219752595923154356572916269388964817465401585929634766111738188952646974684654465697346361838389121131635336000345924881249857751804752617480539403974178225429914204813971506411440717408646170051962671563996929829975278068824718674875147492445612915215080534624945305627682666635465153152088188226407923231223600917016239677269414205774281440146733041779402327280468699064132101653242509077379891231946934439339657416651434768577336320023627941535876252905111832880368180526206956433035027113149047230420542011353552124713906486586117840753245159910243464240866881416500562431826750657908136890364592215, 1210028334127300276479322852223452483744860412485967483119845664723684742420446683860120697189400655091762749847329861767805134469631197862762431033052816445227709415803081368513061092703628866431998896077316110193426431173573629205913922376334001724793067494302710368302490877210748999945039780869261750333399117393650945471444844932678808886534948862406616261704638667003057375715382907572318989881966308407036076645935074416651035243126889924740464548667001846840405835951068729742796136348206983220913442179305242324661013170663489943038023408166952823458147527395218074406683823207684869594010774178199384812169023644281674164643089994608315997848537210036338116271634420948157329658907699736996308541575337624558817829177827834460511135845337439027375299537416409884683999611441872678891934824198097817415379937175573952476298424118320657909613068496, 2209616957008697915784956995446748334972883222282443540581329833672787635634722700759373302140671634325760139698006865670167954610912680741896953831997159736909162488625894162846923419581984369059944735481177884969867954548140746588098867239014064771271224645639777277881233484309739312596128165642266826875132139029471935129971646811093916984623127118467396069225868163576010494567992375477248152658815619480852115563398436566496821259032981704883003620784655187659588616170352873848343363341770018771646952229050079409146812748025585277324866485644882813160961473493443390518695582941945870964515660962130316316454757548092379990842903893387291939007054138498050776433509431456676210401708281890361652741802653393576847873424002959709951975281966856569592061249628893766817519969685572089513907720668696387711488887990210893390685903001407349274754154948, 3893134637176556381433693400313525069785354446833136965165324334003291465194402137481256269692377296524888099453929262573576800975170692254339154355854982817309477994168552871372775685884990226184963991074339987961803602878555622322360530486637357160448002782706721599419561948300491886627434274717215180358473507054463363112132313136961635733363939649894247549575015835287188343320970031781193704700258149250811329732373579007769822036716604331143801934570707020551820485597966905853983482056443380149158677090352795609177807835954097850630463444956139313651103642130748123003279000389409893457257580937561947309759552363285530540859310236490412082679682637935284119167110621315347782514128436301898742670407328050029961981181978952650242705628351285460007496510298107948953578307350557946789060295290753378614045980723717568679712449011484203865199346586, 6681460794378859411235945486822758091085616356765858678922389769972748738809253350948395573771369751620613848777723422113899246719034570571132921416266497319706495848508041212177706221025521852924155868120336329895109931059896903133895143484652262806395209088811212875652407427967067692201033689335212298636437855395943330793106216028466507843984364160359831951709919212830950457901789921027173956680168792208088362431593498826713266369310897680981769232229303273598572372439982644778206025403783425610101459153241944606036677786083371710322062572857464813070114382392389449374541611420774704693858000176635399868904452432816577374622569534152516718948210264720448067109522546659155549621629378002457935837302484947943114070529453457474188592377776376566000394394933942737028392819952418929288879513666245728760532074864130926411312782255463894755699590919, 11205914558237582611907333384972910503228681754089976076748195041229406676873434385148869821170978931559027808720544586090736771628959219405349625308462931945061378240745584911098332841688580864223503964976996232727623251337467854866112855745481485415100941564054674699967580852635905142885972659773437487544918851533868462942201686181095377817418406098686696157555802126033535095158217937876069511950203359344039700582304928889474589325669075264395187978592614347863170207345847924426142363990014865503355930103765201564233128473928587612152086031327591221236586644248977959161902302094743726962794154014416962968185639400962153387095966449183838821682071304655374826937863649256676543543153930374869526560056107169666829306805475009567111037566041587051760603658063019014571859247033938646840428915405487865213324291272121225876808111343273337446620728642, 18360864695717191426294985612261805037384151454058714897549751414975391727914615309540228232097210597656794243759974207068760242203439455914194295794156429070136451110333620410656609908768444821052460338012037288358270102544516299324563439319898397354343167672645262878322010658130237367697409644568180970663192797461724802251968051483899936956933788140050476905929347978504157516012354002597613649879670501917317424514200866874298685614509866395591556501549778116115771205643913828616358727806374380503775208772231061428872589440533669897647054246429458074514393114504702865257231780050883347489004100888270406326100227729525564790088255677750608974001853627879217289791595713781278812455489392523542059006616152449072773752437753338665393454458569240450232311316889412347160031134385395855062980371773412204733366829435126671197252248012716013528293578842, 29356339538593139100603840751186495976899131767031461095411646598129894084043100557453508620714944347957101903837917329705744905476911819407520263796419537836810654443930931768543002196808447389911478780039478668353686583027334729840398152010549976101131297165121118385762079911609254896702732956930242490219647550167516899494471459046843708809798221694774377565929348913736396099436926031561727092291538070690875347251205603994212104792522741997304474815870234537338171453802179186157326906238089221845424488439504553019789759137031765519894060399324483133487150503251783417009000992397144852940092464050880010591734850091406196254164541124522360250314068593262106234036321783846492431764728979186481576108690149047856872511112385371024904776987108436949280003438975221947398367259202946809182732357490102810811763577680120519000477522078831830503329377212, 45770636910920364651622949126743141082661151980336062710762278809492352196400951264497255375694131624585614666398500014807304896585343840862752266806554303725535472121255659488232358263752929366214426915645671197322533079846375377035484545987326453762766190022420517729192558925352640188877225789962656734635997655769975817670399868897080829845462115287214625776547072883187001800752431353165731993532419842497629785336108595758814043643604100990513014441670912797938430348212497749316898242004496576607543697188695208869337632351042754897887169711803537128976144308956022713816697352126034994878587867277168925466631841343858089951981572977887523426603118104510069575437495118744223932801406484166380721777921629992876950815990232240381140593035565973185127485269308039537341620093649509994356524612981765895874513381249488684298875419475318082873407327489, 69602934056501790833951774483926873518461081840131131741540090851905637290611107606961537440755993721106422178425966806108327260073510773246218018002950954614893255134455116134721837186280220567048520884434569887325839829191712837697533660877424853788578854611330906593820318316558094856032399891144217618194934895002355603950190614123346355004082175972247743182842346191691192307895941434682058480885707006798353557645752472285967209712149380451512632694385557654090266293046753613041117915585037773448659522352614648099877532795674166248352265063485280204485309042866907903141271587247034828120386003664475114585666302711469227088058783182225254605280709391846781491118288931938208206640129700449345271922214042014432158527939272009084156872660817879205133946137319602922612585005230948417641579785318803641655627714226461537004008222016936749054732305701, 103325897566356822107226495665231673776356049033268346014359804184419237882226511140221966295219219789877990498482578239781105484943959782640888239081936183329219852005511343588380242525985512598814426383221874630711718742951186879673599040402953588989408091140848802650699007470219480436640119156542273438316163437736187783206373922247637817749210359956870458499031349095573492249312385785511057072037008804895381808648480485674181629973326052718286691923094481649612178063933510432178716516685861404184273090107381129637015673841891865043968860477832517603156858893445700746847382458478596704850083149833685614951004904765468831414305135366372383925683914117062977233823783008161637073207048962129913994231796591223486281642195217810611755209799512477411545506836263388446157996300070684555297151491287997229439733793298170669627455648732298901142305301073, 149938293306189842603346308288150241602032356669154751055678652994452444292179227137143713934546164849409112738746508396670172553447661600180525156800611026676253460226201346789898117391682482505249169838207664748762776936369558035690307011638925294981877335508982553402800883362153193573375634415218264935925768804237363426936325792603367774258472628594423095128832122028813180807119130902323530296301066714465708252555548691946484478623252472628127644174073029883801246244203639993967615899301769436603549591262548433054631770375026890246907404014137232147321163811504962539793211022998779548234475811047368307683754864742545805144930620849575320616104014423649637443161529651764448838701008005211116061176870313263931887534305656134484762443477033165447435139419202365843255922622864492510689261250529477150593016159599268247180618123166828246219775638126, 213017596343858714093699726422673867920168400761615061962962618269957533162229566926485530850889047791714859707049742497253833503616349634790239463231678340976771612545130938829327954463092527301334503478157153093544567391737008599009177665964485073174530958629529934947041974699240396448202650674289478284403869830846912351374623624499167061386061965918947264573413780032623408089194670121577596846319306572077050434818208165076568997972007538068456941756417044003636569140453435703039786316928240393920436144298136424347745224756184808966600591602624951058724465996752957364583620553409312770166073055969278865828449110702937198598679987908367696228019224577656313750636467774752308297216735176298398565130916481374087093808655924984428631471999946422135618301607701608373065080635024090952691463890426163806530986439387153123099525818936062758808952401605, 296772600876843273956390884268792306759797587710753965275852661871582951970415210231303764013636149389672530548915974539332397505536546546733455739730259874088178211926361132232203874841190469398593368079619185400343412193045321633825395980780221317412890276328362577529686766333952723328823548095110485032595502837778848998594197990947518498030870113887188696857295432963803041613842240244894501586937193026350462607422162540608015586422396127022792734186603612094767287584173716536200791834478263676254634186698940663929264409869323961190667213359829104667518031766436377666402442652723609438659038972997959013916051221984121405810635047049965474477995322868841235465446060288755851765320943850156345009005993291489711593745317916650445974021078417832730906080261163920455682552300273308972132792327463699106013094375061194220184040067019756004171042779392, 406096030159713833143465837833993647179671251784818420847330960604836503546500327507356374849958010304377603389598504978443109451365278281965286344612702933924002529004146011295730129590475592927277097155212110588081933766550070613318392521064406298400489524898749203772558588910229084080317877971037741027369687196727454554395473952737400759544082481495756039202540809057220304260679180802777984747970550714433074814431106186377378127517395274293814411988845391145700153026193427024240361013458719099537852685636498414146664572234768966237907053921386034558092333786774836131839674537844979541310553553315480702961701312363026569270140650599922202707509174465605105118149436320965316871194721749047193970258590589218923414473405954845285020074290236226895632090606590114397352457514744015114538698082082560226407603295052927733054181042827488091510357248498, 546617146431599674148138866610764185193621572602059963714887140292248530587424702281506957225353629092499685976118138451001781059087475567292313764547376653471272075858301020328027777838436870960946006356006647705100629562177152298262593159841013680012952057405249665447481898697771185495792254977240816341211621495976364856782695307630122154810060683940946454181594579417787265041402851822161823627570016554444536784231048297851928634039206051085473057828096788759601593330686238818030319866961035727240768459049088403614639878169925862582285368329401308699839858647880567855629376895657024432131151179000729273543961599296240467855718200473938026555741071941125758629472226129862221952818099688720255460596856229217492727131566860965609382621763243319957963830180389037140144200226430687521141923485621049924335449964382030508489672888936690234690575655584, 724754360843657548972018775254088295695924492612597005971684509845535100172752853490128755424196660213638466319301081540171121490015062866338781429657457852307721269934720602643428895297481243648946011859035375217693825610711995469106697256632360141622167015825711764676382632571825391299864766963023728230332959500701833648826625169457524035634337167988748848579106381017284244044083925963270160132892787546560745224927128215592853281142836110626096865452570290788129230675488659396166224081020864070316119898170141705659775125977965252696825455011538001110930134762856786779214066147503923789938166767764957148582857979564283952952139293565867036025172766212036133861656682952376305052535201107871410828192251483191083871408674289247994890330418123545162083638685705917326094972596702460336907815288798193759878992227193937502232164570604126635853704286235, 947767843386540177092335195258948304386662634580277138637726295337761188280123157817508682130281612037679663335816840584455767480027734796319192992335706494620797801935564125166807667074593807262283921510958468338788344391709778124429843732969218280547626734120902845434472823095518541678807023557119849148785115106162540729712816271901733568072546379722535564193088535771393192904637870891275227484790828475398433119344627262354692902507137863014440586922621221561707805965478153471409027498901495730753360382555441088173282647145239824566327847388977593603180575571768140385051399389494056657396990499075678066404551508602585788649140869746118457704619006654913259299914592369892477628200884569841970373670936738449111599990240375599699634686578666061768898867220581072319487268164439708324122617281309243337330618018369276495392961805681962844332571976403, 1223812132817864743429164886637824359697088219064539433531021874075503864300696972034251336407370044852150977490216119529024012984555420005617320069771230743730428621503629023499937718633998774158404042498915310094153222447064985758683024484031247968751985127321308141233945658661815353191166964856423861844060545481468314557774644391735645595334116930835953361805753463272299112159125437748237089413224703906364199616085882397331821023486227242470628068602859223390664464165759782653183123864855764564140297678659486192167849919528202621517834645650404157156106733031176706630578954707716128370685402919643310333651011257758372542835571983026798154499111355189771242601688376136329093233972302257276251175632432554632972391568500709893973762109221768221015515312584094484184608221381258727952933761581503486164257146183322838280522492358429580879469113195045, 1561988746589681396312658039598194304714985981902276745138753008671015475554607755335683021679736768869578041436968717819756238337302432512171618450188241613117507454525430102302865038778090063670368749319591601823528813175178643332124104565490593337897897321720627864865607173652165019912695551468624233559666961601620138859310298286303313321894549219638524529554376784752218566830532971590810005170112198868631559113094806985062752505244208030173936936394344742011638354961409868923387098823921163436627145613011401896334643415510592432017757510229162470468235556369936977105752913999112705430646833099453316046563597600669262966917071072012087840800843985143676506741573703767305376556671308312407325945915344971939506524206571606529495925479604607069091282424619495222970013657294212839126108114453784396989468793103390585296661123837902278241392767819010, 1972398790775941745450264576220033549110036091689698012488440081114386831806410191680255763712716042234840370662501428340020038922713310502667052762796797213960065765877503925843285848511900383925945655817531598814063610240661553545854808594631492566883200781265505026075870753568904636669400457179199681370159415365513812796982919540019427548450102962941468946932532115853214361603683359659200033686320892617409588130180723976503075873856126695869374490683728804653679503150525187482773529174302910651688414311040767224896514208111652671084587838520740733233765251091943270398076459860411790607188953382734921698140002556915932092799681361314510367620182121731528789469904831545212403326506161707590482059302187789858641443979521613063343693480471562763437793246805158165003995801560311267134187522859315832499306209378737226204304359896117910468476091029675, 2466195569999967359893960452133314941059177067264190561019108326845710389780529312127951328593247769032527314127235935390172053362180342592533329611455536599179089081440457233566918769656377664602104035063725096763447127034511874034868032804818747645971498185231015963056540640098487065212549885513243100674115212497599634251603085714667064187348719094991257935652043545778655436941928433342858490199513849868166748566953216799777802408358082721424993871486194377398451903177326194525154166368899700122078065292603742156053450858026150124966107646377728531692655333206523019649033702539172800809574595151465844057634531398057786066696120781179880378780524727014976689793151794950798566753803479162654018226827578361142261806947642161736725600085508635075829796502556053923259629667385178469429170852442834971030495707771504148145178857379052405134068112385694, 3055637197361918266007473958195508639171968695186182404452454068827243437676709617178685240710423697294294004907626712709786491213992781546749539172046403203995940583205278315541860647075737700620423130845498794770127167619705366092013842192387901291635202312271455573624810621062600864189449631462576428870536600430890475771092830198272879788131000489618410728596001800401681047499273639708395868679557593895473465942619703258123925061729419369521899554259057588508955792212062795496686841262526869362373357715259869688316325104576959930730019675919400714002230473667169378285844957372659040496142540892220783677842247298117164530225731548125890585865603978224361813174426486887677011276263904457587094606326327271419446415649645233722522900487178251452843552691950261376201449202386186146349838006304863031496671307258958002428039133544694889108210110667506, 3754139204366261445433512022169081984415954947221004546664010951615571279685464199110710800736033617006217310838198921542610360187027745461455205253561357883003353891296430282629915378384161866788915004538741660547999824597136647535792512195029968186228103185935949231970904090214249903763816509648619916244166180369010622740430392147338934802815075961769044388093190086906028284181585798455200843378201525889127041214097437732533980288789919860658891236862887104401184056184471159397500427101391719377502812056349930522024975883560983162416915251193077832978381727999306587912459197571904493637886318730379786854578038387534163150193443304961434856192595034352510835142542560421959059534117471321034440468330186100571307114435958870933509483698532522401468740515846895650879480344788428019029854166704368471024522608389693983120358268926902930542363280546948, 4576327150849239333060986510398999372042026897820753283554316175433770420503523864319023103605111558116151785153586308744245392868182806406367743822901081543751956946736245166237885104997108763395764561133493923562960539326849782334882974340743567716604517736738423376850781661835860285739571270191479276085199992724977743326374889917210324320559172004586688004744265617534582001210534760164248962829737954960222474768891646986611405854994933921653695178146999944933127723177530084682914197751375720522653717524925227713346677194969163395404498403224413813754448746097781552343699511639998487491209696468920915331732204146570744689347392474115920254669200531953120070988222001115014203623417147907017811859894261287676759551094734335239938776012068157264769594396613667885390034204769973571370851708781974358854399792175494821506799357791638102366723258509437, 5538089234906338314992240529490222123509785641606152504920076730243571749849286255653763056496481988541085617130569104932556672963550266528006329993385667376854288908775137782501813118392508652760489398183929321788704559939496539602315025306427305385802082235871466757101342525096482190041874123555714186068883225134410359750770111375357796001335716718211872008030042810021006209543919781705585649629351903189832781189191504871148487700111359668822732048636192024685545498588265422321507918161678338409954609494578678658051035343561368620631984785993761503905866557174775061766477399145267511676068143042230001514254695651099382801329149233769971126977665197100402407216189120383153776810571561704254180033406345947038650555355621679955006853446151410749650528316934136565176339653180931336166782896488111954879091198487246742598717914403331725120462648746721, 6656628902819757226510274727985208358412905210848415996325335629817523726978264974758621396813306012174496582730111922680807961053333121613722173476977302682608271980612158295757167835447109546748022121453760227779165132572960654572193658825185250071905247755653614320355545723125154268409225995643251612920473492240853190446226614492354534938250800386467003419932224162279815998006031434669968119315869850112962373383635651225937688930757405789021370353795561706908912296462351061567299004060377213937328143248228091762357361075276904880333593904875766763588660524838826111011991743001689206296596096168568605420390681760668058523944812281841079258113466906490591718412040627673831967024080414554390719731904665308497761727988813463456521365257006587865931075650416553696995770666268974958222968586144106184773384990355367092844658909493630243665229544945153, 7950517458985875850045973598041412866404495492951109740972638145811155565198538704409242710163627566893707995239401654753523719860502712116535202500214940294142100077330402416147957196713243805251217771028095279754977761269086424171883879881418354308206538911799585730834877541757498206150458634403907432391056636450912732647981331605326295178142817157594037882796924798930249043481699862690150831685616581030437094683198960276327154015789058981726614490350284656810961721409254984003283087878459431514909790325902005158150562132461427996930053179079341753239873067285662755922828300840529263082210445858049628073460650915690005235799540308439905086891221476689825161172928345603754378572298608287426754746901775280940303677349299299822926254541726792233084549109978052553734099841452136189623436732457035700005934347703505050899875587402599234761437581017814].getD n 0
def F (i : ℕ) : ℕ := fld 27 (V 0) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma codes : Codes 2 3 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_rng : rng 3024 (3 ^ (2 + 1)) 27 (alA 2 3 true) (lbA 2 3 nb) (nxA 2 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_step : okStep 3024 (3 ^ (2 + 1)) 27 (alA 2 3 true) (lbA 2 3 nb) (nxA 2 3) ms T 106 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_fin : okFin 3024 27 (flA 2 3 nb) ms F 106 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_tab : okTab 106 27 27 30 T F V = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_rec : okRec 106 27 V [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 6 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_ini : iniA 2 3 = St 3024 (ms 0) := by decide +kernel

lemma ini_lt : ∀ h ∈ iniA 2 3, h < 3024 := by
  intro h hh
  rw [c_ini] at hh
  exact ((mem_St _ _ _).mp hh).1

lemma srt {k : ℕ} (W : Fin (k + 1) → Fin 3 → Fin 3) : sorted (fun i j => W j i) ↔ (∀ j : Fin k, Dr true (W j.castSucc) (W j.succ)) ∧
    ∀ i : Fin 2, lx (fun j => W j i.castSucc) (fun j => W j i.succ) := by
  have h1 := chain_down W
  have h2 := chain_up fun (i : Fin 3) j => W j i
  have h3 : (∀ j : Fin k, Dr true (W j.castSucc) (W j.succ)) ↔ ∀ j : Fin k, lx (W j.succ) (W j.castSucc) := by
    simp only [Dr, codes.mono, if_true]
  rw [h3, ← h1, ← h2]
  exact and_comm

lemma out_lo {k : ℕ} (W : Fin (k + 1) → Fin 3 → Fin 3) (i : Fin 3) (j : Fin (k + 1)) :
    output (fun i j => W j i) i j = lo 2 3 nb (pc W (3 ^ (2 + 1)) j) (cl (W j)) (nc W j) i ∧ output (fun i j => W j i) i j < 3 := by
  have h := sInf_lo codes nb W i j (fun r c => neighbour i.val j.val r.val c.val) (by revert i; decide) (by
    intro r c
    have hi := i.2
    have hr := r.2
    simp only [nb, neighbour, Fin.ext_iff, Nat.dist]
    simp
    omega)
  have e : output (fun i j => W j i) i j = sInf {v : ℕ | ∃ (r : Fin 3) (c : Fin (k + 1)), (neighbour i.val j.val r.val c.val) ∧ v = (W c r).val} := by
    unfold output
    rfl
  rw [e]
  exact ⟨h.1, by rw [h.1]; exact h.2⟩

lemma a_tl (k : ℕ) : a (k + 1) = tl (3 ^ (2 + 1)) 27 (alA 2 3 true) (lbA 2 3 nb) (nxA 2 3) (flA 2 3 nb) k (iniA 2 3) := by
  classical
  refine Eq.trans ?_ (card_out codes true nb (by decide) c_rng ini_lt k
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

lemma seq_u (n : ℕ) : a (n + 1) = u 27 T F n 0 := by
  rw [a_tl, c_ini]
  exact tl_eq c_rng c_step c_fin n 0 (by norm_num)

def sqT (n : ℕ) : ℤ := (fld 27 (V (n - 1)) 0 : ℤ)

lemma seq_small (n : ℕ) (h0 : 0 < n) (h : n ≤ 30) : a n = sqT n := by
  cases n with
  | zero => omega
  | succ n => rw [seq_u, u_tab (okStep_T c_step) c_tab n (by omega) 0 (by norm_num)]; rfl

lemma R (m : ℕ) : 1 * a (m + 7) + (-10) * a (m + 8) + 45 * a (m + 9) + (-120) * a (m + 10) + 210 * a (m + 11) + (-252) * a (m + 12) + 210 * a (m + 13) + (-120) * a (m + 14) + 45 * a (m + 15) + (-10) * a (m + 16) + 1 * a (m + 17) = 0 := by
  have h : 1 * u 27 T F (6 + m + 0) 0 + ((-10) * u 27 T F (6 + m + 1) 0 + (45 * u 27 T F (6 + m + 2) 0 + ((-120) * u 27 T F (6 + m + 3) 0 + (210 * u 27 T F (6 + m + 4) 0 + ((-252) * u 27 T F (6 + m + 5) 0 + (210 * u 27 T F (6 + m + 6) 0 + ((-120) * u 27 T F (6 + m + 7) 0 + (45 * u 27 T F (6 + m + 8) 0 + ((-10) * u 27 T F (6 + m + 9) 0 + (1 * u 27 T F (6 + m + 10) 0 + (0))))))))))) = 0 := rec0 (okStep_T c_step) c_tab [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] 6 c_rec (by decide) m 0 (by norm_num)
  simp only [Nat.add_zero] at h
  rw [show m + 7 = (6 + m) + 1 by omega, seq_u, show m + 8 = (6 + m + 1) + 1 by omega, seq_u, show m + 9 = (6 + m + 2) + 1 by omega, seq_u, show m + 10 = (6 + m + 3) + 1 by omega, seq_u, show m + 11 = (6 + m + 4) + 1 by omega, seq_u, show m + 12 = (6 + m + 5) + 1 by omega, seq_u, show m + 13 = (6 + m + 6) + 1 by omega, seq_u, show m + 14 = (6 + m + 7) + 1 by omega, seq_u, show m + 15 = (6 + m + 8) + 1 by omega, seq_u, show m + 16 = (6 + m + 9) + 1 by omega, seq_u, show m + 17 = (6 + m + 10) + 1 by omega, seq_u]
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma small : ∀ n < 18, (if 0 < n then sqT (n - 0) else 0) - 10*(if 1 < n then sqT (n - 1) else 0) + 45*(if 2 < n then sqT (n - 2) else 0) - 120*(if 3 < n then sqT (n - 3) else 0) + 210*(if 4 < n then sqT (n - 4) else 0) -
      252*(if 5 < n then sqT (n - 5) else 0) + 210*(if 6 < n then sqT (n - 6) else 0) - 120*(if 7 < n then sqT (n - 7) else 0) + 45*(if 8 < n then sqT (n - 8) else 0) - 10*(if 9 < n then sqT (n - 9) else 0) +
      (if 10 < n then sqT (n - 10) else 0) = numerator n := by decide +kernel

theorem result :
    (∀ n : ℕ, lag n 0 - 10*lag n 1 + 45*lag n 2 - 120*lag n 3 + 210*lag n 4 -
      252*lag n 5 + 210*lag n 6 - 120*lag n 7 + 45*lag n 8 - 10*lag n 9 +
      lag n 10 = numerator n) ∧
    (∀ n : ℕ, 16 < n → a n = 10*a (n-1) - 45*a (n-2) + 120*a (n-3) - 210*a (n-4) +
      252*a (n-5) - 210*a (n-6) + 120*a (n-7) - 45*a (n-8) + 10*a (n-9) - a (n-10)) := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · by_cases hn : n < 18
    · have e : ∀ d, lag n d = if d < n then sqT (n - d) else 0 := by
        intro d
        unfold lag
        split_ifs
        · exact seq_small _ (by omega) (by omega)
        · rfl
      simp only [e]
      exact small n hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
      have h := R (m + 1)
      have z : numerator (m + 18) = 0 := by
        unfold numerator
        exact List.getD_eq_default _ _ (by simp only [List.length_cons, List.length_nil]; omega)
      rw [z]
      simp only [lag]
      rw [if_pos (show 0 < m + 18 by omega), if_pos (show 1 < m + 18 by omega), if_pos (show 2 < m + 18 by omega), if_pos (show 3 < m + 18 by omega), if_pos (show 4 < m + 18 by omega), if_pos (show 5 < m + 18 by omega), if_pos (show 6 < m + 18 by omega), if_pos (show 7 < m + 18 by omega), if_pos (show 8 < m + 18 by omega), if_pos (show 9 < m + 18 by omega), if_pos (show 10 < m + 18 by omega)]
      rw [show m + 18 - 0 = m + 1 + 17 by omega, show m + 18 - 1 = m + 1 + 16 by omega, show m + 18 - 2 = m + 1 + 15 by omega, show m + 18 - 3 = m + 1 + 14 by omega, show m + 18 - 4 = m + 1 + 13 by omega, show m + 18 - 5 = m + 1 + 12 by omega, show m + 18 - 6 = m + 1 + 11 by omega, show m + 18 - 7 = m + 1 + 10 by omega, show m + 18 - 8 = m + 1 + 9 by omega, show m + 18 - 9 = m + 1 + 8 by omega, show m + 18 - 10 = m + 1 + 7 by omega]
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    have h := R m
    rw [show m + 17 - 1 = m + 16 by omega, show m + 17 - 2 = m + 15 by omega, show m + 17 - 3 = m + 14 by omega, show m + 17 - 4 = m + 13 by omega, show m + 17 - 5 = m + 12 by omega, show m + 17 - 6 = m + 11 by omega, show m + 17 - 7 = m + 10 by omega, show m + 17 - 8 = m + 9 by omega, show m + 17 - 9 = m + 8 by omega, show m + 17 - 10 = m + 7 by omega]
    linarith

end OMA.P_oeis_a219687_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a219687_c2.main :=
  OMA.P_oeis_a219687_c2.result
