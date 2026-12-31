import OMAStatements.S_oeis_a227021_c2

/-!
Proof for oeis-a227021-c2.

Known result: @mariebks published a written proof (2 Dec 2026) in a comment to
https://github.com/lefttosolve2/open-math-agents/issues/148008.
This Lean proof, from the definitions of the statement, was written independently.

Idea: read the rows of the binary array one by one. A node stores the last row and which adjacent columns are already strictly
sorted; each new row gives one output letter (the two permanents). Distinct arrays of permanents are distinct output words. Only
21 nonempty sets of nodes occur after a word. Each is stored as a number, and one kernel evaluation (`okStep`) checks which set
follows which. So the counts satisfy a finite linear system (`u`), and a linear recurrence that holds at one index for all sets at
once holds from there on (`rec0`).
-/

open OMA.S_oeis_a227021_c2

namespace OMA.P_oeis_a227021_c2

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


/-! ### This problem

A node is `4 * row + flags`; bit 0 of the flags tells that column 0 is already strictly smaller than column 1, bit 1 the same for
columns 1 and 2. -/

def al (h c : ℕ) : Bool := decide (h / 4 ≤ c) && ((decide (h % 2 = 1) || decide (bit c 0 ≤ bit c 1)) &&
  (decide (h / 2 % 2 = 1) || decide (bit c 1 ≤ bit c 2)))
def lb (h c : ℕ) : ℕ := blockValue (h / 4) c 0 + 3 * blockValue (h / 4) c 1
def nx (h c : ℕ) : ℕ := c * 4 + (if h % 2 = 1 ∨ bit c 0 < bit c 1 then 1 else 0) + (if h / 2 % 2 = 1 ∨ bit c 1 < bit c 2 then 2 else 0)
def fl (_ : ℕ) : ℕ := 0
def ini : Finset ℕ := ((Finset.range 8).filter fun c => al 0 c = true).image (nx 0)

/-- The sets of nodes that occur, as numbers. -/
def ms (i : ℕ) : ℕ := [268443713, 131072, 0, 1140885504, 8388608, 8192, 536870912, 268435456, 8519680, 2048, 134742016, 67108864, 32768, 2290089984, 1073741824, 2147483648, 2281701376, 2155872256, 8912896, 134217728, 524288, 142606336].getD i 0
/-- `T i d`: the set reached from set `i` with output letter `d`. -/
def T (i d : ℕ) : ℕ := fld 8 5321120762014462947685691599599541541309555469289830636697609717730889292715864184504735898236675433256008815164386077656441366118779398028385485479721879914090551675380905398261460622076373757806483244261924443275449808185629016512409066763717446689537574008185923583692754120816582962201516568340888700897829768955680362465301731271399528680756123372873000211090921556547649168279910342861103734116423658286909545399918352235838399333752970709390141354125527914956284100864 (i * 9 + d)
/-- Row `n`: for each set the number of output words with `n` letters. -/
def V (n : ℕ) : ℕ := [615658695370205524669722053421942383148154297661301158344553201053587074139124732166614537027533119193439969476609, 2462630084377738558899087055507740762399878581972210511124005122461462731848030153560065471238332179324977019355143, 4925264865831683789023296396343480919348179652652221728845014428670749635481541419619648414857574260361312791953434, 8003563039732041146690764926957363453762149582038456028696788155391293308183889730534618486765986598103976446525512, 11697522257536227858068264757868791576304760994448785751526128291653525102559809635152561239127489132819244131811499, 16007142519244243923155795889077765286976013889883526834208040509105228870932206319862656923071339406054356211728752, 20932423824856089341953358320584284585775908268342995213617530479411726485271955806072530007719390391621221259674329, 26473366174371764114460952052388349472704444129827506826629603874255877837197904950208249180186090513610814568006975, 32629969567791268240678577084489959947761621474337377610119266365338080837976871443714327345578483646393178148047125, 39402234005114601720606233416889116010947440301872923500961523624376271418523643813053721626996209114617420730076907, 46790159486341764554243921049585817662261900612434460436031381323105923529400981419707833365531501693211717763340145, 54793746011472756741591639982580064901705002406022304352203845133280049140819614460176508120269191607383311416042362, 63412993580507578282649390215871857729276745682636771186353920726669198242638243965978035668286704532618510575350783, 72647902193446229177417171749461196144977130442278176875356613775061458844363541803649150004654061594682690847394338, 82498471850288709425894984583348080148806156684946837356086929950262456975150150674745029342433879369620294557263665, 92964702551035019028082828717532509740763824410643068565419874924095356683800684115839296112681369883754830749011113, 104046594295685157983980704152014484920850133619367186440230454368400860038765726498524016964444340613688875185650745, 115744147084239126293588610886794005689065084311119506917393673955037207128143833029409702764763194486304070349158341, 128057360916696923956906548921871072045408676485900345933784539355880176059681529750125308598670929878761125440471401].getD n 0
def F (i : ℕ) : ℕ := fld 18 (V 0) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_rng : rng 32 8 9 al lb nx = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_step : okStep 32 8 9 al lb nx ms T 22 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_fin : okFin 32 9 fl ms F 22 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_tab : okTab 22 9 18 18 T F V = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_rec : okRec 22 18 V [1, -6, 15, -20, 15, -6, 1] 3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma c_ini : ini = St 32 (ms 0) := by decide +kernel

lemma nx_row (h c : ℕ) : nx h c / 4 = c := by unfold nx; split_ifs <;> omega
lemma nx_f0 (h c : ℕ) : nx h c % 2 = 1 ↔ h % 2 = 1 ∨ bit c 0 < bit c 1 := by
  unfold nx
  by_cases p : h % 2 = 1 ∨ bit c 0 < bit c 1
  · rw [if_pos p]; split_ifs <;> simp only [p, iff_true] <;> omega
  · rw [if_neg p]; split_ifs <;> simp only [p, iff_false] <;> omega
lemma nx_f1 (h c : ℕ) : nx h c / 2 % 2 = 1 ↔ h / 2 % 2 = 1 ∨ bit c 1 < bit c 2 := by
  unfold nx
  by_cases p : h / 2 % 2 = 1 ∨ bit c 1 < bit c 2
  · rw [if_pos p]; split_ifs <;> simp only [p, iff_true] <;> omega
  · rw [if_neg p]; split_ifs <;> simp only [p, iff_false] <;> omega

lemma dist_nil : ∀ h, distinct h [] = 0 := by intro h; cases h <;> simp [distinct]

lemma dist_succ (h : ℕ) (L : List ℕ) : distinct (h + 1) L =
    (Finset.range 9).sum fun d => distinct h (L.filterMap fun v => if v % 9 = d then some (v / 9) else none) := by
  rw [distinct]
  split_ifs with e
  · rw [List.isEmpty_iff] at e
    subst e
    simp [dist_nil]
  · rfl

/-- `distinct` counts the output words. -/
lemma dist_tl : ∀ h S, (∀ x ∈ S, x < 32) → ∀ L : List ℕ, (∀ v, v ∈ L ↔ ∃ s ∈ S, ∃ cs : List ℕ, cs.length = h ∧ okp 8 al nx s cs ∧
    pattern (s / 4 :: cs) = v) → (distinct h L : ℤ) = tl 8 9 al lb nx fl h S := by
  intro h
  induction h with
  | zero =>
    intro S _ L hL
    rw [tl]
    by_cases hS : S = ∅
    · have : L = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro v hv
        obtain ⟨s, hs, _⟩ := (hL v).mp hv
        rw [hS] at hs
        simp at hs
      rw [this, hS]
      simp [distinct]
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hv := (hL (pattern [s / 4])).mpr ⟨s, hs, [], rfl, trivial, rfl⟩
      have : L.isEmpty = false := by
        cases L with
        | nil => simp at hv
        | cons => rfl
      rw [distinct, this, show S.image fl = {0} from Finset.image_const ⟨s, hs⟩ 0]
      simp
  | succ h ih =>
    intro S hS L hL
    have R : ∀ x < 32, ∀ c < 8, al x c = true → nx x c < 32 ∧ lb x c < 9 := by
      intro x hx c hc ha
      have := allN_iff _ _ (allN_iff _ _ c_rng x hx) c hc
      simpa [ha] using this
    rw [dist_succ, tl]
    push_cast
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun d _ => ih _ ?_ _ ?_
    · intro x hx
      obtain ⟨s, hs, c, hc, a1, _, rfl⟩ := (mem_adv _ _ _ _ _ _ _).mp hx
      exact (R s (hS s hs) c hc a1).1
    · intro v
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨x, hx, e⟩
        obtain ⟨s, hs, cs, l1, l2, rfl⟩ := (hL x).mp hx
        cases cs with
        | nil => simp at l1
        | cons c cs =>
          obtain ⟨hc, a1, a2⟩ := l2
          have b := (R s (hS s hs) c hc a1).2
          have p : pattern (s / 4 :: c :: cs) = lb s c + 9 * pattern (c :: cs) := by rw [pattern, lb]
          rw [p] at e
          split_ifs at e with q
          rw [Option.some.injEq] at e
          refine ⟨nx s c, (mem_adv _ _ _ _ _ _ _).mpr ⟨s, hs, c, hc, a1, by omega, rfl⟩, cs, by simpa using l1, a2, ?_⟩
          rw [nx_row]
          omega
      · rintro ⟨x, hx, cs, l1, l2, rfl⟩
        obtain ⟨s, hs, c, hc, a1, a2, rfl⟩ := (mem_adv _ _ _ _ _ _ _).mp hx
        have b := (R s (hS s hs) c hc a1).2
        refine ⟨pattern (s / 4 :: c :: cs), (hL _).mpr ⟨s, hs, c :: cs, by simp [l1], ⟨hc, a1, l2⟩, rfl⟩, ?_⟩
        have p : pattern (s / 4 :: c :: cs) = lb s c + 9 * pattern (c :: cs) := by rw [pattern, lb]
        rw [p, nx_row, if_pos (by omega)]
        congr 1
        omega

lemma mem_rows (m lo r : ℕ) (rs : List ℕ) : (r :: rs) ∈ binaryRows (m + 1) lo ↔ lo ≤ r ∧ r < 8 ∧ rs ∈ binaryRows m r := by
  have q : r ∈ (List.range 8).drop lo ↔ lo ≤ r ∧ r < 8 := by
    rw [List.mem_drop_iff_getElem]
    constructor
    · rintro ⟨j, hj, e⟩
      simp only [List.getElem_range] at e
      simp only [List.length_range] at hj
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨r - lo, by simp only [List.length_range]; omega, by simp only [List.getElem_range]; omega⟩
  rw [binaryRows, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨(q.mp hx).1, (q.mp hx).2, hy⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨r, q.mpr ⟨h1, h2⟩, List.mem_map.mpr ⟨rs, h3, rfl⟩⟩

lemma rows_len : ∀ m lo l, l ∈ binaryRows m lo → l.length = m := by
  intro m
  induction m with
  | zero => intro lo l h; rw [binaryRows, List.mem_singleton] at h; subst h; rfl
  | succ m ih =>
    intro lo l h
    cases l with
    | nil => rw [binaryRows, List.mem_flatMap] at h; obtain ⟨x, _, h⟩ := h; simp at h
    | cons r rs => rw [List.length_cons, ih _ _ ((mem_rows _ _ _ _).mp h).2.2]

lemma bit_le (r c : ℕ) : bit r c ≤ 1 := by unfold bit; omega

def fo (x : ℕ) (cs : List ℕ) (c : ℕ) : ℕ := cs.foldl (fun a r => 2 * a + bit r c) x

lemma fo_lt (c c' : ℕ) : ∀ (cs : List ℕ) (x y : ℕ), x < y → fo x cs c < fo y cs c' := by
  intro cs
  induction cs with
  | nil => intro x y h; exact h
  | cons r cs ih =>
    intro x y h
    have := bit_le r c
    show fo (2 * x + bit r c) cs c < fo (2 * y + bit r c') cs c'
    exact ih _ _ (by omega)

/-- Columns `c`, `c'` stay sorted; `g` says that they are already strictly sorted. -/
def op (c c' : ℕ) : Prop → List ℕ → Prop
  | _, [] => True
  | g, r :: rs => (g ∨ bit r c ≤ bit r c') ∧ op c c' (g ∨ bit r c < bit r c') rs

lemma op_iff (c c' : ℕ) : ∀ (cs : List ℕ) (g : Prop) (x y : ℕ), (g → x < y) → (¬ g → x = y) → (op c c' g cs ↔ fo x cs c ≤ fo y cs c') := by
  intro cs
  induction cs with
  | nil =>
    intro g x y h1 h2
    by_cases hg : g
    · have := h1 hg
      simp only [op, fo, List.foldl_nil, true_iff]; omega
    · have := h2 hg
      simp only [op, fo, List.foldl_nil, true_iff]; omega
  | cons r cs ih =>
    intro g x y h1 h2
    have b1 := bit_le r c
    have b2 := bit_le r c'
    have e : ∀ z d, fo z (r :: cs) d = fo (2 * z + bit r d) cs d := fun z d => rfl
    rw [op, e, e]
    by_cases hg : g
    · have := h1 hg
      rw [ih (g ∨ bit r c < bit r c') (2 * x + bit r c) (2 * y + bit r c') (fun _ => by omega) (fun n => absurd (Or.inl hg) n)]
      exact ⟨fun h => h.2, fun h => ⟨Or.inl hg, h⟩⟩
    · have := h2 hg
      by_cases hb : bit r c ≤ bit r c'
      · rw [ih (g ∨ bit r c < bit r c') (2 * x + bit r c) (2 * y + bit r c') (fun h => by rcases h with h | h; exact absurd h hg; omega)
          (fun n => by have : ¬ bit r c < bit r c' := fun h => n (Or.inr h); omega)]
        exact ⟨fun h => h.2, fun h => ⟨Or.inr hb, h⟩⟩
      · constructor
        · rintro ⟨h | h, _⟩
          · exact absurd h hg
          · exact absurd h hb
        · intro h
          have := fo_lt c' c cs (2 * y + bit r c') (2 * x + bit r c) (by omega)
          omega

lemma op_congr (c c' : ℕ) {g g' : Prop} (h : g ↔ g') (cs : List ℕ) : op c c' g cs ↔ op c c' g' cs := by rw [propext h]

lemma okp_rows : ∀ (cs : List ℕ) (h : ℕ), okp 8 al nx h cs ↔ cs ∈ binaryRows cs.length (h / 4) ∧ op 0 1 (h % 2 = 1) cs ∧ op 1 2 (h / 2 % 2 = 1) cs := by
  intro cs
  induction cs with
  | nil => intro h; simp [okp, binaryRows, op]
  | cons c cs ih =>
    intro h
    rw [okp, ih, List.length_cons, mem_rows, op, op, nx_row, op_congr 0 1 (nx_f0 h c), op_congr 1 2 (nx_f1 h c)]
    simp only [al, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    tauto

lemma seq_tl (n : ℕ) (hn : n ≠ 0) : sequence n = tl 8 9 al lb nx fl n ini := by
  unfold OMA.S_oeis_a227021_c2.sequence
  rw [if_neg hn]
  refine dist_tl n ini (by rw [c_ini]; exact fun x hx => ((mem_St _ _ _).mp hx).1) _ fun v => ?_
  rw [List.mem_map]
  have key : ∀ (r : ℕ) (cs : List ℕ), (column (r :: cs) 0 ≤ column (r :: cs) 1 ∧ column (r :: cs) 1 ≤ column (r :: cs) 2) ↔
      ((0 : ℕ) % 2 = 1 ∨ bit r 0 ≤ bit r 1) ∧ ((0 : ℕ) / 2 % 2 = 1 ∨ bit r 1 ≤ bit r 2) ∧ op 0 1 (nx 0 r % 2 = 1) cs ∧ op 1 2 (nx 0 r / 2 % 2 = 1) cs := by
    intro r cs
    have h1 := op_iff 0 1 (r :: cs) ((0 : ℕ) % 2 = 1) 0 0 (fun h => by omega) (fun _ => rfl)
    have h2 := op_iff 1 2 (r :: cs) ((0 : ℕ) / 2 % 2 = 1) 0 0 (fun h => by omega) (fun _ => rfl)
    rw [op] at h1 h2
    rw [op_congr 0 1 (nx_f0 0 r), op_congr 1 2 (nx_f1 0 r)]
    have e1 : (column (r :: cs) 0 ≤ column (r :: cs) 1) ↔ _ := h1.symm
    have e2 : (column (r :: cs) 1 ≤ column (r :: cs) 2) ↔ _ := h2.symm
    rw [e1, e2]
    tauto
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨m1, m2⟩ := List.mem_filter.mp hl
    cases l with
    | nil => simpa using rows_len _ _ _ m1
    | cons r cs =>
      obtain ⟨_, r8, m3⟩ := (mem_rows _ _ _ _).mp m1
      have len := rows_len _ _ _ m3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at m2
      obtain ⟨k1, k2, k3, k4⟩ := (key r cs).mp m2
      refine ⟨nx 0 r, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r8, ?_⟩, rfl⟩, cs, len, ?_, by rw [nx_row]⟩
      · simp only [al, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨by omega, k1, k2⟩
      · rw [okp_rows, nx_row, len]
        exact ⟨m3, k3, k4⟩
  · rintro ⟨s, hs, cs, len, ho, rfl⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨r8, ha⟩ := Finset.mem_filter.mp hr
    rw [okp_rows, nx_row, len] at ho
    simp only [al, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
    refine ⟨r :: cs, List.mem_filter.mpr ⟨(mem_rows _ _ _ _).mpr ⟨Nat.zero_le _, Finset.mem_range.mp r8, ho.1⟩, ?_⟩, by rw [nx_row]⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact (key r cs).mpr ⟨ha.2.1, ha.2.2, ho.2.1, ho.2.2⟩

lemma seq_u (n : ℕ) : sequence (n + 1) = u 9 T F (n + 1) 0 := by
  rw [seq_tl _ (by omega), c_ini]
  exact tl_eq c_rng c_step c_fin (n + 1) 0 (by norm_num)

def sqT (n : ℕ) : ℤ := if n = 0 then 0 else (fld 18 (V n) 0 : ℤ)

lemma seq_small (n : ℕ) (h : n ≤ 18) : sequence n = sqT n := by
  cases n with
  | zero => rfl
  | succ n => rw [seq_u, u_tab (okStep_T c_step) c_tab (n + 1) (by omega) 0 (by norm_num)]; rfl

lemma R (m : ℕ) : 1 * sequence (m + 3) + (-6) * sequence (m + 4) + 15 * sequence (m + 5) + (-20) * sequence (m + 6) + 15 * sequence (m + 7) + (-6) * sequence (m + 8) + 1 * sequence (m + 9) = 0 := by
  have h : 1 * u 9 T F (3 + m + 0) 0 + ((-6) * u 9 T F (3 + m + 1) 0 + (15 * u 9 T F (3 + m + 2) 0 + ((-20) * u 9 T F (3 + m + 3) 0 + (15 * u 9 T F (3 + m + 4) 0 + ((-6) * u 9 T F (3 + m + 5) 0 + (1 * u 9 T F (3 + m + 6) 0 + (0))))))) = 0 := rec0 (okStep_T c_step) c_tab [1, -6, 15, -20, 15, -6, 1] 3 c_rec (by decide) m 0 (by norm_num)
  simp only [Nat.add_zero] at h
  rw [show 3 + m = m + 2 + 1 by omega, show m + 2 + 1 + 1 = m + 3 + 1 by omega, show m + 2 + 1 + 2 = m + 4 + 1 by omega, show m + 2 + 1 + 3 = m + 5 + 1 by omega, show m + 2 + 1 + 4 = m + 6 + 1 by omega, show m + 2 + 1 + 5 = m + 7 + 1 by omega, show m + 2 + 1 + 6 = m + 8 + 1 by omega] at h
  rw [show m + 3 = (m + 2) + 1 by omega, seq_u, show m + 4 = (m + 3) + 1 by omega, seq_u, show m + 5 = (m + 4) + 1 by omega, seq_u, show m + 6 = (m + 5) + 1 by omega, seq_u, show m + 7 = (m + 6) + 1 by omega, seq_u, show m + 8 = (m + 7) + 1 by omega, seq_u, show m + 9 = (m + 8) + 1 by omega, seq_u]
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma small : ∀ n < 10, (if 0 ≤ n then sqT (n - 0) else 0) - 6*(if 1 ≤ n then sqT (n - 1) else 0) + 15*(if 2 ≤ n then sqT (n - 2) else 0) - 20*(if 3 ≤ n then sqT (n - 3) else 0) + 15*(if 4 ≤ n then sqT (n - 4) else 0) - 6*(if 5 ≤ n then sqT (n - 5) else 0) + (if 6 ≤ n then sqT (n - 6) else 0) = numerator n := by decide +kernel

theorem result :
    (∀ n : ℕ, lag 0 n - 6*lag 1 n + 15*lag 2 n - 20*lag 3 n + 15*lag 4 n - 6*lag 5 n + lag 6 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+9) = 6*sequence (k+8) - 15*sequence (k+7) + 20*sequence (k+6) - 15*sequence (k+5) + 6*sequence (k+4) - sequence (k+3)) := by
  refine ⟨fun n => ?_, fun k => ?_⟩
  · by_cases hn : n < 10
    · have e : ∀ d, lag d n = if d ≤ n then sqT (n - d) else 0 := by
        intro d
        unfold lag
        split_ifs
        · exact seq_small _ (by omega)
        · rfl
      simp only [e]
      exact small n hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have h := R (m + 1)
      have z : numerator (m + 10) = 0 := by unfold numerator; simp
      rw [z]
      simp only [lag]
      rw [if_pos (show 0 ≤ m + 10 by omega), if_pos (show 1 ≤ m + 10 by omega), if_pos (show 2 ≤ m + 10 by omega), if_pos (show 3 ≤ m + 10 by omega), if_pos (show 4 ≤ m + 10 by omega), if_pos (show 5 ≤ m + 10 by omega), if_pos (show 6 ≤ m + 10 by omega)]
      rw [show m + 10 - 0 = m + 1 + 9 by omega, show m + 10 - 1 = m + 1 + 8 by omega, show m + 10 - 2 = m + 1 + 7 by omega, show m + 10 - 3 = m + 1 + 6 by omega, show m + 10 - 4 = m + 1 + 5 by omega, show m + 10 - 5 = m + 1 + 4 by omega, show m + 10 - 6 = m + 1 + 3 by omega]
      linarith
  · have h := R k
    linarith

end OMA.P_oeis_a227021_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a227021_c2.main :=
  OMA.P_oeis_a227021_c2.result
