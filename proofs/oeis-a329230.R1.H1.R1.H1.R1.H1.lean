import OMAReductions.R_oeis_a329230_R1_H1_R1_H1_R1

/-
A329230, finite interval 500 < p ≤ 2^28 in the class 7 modulo 8

The prime-tail model and endpoint reduction are due to the contributors
of #91184 and #117487. The prefix sieve in board note #1638368 counts
formal sign systems, and note #2008571 reports longer numerical tests
of the 1116 branch. Here we use simultaneous kernel-verified bit tables
for actual moduli, treating both endpoints in a single proof.

Bit i in a block denotes p = 8*(O+i)+7. For q an odd prime factor of
a proposed landing, quadratic reciprocity computes its character in a
q-periodic table, repeated by geometric-series multiplication. The
signs combine by XOR. Correctness is required only at the prime bits.
Each nonempty node splits the current word by the right-first rule.
The distance tests prevent false freshness after modular reduction.
-/

namespace Grasshopper329230

/-- Pack the truth values in a little-endian word. -/
def pack (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, i => 2 * pack f m (i + 1) + (f i).toNat

theorem pack_lt (f : ℕ → Bool) (q i : ℕ) : pack f q i < 2 ^ q := by
  induction q generalizing i with
  | zero => simp [pack]
  | succ q ih =>
    rw [pack, pow_succ]
    have := ih (i + 1)
    cases f i <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem pack_bit (f : ℕ → Bool) {q i : ℕ} (hi : i < q) (t : ℕ) :
    (pack f q t).testBit i = f (t + i) := by
  induction q generalizing i t with
  | zero => omega
  | succ q ih =>
    rw [pack]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.add_zero]
      cases f t <;> simp [Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ, show t + i.succ = t + 1 + i by omega]
      have e : (2 * pack f q (t+1) + (f t).toNat) / 2 = pack f q (t+1) := by
        cases f t <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      rw [e]
      exact ih (by omega) _

def copies (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ q * copies q m + 1

theorem copies_spec (q m : ℕ) :
    (2 ^ q - 1) * copies q m = 2 ^ (q * m) - 1 := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    have hp : 0 < 2 ^ q := by positivity
    have hq : 0 < 2 ^ (q * m) := by positivity
    rw [copies, Nat.mul_succ q m, pow_add]
    calc
      _ = 2 ^ q * ((2 ^ q - 1) * copies q m) + (2 ^ q - 1) := by ring
      _ = _ := by
        rw [ih, Nat.mul_sub, mul_one, mul_comm (2 ^ q) (2 ^ (q*m))]
        have b := Nat.mul_le_mul_right (2 ^ q) (show 1 ≤ 2 ^ (q*m) from hq)
        rw [one_mul] at b
        omega

def repeatWord (w q m : ℕ) : ℕ :=
  w * (((1 <<< (q * m)) - 1) / ((1 <<< q) - 1))

theorem repeat_bit {q w : ℕ} (hq : 0 < q) (hw : w < 2 ^ q)
    (m i : ℕ) (hi : i < q * m) :
    (repeatWord w q m).testBit i = w.testBit (i % q) := by
  have pos : 0 < 2 ^ q - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hq.ne')
  rw [repeatWord, Nat.one_shiftLeft, Nat.one_shiftLeft, ← copies_spec,
    Nat.mul_div_cancel_left _ pos]
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    rw [copies, show w * (2 ^ q * copies q m + 1) =
      2 ^ q * (w * copies q m) + w by ring, Nat.testBit_two_pow_mul_add _ hw]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h]
    · rename_i h
      rw [Nat.mul_succ] at hi
      rw [ih (i - q) (by omega), ← Nat.mod_eq_sub_mod (by omega : i ≥ q)]

def periodic (f : ℕ → Bool) (q N : ℕ) : ℕ :=
  repeatWord (pack f q 0) q (N / q + 1)

theorem periodic_bit (f : ℕ → Bool) {q N i : ℕ} (hq : 0 < q) (hi : i ≤ N) :
    (periodic f q N).testBit i = f (i % q) := by
  rw [periodic, repeat_bit hq (pack_lt f q 0) _ _ (hi.trans_lt (Nat.lt_mul_div_succ N hq)),
    pack_bit _ (Nat.mod_lt i hq), zero_add]

def atPrime (O N q : ℕ) : ℕ :=
  if q = 2 then 0 else
    periodic (fun j =>
      let a := ((8*(O+j)+7) % q) ^ (q/2) % q
      if q % 4 = 3 then a == 1 else a != 1) q N

def productBits (O N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, v =>
    if v ≤ 1 then 0 else
      let q := v.minFac
      atPrime O N q ^^^ productBits O N t (v / q)

def full (N : ℕ) : ℕ := (1 <<< (N+1)) - 1

def nonResidues (O N : ℕ) (v : ℤ) : ℕ :=
  let w := productBits O N v.natAbs v.natAbs
  if v < 0 then full N ^^^ w else w

theorem atPrime_bit {p q i O N : ℕ} [Fact p.Prime]
    (h : p = 8*(O+i)+7) (hi : i ≤ N) (hq : q.Prime) (hqp : q < p) :
    (atPrime O N q).testBit i = true ↔ legendreSym p (q : ℤ) = -1 := by
  rw [legendreSym.eq_neg_one_iff', atPrime]
  by_cases h2 : q = 2
  · subst q
    have hs : IsSquare (2 : ZMod p) := by
      simpa using (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr
        (Or.inr (by omega : p%8=7))
    simp [hs]
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (1 < q) := ⟨hq.one_lt⟩
  have h0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    have pp : p.Prime := Fact.out
    exact pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqp)
      |>.symm |> (hq.coprime_iff_not_dvd.mp)
  have modp : (8*(O+i%q)+7)%q = p%q := by
    rw [h]
    simp [Nat.add_mod, Nat.mul_mod]
  have ev : ((p%q)^(q/2))%q = 1 ↔ IsSquare (p : ZMod q) := by
    rw [ZMod.euler_criterion q h0]
    calc
      _ ↔ (((p%q)^(q/2) : ℕ) : ZMod q).val = (1 : ZMod q).val := by
        rw [ZMod.val_natCast, ZMod.val_one]
      _ ↔ _ := by rw [Nat.cast_pow, ZMod.natCast_mod, (ZMod.val_injective q).eq_iff]
  rw [if_neg h2, periodic_bit _ hq.pos hi]
  dsimp only
  rw [modp]
  by_cases hm : q % 4 = 3
  · rw [if_pos hm, beq_iff_eq, ev,
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : p % 4 = 3) hm hqp.ne',
      not_not]
  · have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (by omega : q % 4 = 1) (by omega : p ≠ 2)
    rw [if_neg hm, bne_iff_ne, Ne, ev, hr]

theorem bits_mul {x y : ℤ} {a b : Bool}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (ha : a = true ↔ x = -1) (hb : b = true ↔ y = -1) :
    (a ^^ b) = true ↔ x*y = -1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all

theorem sign_unit {p v : ℕ} [Fact p.Prime] (hv : 0 < v) (hl : v < p) :
    legendreSym p (v : ℤ) = 1 ∨ legendreSym p (v : ℤ) = -1 := by
  apply legendreSym.eq_one_or_neg_one
  rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hv hl

theorem productBits_spec {p O N i : ℕ} [Fact p.Prime] (h : p = 8*(O+i)+7)
    (hi : i ≤ N) {v t : ℕ} (hv : 0 < v) (hl : v < p) (hvt : v ≤ t) :
    (productBits O N t v).testBit i = true ↔ legendreSym p (v : ℤ) = -1 := by
  induction t generalizing v with
  | zero => omega
  | succ t ih =>
    rw [productBits]
    split
    · have he : v = 1 := by omega
      rw [he, legendreSym.eq_neg_one_iff']
      simp
    · have hq : v.minFac.Prime := Nat.minFac_prime (by omega)
      have he := Nat.minFac_le hv
      have hz := Nat.div_pos he hq.pos
      have ht := Nat.div_lt_self hv hq.one_lt
      have splitV : legendreSym p (v : ℤ) =
          legendreSym p (v.minFac : ℤ) * legendreSym p ((v/v.minFac : ℕ) : ℤ) := by
        rw [← legendreSym.mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.minFac_dvd v)]
      rw [splitV, Nat.testBit_xor]
      exact bits_mul (sign_unit hq.pos (he.trans_lt hl)) (sign_unit hz (ht.trans hl))
        (atPrime_bit h hi hq (he.trans_lt hl)) (ih hz (ht.trans hl) (by omega))

theorem full_bit {N i : ℕ} (hi : i ≤ N) :
    (full N).testBit i = true := by
  rw [full, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem nonResidues_spec {p O N i : ℕ} [Fact p.Prime] (h : p = 8*(O+i)+7)
    (hi : i ≤ N) {v : ℤ} (hv : v ≠ 0) (hl : v.natAbs < p) :
    (nonResidues O N v).testBit i = true ↔ ¬ IsSquare (v : ZMod p) := by
  have hv' : 0 < v.natAbs := by omega
  have k := productBits_spec h hi hv' hl le_rfl
  rw [← legendreSym.eq_neg_one_iff, nonResidues]
  split
  · have hn : legendreSym p (-1) = -1 := by
      apply (legendreSym.eq_neg_one_iff p).mpr
      intro hs
      exact ZMod.exists_sq_eq_neg_one_iff.mp (by simpa using hs) (by omega : p%4=3)
    have e : v = -1 * (v.natAbs : ℤ) := by omega
    conv => rhs; rw [e, legendreSym.mul]
    rw [Nat.testBit_xor, full_bit hi]
    exact bits_mul (Or.inr hn) (sign_unit hv' hl) (iff_of_true rfl hn) k
  · have e : v = (v.natAbs : ℤ) := by omega
    conv => rhs; rw [e]
    exact k

def extend (O N : ℕ) (s : List ℤ) (m : ℕ) (v : ℤ) : ℕ :=
  if v = 0 ∨ v ∈ s then 0 else m &&& nonResidues O N v

def scan (O N lo : ℕ) : ℕ → ℕ → ℤ → List ℤ → ℕ → Bool
  | 0, _, _, _, m => m == 0
  | t+1, j, x, s, m =>
    if m = 0 then true
    else
      let r := x + (2*(j : ℤ)+1)
      let l := x - (2*(j : ℤ)+1)
      let a := extend O N s m r
      let b := extend O N s (m ^^^ a) l
      decide (r.natAbs < lo ∧ l.natAbs < lo) &&
        s.all (fun y => decide ((r-y).natAbs < lo)) &&
        scan O N lo t (j+1) r (r::s) a && scan O N lo t (j+1) l (l::s) b

def survey (O small N fuel : ℕ) : Bool :=
  scan O N (8*(O+small)+7) fuel 0 0 [0] (full N ^^^ ((1 <<< small) - 1))

/-- This is the private tail predicate of the registered parent, unfolded. -/
def Tail (p : ℕ) (f : ℕ → ZMod p) : Prop :=
  f 0 = 0 ∧
    (∀ i j : ℕ, i < j → j ≤ p / 2 → f i ≠ f j) ∧
    (∀ j : ℕ, 0 < j → j ≤ p / 2 → ¬ IsSquare (f j)) ∧
    ∀ j : ℕ, j + 1 ≤ p / 2 →
      let r := f j + 4 * (2 * (j : ZMod p) + 1)
      let l := f j - 4 * (2 * (j : ZMod p) + 1)
      (f (j + 1) = r ∨ f (j + 1) = l) ∧
      ((¬ IsSquare r ∧ (∀ i ≤ j, f i ≠ r)) → f (j + 1) = r)

def scale (p : ℕ) (x : ℤ) : ZMod p := 4 * (x : ZMod p)

def History {p : ℕ} (f : ℕ → ZMod p) (s : List ℤ) (j : ℕ) : Prop :=
  ∀ z, z ∈ s.map (scale p) ↔ ∃ k ≤ j, f k = z

theorem history_next {p j : ℕ} {f : ℕ → ZMod p} {s : List ℤ} {v : ℤ}
    (hs : History f s j) (e : f (j+1) = scale p v) : History f (v::s) (j+1) := by
  intro z
  rw [List.map_cons, List.mem_cons, hs]
  constructor
  · rintro (rfl|⟨k,hk,ez⟩)
    · exact ⟨j+1, le_rfl, e⟩
    · exact ⟨k, by omega, ez⟩
  · rintro ⟨k,hk,rfl⟩
    rcases Nat.eq_or_lt_of_le hk with rfl|lt
    · exact Or.inl e
    · exact Or.inr ⟨k, by omega, rfl⟩

theorem scale_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (v : ℤ) :
    ¬ IsSquare (scale p v) ↔ ¬ IsSquare (v : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  rw [← quadraticChar_neg_one_iff_not_isSquare,
    ← quadraticChar_neg_one_iff_not_isSquare, scale, map_mul,
    show (4 : ZMod p) = 2 ^ 2 by norm_num, quadraticChar_sq_one' h2, one_mul]

theorem extend_keeps {p i O N j m : ℕ} [Fact p.Prime] (h : p = 8*(O+i)+7) (hi : i ≤ N)
    {f : ℕ → ZMod p} (tail : Tail p f) (bound : j+1 ≤ p/2)
    {v : ℤ} (small : v.natAbs < p) {s : List ℤ} (hs : History f s j)
    (ok : m.testBit i = true) (e : f (j+1) = scale p v) :
    (extend O N s m v).testBit i = true := by
  have bad := tail.2.2.1 (j+1) (by omega) bound
  rw [e, scale_iff (by omega)] at bad
  have nv : v ≠ 0 := by
    rintro rfl
    simp at bad
  have fresh : v ∉ s := by
    intro seen
    obtain ⟨k,hk,hf⟩ := (hs _).mp (List.mem_map_of_mem (f := scale p) seen)
    exact tail.2.1 k (j+1) (by omega) bound (hf.trans e.symm)
  rw [extend, if_neg (not_or.mpr ⟨nv, fresh⟩), Nat.testBit_and, ok,
    Bool.true_and, nonResidues_spec h hi nv small]
  exact bad

theorem extend_available {p i O N j m : ℕ} [Fact p.Prime] (h : p = 8*(O+i)+7)
    (hi : i ≤ N) {f : ℕ → ZMod p} {s : List ℤ} (hs : History f s j)
    {v : ℤ} (small : v.natAbs < p) (gap : ∀ w ∈ s, (v-w).natAbs < p)
    (ok : (extend O N s m v).testBit i = true) :
    ¬ IsSquare (scale p v) ∧ ∀ k ≤ j, f k ≠ scale p v := by
  rw [extend] at ok
  split at ok
  · simp at ok
  rename_i ne
  obtain ⟨nv,fresh⟩ := not_or.mp ne
  rw [Nat.testBit_and, Bool.and_eq_true, nonResidues_spec h hi nv small] at ok
  refine ⟨(scale_iff (by omega) _).mpr ok.2, ?_⟩
  intro k hk he
  obtain ⟨w, hw, heq⟩ := List.mem_map.mp ((hs _).mpr ⟨k,hk,he⟩)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = ((4 : ℕ) : ZMod p) by simp, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have coe : (w : ZMod p) = (v : ZMod p) := mul_left_cancel₀ h4 heq
  have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub w v p).mp coe
  have de : v-w = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by simpa using gap w hw)
  exact fresh ((sub_eq_zero.mp de).symm ▸ hw)

theorem scan_reject {p i O N lo : ℕ} [Fact p.Prime] (h : p = 8*(O+i)+7) (hi : i ≤ N)
    (hl : lo ≤ p) {f : ℕ → ZMod p} (tail : Tail p f)
    {t j m : ℕ} {s : List ℤ} {x : ℤ} (hs : History f s j) (cur : f j = scale p x)
    (age : j+t ≤ p/2) (bit : m.testBit i = true) :
    scan O N lo t j x s m ≠ true := by
  induction t generalizing j m s x with
  | zero =>
    intro hc
    rw [scan, beq_iff_eq] at hc
    simp [hc] at bit
  | succ t ih =>
    intro hc
    have ne : m ≠ 0 := by rintro rfl; simp at bit
    rw [scan, if_neg ne] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    let r := x + (2*(j:ℤ)+1)
    let l := x - (2*(j:ℤ)+1)
    let a := extend O N s m r
    let b := extend O N s (m ^^^ a) l
    obtain ⟨⟨⟨⟨sr, sl⟩, gap⟩, cr⟩, cl⟩ := hc
    have bound : j + 1 ≤ p/2 := by omega
    have eqr : f j + 4*(2*(j : ZMod p)+1) = scale p r := by
      simp only [r, cur, scale, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      push_cast
      ring
    have eql : f j - 4*(2*(j : ZMod p)+1) = scale p l := by
      simp only [l, cur, scale, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_one]
      push_cast
      ring
    obtain ⟨choice, forced⟩ := tail.2.2.2 j bound
    rw [eqr, eql] at choice
    rw [eqr] at forced
    by_cases e : f (j+1) = scale p r
    · have hb : a.testBit i = true :=
        extend_keeps h hi tail bound (sr.trans_le hl) hs bit e
      exact ih (history_next hs e) e (by omega) hb cr
    · have na : a.testBit i ≠ true := fun hbit =>
        e (forced (extend_available h hi hs (sr.trans_le hl)
          (fun w hw => (gap w hw).trans_le hl) hbit))
      have ok : (m ^^^ a).testBit i = true := by
        rw [Nat.testBit_xor, bit, Bool.eq_false_iff.mpr na]
        rfl
      have el := choice.resolve_left e
      have hb : b.testBit i = true :=
        extend_keeps h hi tail bound (sl.trans_le hl) hs ok el
      exact ih (history_next hs el) el (by omega) hb cl

theorem survey_sound {O small N fuel : ℕ} (cert : survey O small N fuel = true)
    {p i : ℕ} [Fact p.Prime] (h : p = 8*(O+i)+7) (low : small ≤ i) (hi : i ≤ N)
    (age : fuel ≤ p/2) {f : ℕ → ZMod p} (tail : Tail p f) : False := by
  have hs : History f [0] 0 := by
    intro z
    simp [tail.1, scale, eq_comm]
  have bit : (full N ^^^ ((1 <<< small) - 1)).testBit i = true := by
    rw [Nat.testBit_xor, full_bit hi, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_false (by omega : ¬ i < small)]
    rfl
  exact scan_reject h hi (by omega : 8*(O+small)+7 ≤ p) tail hs
    (by simp [tail.1, scale] : f 0 = scale p 0) (by simpa using age : 0+fuel ≤ p/2) bit cert

set_option maxHeartbeats 0 in
theorem smallInterval : survey 0 62 255 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band0 : survey 0 256 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band1 : survey 2097152 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band2 : survey 4194304 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band3 : survey 6291456 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band4 : survey 8388608 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band5 : survey 10485760 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band6 : survey 12582912 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band7 : survey 14680064 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band8 : survey 16777216 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band9 : survey 18874368 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band10 : survey 20971520 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band11 : survey 23068672 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band12 : survey 25165824 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band13 : survey 27262976 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band14 : survey 29360128 0 2097151 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem band15 : survey 31457280 0 2097151 64 = true := by decide +kernel

theorem finite_obstruction {p : ℕ} (pp : p.Prime) (lo : 500 < p) (hi : p ≤ 268435456)
    (hm : p%8 = 7) {f : ℕ → ZMod p} (tail : Tail p f) : False := by
  let : Fact p.Prime := ⟨pp⟩
  by_cases hsmall : p/8 ≤ 255
  · exact survey_sound smallInterval (i := p/8) (p := p) (by omega) (by omega) hsmall
      (by omega) tail
  by_cases h0 : p/8 < 2097152
  · exact survey_sound band0 (i := p/8 - 0) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h1 : p/8 < 4194304
  · exact survey_sound band1 (i := p/8 - 2097152) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h2 : p/8 < 6291456
  · exact survey_sound band2 (i := p/8 - 4194304) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h3 : p/8 < 8388608
  · exact survey_sound band3 (i := p/8 - 6291456) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h4 : p/8 < 10485760
  · exact survey_sound band4 (i := p/8 - 8388608) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h5 : p/8 < 12582912
  · exact survey_sound band5 (i := p/8 - 10485760) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h6 : p/8 < 14680064
  · exact survey_sound band6 (i := p/8 - 12582912) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h7 : p/8 < 16777216
  · exact survey_sound band7 (i := p/8 - 14680064) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h8 : p/8 < 18874368
  · exact survey_sound band8 (i := p/8 - 16777216) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h9 : p/8 < 20971520
  · exact survey_sound band9 (i := p/8 - 18874368) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h10 : p/8 < 23068672
  · exact survey_sound band10 (i := p/8 - 20971520) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h11 : p/8 < 25165824
  · exact survey_sound band11 (i := p/8 - 23068672) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h12 : p/8 < 27262976
  · exact survey_sound band12 (i := p/8 - 25165824) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h13 : p/8 < 29360128
  · exact survey_sound band13 (i := p/8 - 27262976) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  by_cases h14 : p/8 < 31457280
  · exact survey_sound band14 (i := p/8 - 29360128) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail
  exact survey_sound band15 (i := p/8 - 31457280) (p := p)
      (by omega) (by omega) (by omega) (by omega) tail

end Grasshopper329230

theorem OMA.solution : OMA.R_oeis_a329230_R1_H1_R1_H1_R1.H1 := by
  intro p pp lo hi hm
  rintro ⟨f, tail⟩
  exact Grasshopper329230.finite_obstruction pp lo hi hm (f := f) tail
