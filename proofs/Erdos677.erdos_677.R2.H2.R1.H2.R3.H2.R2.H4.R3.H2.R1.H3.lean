import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1

/-!
# Two local sign products on the seven-term curve

For the two masks of H3, calculate the signs at every prime. For 2, 3
and 5 the argument uses the lcm hypothesis at that prime alone. For
larger primes we work entirely with the curve. Insert the pair (7,3)
into the first mask so that the required signs are both positive. This
accounts for the negative sign at 7, and changes no sign above 7.

At the 53 rational centers, use integral Taylor jets of order up to three.
When a leading coefficient degenerates, branch on compatible lifts of
residues and the two square classes of units. At other points only
off-diagonal neighbors in the masks need to be separated. Signed products
of these neighbors are squares modulo residual factors of the line
sections. The diagonal entries contribute a sign and a unit square.

The local arguments build on our proofs for the related reductions
#420205 and #420313. We adapt @KoukiHama's dyadic argument and XOR
fold (#420107), the parameter argument SignParam (#419983) and the
small-prime symbol computations in #420205. All checks on the present
masks, including the new line-section identities, are included here.
-/

namespace OMA.Exc

open Finset

def sqPower (p a : ℕ) (i : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p)
    (fun _ f n => let r := f (n / 2)
                  (r^2 * (if n % 2 = 1 then a else 1)) % p) i

def nonsq (p : ℕ) (z : ℤ) : Bool :=
  let a := (z % p).toNat
  a != 0 && sqPower p a ((p / 2).log2 + 1) (p / 2) != 1

-- The XOR fold is adapted from @KoukiHama's dyadic proof, PR #420107.
-- Here a machine word packs the 48 columns of one profile.
def colRow (p t ev un i : ℕ) : ℕ :=
  ((t >>> (i*(i+1)/2)) % 2^(i+1)) &&&
    ((if ev.testBit i then (if p % 4 = 3 then ev ^^^ un else un) else 0) ^^^
      (if un.testBit i then ev else 0))

def colFold (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r ^^^ f i) n

def colParity (n x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i r => r ^^ x.testBit i) n

def signBit (p t ev un : ℕ) : ℕ :=
  (colParity 48 (colFold 48 (colRow p t ev un))).toNat

def word (g : ℕ → Bool) : ℕ := colFold 48 (fun i => if g i then 2^i else 0)

lemma word_bit (g : ℕ → Bool) (i : ℕ) (hi : i < 48) : (word g).testBit i = g i := by
  let f := fun j : ℕ => if g j then 2^j else (0 : ℕ)
  have h (n : ℕ) : (colFold n f).testBit i = if i < n then g i else false := by
    induction n with
    | zero => simp [colFold]
    | succ n ih =>
      rw [show colFold (n+1) f = (colFold n f ^^^ f n) by rfl, Nat.testBit_xor, ih]
      by_cases e : n = i
      · subst n
        cases hb : g i <;> simp [f, hb]
      · have hz : (f n).testBit i = false := by
          cases hb : g n <;> simp [f, hb, e]
        rw [hz, Bool.xor_false]
        by_cases h' : i < n
        · rw [if_pos h', if_pos (show i < n+1 by omega)]
        · rw [if_neg h', if_neg (show ¬ i < n+1 by omega)]
  exact (h 48).trans (if_pos hi)

lemma colParity_step (n x : ℕ) :
    colParity (n+1) x = (colParity n x ^^ x.testBit n) := rfl

lemma colParity_zero (n : ℕ) : colParity n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [colParity_step, ih]

lemma colParity_xor (n x y : ℕ) :
    colParity n (x ^^^ y) = (colParity n x ^^ colParity n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colParity_step, ih, Nat.testBit_xor, colParity_step, colParity_step]
    cases colParity n x <;> cases colParity n y <;>
      cases x.testBit n <;> cases y.testBit n <;> rfl

lemma colParity_clip (p t ev un i m : ℕ) (h : i+1 ≤ m) :
    colParity m (colRow p t ev un i) = colParity (i+1) (colRow p t ev un i) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have e : (colRow p t ev un i).testBit m = false := by
      simp [colRow, Nat.not_lt_of_le h]
    rw [colParity_step, ih, e, Bool.xor_false]

lemma colRow_bit (p t ev un i j : ℕ) (h : j < i+1) :
    (colRow p t ev un i).testBit j =
      (t.testBit (i*(i+1)/2+j) &&
        (((decide (p % 4 = 3) && (ev.testBit i && ev.testBit j)) ^^
          (un.testBit i && ev.testBit j)) ^^ (un.testBit j && ev.testBit i))) := by
  by_cases h3 : p % 4 = 3 <;> cases he : ev.testBit i <;> cases hu : un.testBit i <;>
    simp [colRow, h, he, hu, h3, Bool.xor_comm]

lemma sqPower_val (p a i n : ℕ) [NeZero p] (hn : n < 2 ^ i) :
    sqPower p a i n = ((a : ZMod p)^n).val := by
  induction i generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this, pow_zero, ZMod.val_one_eq_one_mod]
    rfl
  | succ i ih =>
    have h : n / 2 < 2^i := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [pow_succ] using hn
    change (sqPower p a i (n / 2) ^ 2 *
      (if n % 2 = 1 then a else 1)) % p = _
    rw [ih _ h, ← ZMod.val_natCast]
    congr 1
    rw [pow_two, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ← pow_add]
    rcases Nat.mod_two_eq_zero_or_one n with k | k
    · rw [k, if_neg (by decide : ¬ (0:ℕ)=1), Nat.cast_one, mul_one,
        show n / 2 + n / 2 = n by omega]
    · rw [k, if_pos rfl, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]

lemma nonsq_eq {p : ℕ} [Fact p.Prime] (hp : 5 < p) (z : ℤ) :
    nonsq p z = decide (legendreSym p z = -1) := by
  have hv : (z % p).toNat = (z : ZMod p).val := by
    rw [← ZMod.val_intCast, Int.toNat_natCast]
  simp only [nonsq, hv, sqPower_val p _ _ _ Nat.lt_log2_self, ZMod.natCast_zmod_val]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ne_eq,
    ZMod.val_eq_zero, ZMod.val_eq_one (by omega : 1 < p), legendreSym.eq_neg_one_iff]
  by_cases h : (z : ZMod p) = 0
  · simp [h]
  · simp [h, ZMod.euler_criterion p h]

def SQ (p : ℕ) [Fact p.Prime] (a : ℤ) (b : Bool) : Prop :=
  legendreSym p a = if b then -1 else 1

lemma SQ.one {p : ℕ} [Fact p.Prime] : SQ p 1 false :=
  legendreSym.at_one p

lemma SQ.neg {p : ℕ} [Fact p.Prime] :
    SQ p (-1) (decide (p % 4 = 3)) := by
  unfold SQ
  have h : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  by_cases e : p % 4 = 3
  · rw [if_pos (by simp [e]), legendreSym.eq_neg_one_iff]
    simpa only [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff, not_not] using e
  · rw [if_neg (by simp [e]), legendreSym.eq_one_iff p h]
    simpa only [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff] using e

lemma SQ.unit {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) : SQ p u (nonsq p u) := by
  have h : (u : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
  unfold SQ
  rw [nonsq_eq hp]
  rcases legendreSym.eq_one_or_neg_one p h with e | e <;> rw [e] <;> decide

lemma SQ.mul {p : ℕ} [Fact p.Prime]
    {x y : ℤ} {a b : Bool} (hx : SQ p x a) (hy : SQ p y b) :
    SQ p (x*y) (a ^^ b) := by
  unfold SQ at *
  rw [legendreSym.mul, hx, hy]
  cases a <;> cases b <;> decide

lemma SQ.pow {p : ℕ} [Fact p.Prime]
    {x : ℤ} {a : Bool} (h : SQ p x a) (n : ℕ) :
    SQ p (x^n) (a && (n%2 == 1)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa using (SQ.one (p:=p))
  | succ n ih =>
    have parity : (a && ((n+1)%2 == 1)) = ((a && (n%2 == 1)) ^^ a) := by
      rw [Nat.add_mod]
      have h : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases h with h | h <;> rw [h] <;> cases a <;> rfl
    rw [pow_succ, parity]
    exact SQ.mul ih h

lemma SQ.row {p : ℕ} [Fact p.Prime]
    (n x : ℕ) (f : ℕ → ℤ) (h : ∀ j < n, SQ p (f j) (x.testBit j)) :
    SQ p (∏ j ∈ range n, f j) (colParity n x) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, colParity_step]
    exact SQ.mul (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

lemma SQ.rows {p : ℕ} [Fact p.Prime]
    (n : ℕ) (g : ℕ → ℕ) (f : ℕ → ℤ) (h : ∀ i < n, SQ p (f i) (colParity 48 (g i))) :
    SQ p (∏ i ∈ range n, f i) (colParity 48 (colFold n g)) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty, show colFold 0 g = 0 by rfl, colParity_zero]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, show colFold (n+1) g = (colFold n g ^^^ g n) by rfl, colParity_xor]
    exact SQ.mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

lemma SQ.render {p : ℕ} [Fact p.Prime] {a : ℤ} {b : Bool} (hb : b.toNat = 0)
    (h : SQ p a b) : ∃ z : ℤ, z.gcd p = 1 ∧ a % p = z^2 % p := by
  have h1 : legendreSym p a = 1 := by
    rw [Bool.toNat_eq_zero] at hb
    rw [hb] at h
    exact h
  have nz : (a : ZMod p) ≠ 0 := fun e =>
    one_ne_zero (h1.symm.trans ((legendreSym.eq_zero_iff p a).mpr e))
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp ((legendreSym.eq_one_iff p nz).mp h1)
  have rn : r ≠ 0 := by
    intro e
    apply nz
    rw [hr, e, sq, zero_mul]
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

lemma oddProd (i j : ℕ) :
    (i*j%2 == 1) = ((i%2 == 1) && (j%2 == 1)) := by
  rw [Nat.mul_mod]
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  have hj : j%2 = 0 ∨ j%2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;> rfl

lemma signSound {p : ℕ} [Fact p.Prime] (hp : 5 < p) (I : ℕ → ℕ) (U : ℕ → ℤ) (t ev un : ℕ)
    (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i) (hv : ∀ i < 48, ev.testBit i = (I i % 2 == 1))
    (hn : ∀ i < 48, un.testBit i = nonsq p (U i)) (hs : signBit p t ev un = 0) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = z^2 % p := by
  unfold signBit at hs
  apply SQ.render hs
  refine SQ.rows 48 _ _ fun i hi => ?_
  rw [colParity_clip p t ev un i 48 hi]
  refine SQ.row (i+1) _ _ fun j hj => ?_
  have hj' : j < 48 := by omega
  rw [colRow_bit p t ev un i j hj, hv i hi, hv j hj', hn i hi, hn j hj', ← oddProd]
  split
  next h =>
    rw [h, Bool.true_and]
    exact SQ.mul (SQ.mul (SQ.pow SQ.neg _)
      (SQ.pow (SQ.unit hp _ (hu i hi)) _)) (SQ.pow (SQ.unit hp _ (hu j hj')) _)
  next h =>
    rw [Bool.eq_false_iff.mpr h, Bool.false_and]
    exact SQ.one

end OMA.Exc

namespace OMA.Exc

def maskA : ℕ := 0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760880
def maskB : ℕ := 0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000

def Good (p : ℕ) (z : ℕ → ℕ) : Prop :=
  signBit p maskA (word fun i => z i / 2 == 1) (word fun i => z i % 2 == 1) = 0 ∧
  signBit p maskB (word fun i => z i / 2 == 1) (word fun i => z i % 2 == 1) = 0

def chooseCheck (d : ℕ) (k : ℕ → Bool) : Bool :=
  if d = 4 then k 0 && k 1 && k 2 && k 3 else k d

def walkCheck (p : ℕ) (ds : List ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun ev un => signBit p maskA ev un == 0 && signBit p maskB ev un == 0)
    (fun i rest ev un =>
      let j := 48 - (i+1)
      chooseCheck (ds.getD j 4) fun d =>
        rest (ev ^^^ (if d / 2 == 1 then 2^j else 0))
          (un ^^^ (if d % 2 == 1 then 2^j else 0))) n

def passes (p : ℕ) (ds : List ℕ) : Bool := walkCheck p ds 48 0 0

lemma chooseCheck_sound {d a : ℕ} (ha : a < 4) (hd : d ≠ 4 → a = d)
    (k : ℕ → Bool) (h : chooseCheck d k) : k a := by
  by_cases e : d = 4
  · simp only [chooseCheck, if_pos e, Bool.and_eq_true] at h
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · rw [hd e]
    simpa only [chooseCheck, if_neg e] using h

lemma passes_sound {p : ℕ} {ds : List ℕ} {z : ℕ → ℕ}
    (hz : ∀ i < 48, z i < 4) (he : ∀ i < 48, ds.getD i 4 ≠ 4 → z i = ds.getD i 4)
    (h : passes p ds) : Good p z := by
  let v := fun i : ℕ => if z i / 2 == 1 then 2^i else (0 : ℕ)
  let u := fun i : ℕ => if z i % 2 == 1 then 2^i else (0 : ℕ)
  have aux (n : ℕ) (hn : n ≤ 48)
      (hc : walkCheck p ds n (colFold (48-n) v) (colFold (48-n) u)) : Good p z := by
    induction n with
    | zero =>
      change (signBit p maskA (colFold 48 v) (colFold 48 u) == 0 &&
        signBit p maskB (colFold 48 v) (colFold 48 u) == 0) = true at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc
    | succ n ih =>
      let j := 48 - (n+1)
      have hj : j < 48 := by unfold j; omega
      apply ih (by omega)
      rw [show 48-n = j + 1 by unfold j; omega]
      exact chooseCheck_sound (hz j hj) (he j hj)
        (fun d => walkCheck p ds n
          (colFold j v ^^^ (if d / 2 == 1 then 2^j else 0))
          (colFold j u ^^^ (if d % 2 == 1 then 2^j else 0))) hc
  exact aux 48 (by decide) h

end OMA.Exc

namespace OMA.Exc

def tag (p r : ℕ) (a : ℤ) : ℕ := 2*(r%2)+(nonsq p a).toNat

def atom (p : ℕ) (x : ℤ) : ℕ :=
  tag p (x.natAbs.factorization p) (x / (p:ℤ)^(x.natAbs.factorization p))

lemma nonsq_mul {p : ℕ} [Fact p.Prime] (hp : 5 < p) {a b : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) :
    nonsq p (a*b) = (nonsq p a ^^ nonsq p b) := by
  rw [nonsq_eq hp, nonsq_eq hp, nonsq_eq hp, legendreSym.mul]
  have ua : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  have ub : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  rcases legendreSym.eq_one_or_neg_one p ua with ea|ea <;>
    rcases legendreSym.eq_one_or_neg_one p ub with eb|eb <;>
    rw [ea, eb] <;> decide

lemma tag_mul {p : ℕ} [Fact p.Prime] (hp : 5 < p) (r s : ℕ) {a b : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) :
    tag p (r+s) (a*b) = (tag p r a ^^^ tag p s b) := by
  have hu := nonsq_mul hp ha hb
  unfold tag
  rw [hu, Nat.add_mod r s]
  have er : r%2 = 0 ∨ r%2 = 1 := by omega
  have es : s%2 = 0 ∨ s%2 = 1 := by omega
  rcases er with er|er <;> rcases es with es|es <;>
    rw [er, es] <;> cases nonsq p a <;> cases nonsq p b <;> rfl

lemma atom_form {p : ℕ} (hp : p.Prime) (r : ℕ) {a : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) : atom p ((p:ℤ)^r*a) = tag p r a := by
  have hpn : (p:ℤ) ≠ 0 := by have := hp.pos; omega
  have hna : a.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (fun h => ha (h.symm ▸ dvd_zero _))
  have hfac : ((p:ℤ)^r*a).natAbs.factorization p = r := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      Nat.factorization_mul ((Nat.pow_pos hp.pos).ne') hna,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h => ha (Int.natCast_dvd.mpr h)), add_zero]
  unfold atom
  rw [hfac, Int.mul_ediv_cancel_left _ (Int.pow_ne_zero hpn)]

lemma decomp {p : ℕ} [Fact p.Prime] (_hp : 5 < p) {x : ℤ} (hx : x≠0) :
    ∃ (r : ℕ) (a : ℤ), x=(p:ℤ)^r*a ∧ ¬(p:ℤ)∣a ∧ atom p x=tag p r a := by
  have pp : p.Prime := Fact.out
  let r := x.natAbs.factorization p
  have hd : (p:ℤ)^r ∣ x := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact Nat.ordProj_dvd _ _
  let a := x / (p:ℤ)^r
  have he : (p:ℤ)^r*a = x := Int.mul_ediv_cancel' hd
  refine ⟨r,a,he.symm,?_,rfl⟩
  intro h
  have hd' : (p:ℤ)^(r+1) ∣ x := by
    rw [pow_succ, ← he]
    exact mul_dvd_mul_left _ h
  rw [← Int.natCast_pow, Int.natCast_dvd] at hd'
  exact Nat.not_succ_le_self _ ((pp.pow_dvd_iff_le_factorization
    (Int.natAbs_ne_zero.mpr hx)).mp hd')

lemma atom_mul {p : ℕ} [Fact p.Prime] (hp : 5 < p) {x y : ℤ} (hx : x≠0) (hy : y≠0) :
    atom p (x*y) = (atom p x ^^^ atom p y) := by
  have pp : p.Prime := Fact.out
  obtain ⟨r,a,ex,ha,tx⟩ := decomp hp hx
  obtain ⟨s,b,ey,hb,ty⟩ := decomp hp hy
  have hu : ¬ (p:ℤ) ∣ a*b := by
    rw [Int.natCast_dvd, Int.natAbs_mul, pp.dvd_mul]
    exact fun h => h.elim (fun h' => ha (Int.natCast_dvd.mpr h'))
      (fun h' => hb (Int.natCast_dvd.mpr h'))
  rw [tx, ty, ex, ey, mul_mul_mul_comm, ← pow_add, atom_form pp _ hu, tag_mul hp r s ha hb]

lemma atom_pow {p : ℕ} [Fact p.Prime] (hp : 5 < p) (r : ℕ) :
    atom p ((p:ℤ)^r) = 2*(r%2) := by
  have pp : p.Prime := Fact.out
  have hu : ¬ (p:ℤ) ∣ 1 := by
    rw [Int.natCast_dvd, Int.natAbs_one]
    exact pp.not_dvd_one
  have he := atom_form pp r hu
  rw [mul_one] at he
  simp [he, tag, nonsq_eq hp, legendreSym.at_one]

lemma atom_unit {p : ℕ} [Fact p.Prime] (_hp : 5 < p) {x : ℤ} (hx : ¬ (p:ℤ)∣x) :
    atom p x = (nonsq p x).toNat := by
  have pp : p.Prime := Fact.out
  have he := atom_form pp 0 hx
  rw [pow_zero, one_mul] at he
  rw [he]
  exact zero_add _

end OMA.Exc

namespace OMA.Exc

def cap (p : ℕ) : ℕ → ℤ → ℕ :=
  Nat.rec (motive := fun _ => ℤ → ℕ) (fun _ => 4)
    (fun _ f z => if z % p = 0 then
      let t := f (z / p)
      if t = 4 then 4 else t ^^^ 2
    else (nonsq p z).toNat)

lemma cap_succ (p k : ℕ) (z : ℤ) :
    cap p (k+1) z = if z % p = 0 then
      let t := cap p k (z / p)
      if t = 4 then 4 else t ^^^ 2
    else (nonsq p z).toNat := rfl

lemma cap_one {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m) :
    cap p m 1 = 0 := by
  obtain _|k := m
  · omega
  have h1 : (1:ℤ) % (p:ℤ) = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  simp [cap_succ, h1, nonsq_eq hp, legendreSym.at_one]

lemma atom_nsq_mod {p : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (p:ℤ)]) :
    nonsq p x = nonsq p y := by
  change x % (p:ℤ) = y % (p:ℤ) at h
  unfold nonsq
  rw [h]

lemma atom_bound (p : ℕ) (x : ℤ) : atom p x < 4 := by
  have aux (r : ℕ) (a : ℤ) : tag p r a < 4 := by
    unfold tag
    cases nonsq p a <;> simp <;> omega
  exact aux _ _

lemma cap_bound (p k : ℕ) (y : ℤ) : cap p k y ≤ 4 := by
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    rw [cap_succ]
    split
    · specialize ih (y/p)
      have ht : cap p k (y/p) = 0 ∨ cap p k (y/p) = 1 ∨ cap p k (y/p) = 2 ∨
          cap p k (y/p) = 3 ∨ cap p k (y/p) = 4 := by omega
      rcases ht with ht|ht|ht|ht|ht <;> rw [ht] <;> decide
    · cases nonsq p y <;> decide

lemma cap_sound {p : ℕ} [Fact p.Prime] (hp : 5 < p) {k : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD (p:ℤ)^k]) (hu : cap p k y ≠ 4) :
    x≠0 ∧ atom p x=cap p k y := by
  induction k generalizing x y with
  | zero => exact False.elim (hu rfl)
  | succ k ih =>
    have pp : (p:ℤ) ≠ 0 := by omega
    rw [pow_succ'] at h
    have hm : x ≡ y [ZMOD (p:ℤ)] := h.of_dvd (Int.dvd_mul_right _ _)
    rw [cap_succ] at hu ⊢
    by_cases hz : y % (p:ℤ) = 0
    · rw [if_pos hz] at hu ⊢
      have ht : cap p k (y/p) ≠ 4 := by
        intro ht
        exact hu (by simp only [ht, if_true])
      have ey := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)
      have ex := Int.mul_ediv_cancel' (hm.dvd_iff.mpr (Int.dvd_of_emod_eq_zero hz))
      have hq : x / p ≡ y / p [ZMOD (p:ℤ)^k] := by
        apply Int.ModEq.mul_left_cancel' pp
        rw [ex, ey]
        exact h
      obtain ⟨hx, ha⟩ := ih hq ht
      have he : atom p (p:ℤ) = 2 := by simpa using atom_pow hp 1
      refine ⟨by rw [← ex]; exact mul_ne_zero pp hx, ?_⟩
      calc
        atom p x = atom p ((p:ℤ)*(x/p)) := congrArg (atom p) ex.symm
        _ = _ := by rw [atom_mul hp pp hx, he, ha, Nat.xor_comm]; exact (if_neg ht).symm
    · rw [if_neg hz]
      have hx : ¬ (p:ℤ) ∣ x := fun hd => hz (Int.emod_eq_zero_of_dvd (hm.dvd_iff.mp hd))
      refine ⟨fun h0 => hx (h0.symm ▸ dvd_zero _), ?_⟩
      rw [atom_unit hp hx, atom_nsq_mod hm]

end OMA.Exc

namespace OMA.Exc

def F (x : ℤ) := x*(x^2-1)*(x^2-4)*(x^2-9)

def HF (d x : ℤ) := x*(x^2-d^2)*(x^2-4*d^2)*(x^2-9*d^2)

def HD (d x : ℤ) := 7*x^6-70*d^2*x^4+147*d^4*x^2-36*d^6

def taylor (d x : ℤ) : ℕ → ℤ
  | 0 => HF d x
  | 1 => HD d x
  | 2 => 21*x^5-140*d^2*x^3+147*d^4*x
  | 3 => 35*x^4-140*d^2*x^2+49*d^4
  | 4 => 35*x^3-70*d^2*x
  | 5 => 21*x^2-14*d^2
  | 6 => 7*x
  | 7 => 1
  | _ => 0

def coef (d A B a b i j : ℤ) (k : ℕ) : ℤ :=
  A*j^7*taylor d a k - B*(-i)^k*j^(7-k)*taylor d b k

/-- Divided difference, including the diagonal. -/
def sec (j z t : ℤ) : ℤ :=
  (z^6+z^5*t+z^4*t^2+z^3*t^3+z^2*t^4+z*t^5+t^6) -
    14*j^2*(z^4+z^3*t+z^2*t^2+z*t^3+t^4) + 49*j^4*(z^2+z*t+t^2) - 36*j^6

lemma sec_center (d j b : ℤ) : sec (j*d) (j*b) (j*b) = j^6*HD d b := by
  unfold sec HD
  ring

lemma sec_mod (d j b z t N : ℤ) (hz : z ≡ j*b [ZMOD N]) (ht : t ≡ j*b [ZMOD N]) :
    sec (j*d) z t ≡ j^6*HD d b [ZMOD N] := by
  rw [← sec_center]
  unfold sec
  gcongr

lemma HF_sec (d z t : ℤ) : (z-t)*sec d z t = HF d z - HF d t := by
  unfold sec HF
  ring

lemma HF_scale (j d y : ℤ) : HF (j*d) (j*y) = j^7*HF d y := by
  unfold HF
  ring

lemma curve_scale {A B X Y : ℤ} (eq : B*F Y = A*F X) (d : ℤ) :
    B*HF d (d*Y) = A*HF d (d*X) := by
  have scale (x : ℤ) : HF d (d*x) = d^7*F x := by
    unfold HF F
    ring
  rw [scale, scale]
  linear_combination d^7*eq

set_option maxHeartbeats 900000 in
lemma HF_expand (d j x u : ℤ) :
    HF (j*d) (j*x+u) =
      j^7*taylor d x 0 + j^6*taylor d x 1*u + j^5*taylor d x 2*u^2 +
      j^4*taylor d x 3*u^3 + j^3*taylor d x 4*u^4 + j^2*taylor d x 5*u^5 +
      j*taylor d x 6*u^6 + taylor d x 7*u^7 := by
  simp only [HF, taylor, HD]
  ring

set_option maxHeartbeats 1100000 in
lemma residual (X Y d A B a b i j w h : ℤ) (hx : X=a+h)
    (eq : B*HF d Y = A*HF d X) (hw : i*a+j*b+w=0) :
    (i*X+j*Y+w)*(B*sec (j*d) (j*Y) (j*b-i*h)) =
      coef d A B a b i j 0 + coef d A B a b i j 1*h + coef d A B a b i j 2*h^2 +
      coef d A B a b i j 3*h^3 + coef d A B a b i j 4*h^4 +
      coef d A B a b i j 5*h^5 + coef d A B a b i j 6*h^6 +
      coef d A B a b i j 7*h^7 := by
  have line : i*X+j*Y+w = j*Y-(j*b-i*h) := by
    rw [hx]
    linear_combination hw
  have left : HF d (a+h) = HF (1*d) (1*a+h) := by rw [one_mul, one_mul]
  rw [line, mul_left_comm, HF_sec, HF_scale, mul_sub, mul_left_comm B (j^7),
    eq, hx, left, show j*b-i*h = j*b+(-i)*h by ring, HF_expand, HF_expand]
  norm_num only [coef]
  ring

end OMA.Exc

namespace OMA.Exc

lemma leadingTerm (A : ℕ → ℤ) (m : ℤ) (k : ℕ)
    (hk : k=1 ∨ k=2 ∨ k=3) (hc : ∀ n : ℕ, n<k → A n=0) :
    ∃ T : ℤ, A 0 + A 1*m + A 2*m^2 + A 3*m^3 + A 4*m^4 +
      A 5*m^5 + A 6*m^6 + A 7*m^7 = m^k * (A k + m*T) := by
  rcases hk with rfl | rfl | rfl
  · refine ⟨A 2 + m*(A 3 + m*(A 4 + m*(A 5 + m*(A 6 + m*A 7)))), ?_⟩
    rw [hc 0 (by decide)]
    ring
  · refine ⟨A 3 + m*(A 4 + m*(A 5 + m*(A 6 + m*A 7))), ?_⟩
    rw [hc 0 (by decide), hc 1 (by decide)]
    ring
  · refine ⟨A 4 + m*(A 5 + m*(A 6 + m*A 7)), ?_⟩
    rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)]
    ring

/- Evaluate a leading term modulo the chosen power of the base. -/
set_option maxHeartbeats 750000 in
lemma highResidual (X Y d A B a b i j w u v : ℤ) (p m r k : ℕ)
    (hr : m ≤ r) (hx : X = a+(p:ℤ)^r*u) (hy : Y = b+(p:ℤ)^r*v)
    (eq : B*HF d Y = A*HF d X) (hw : i*a+j*b+w = 0)
    (hk : k=1 ∨ k=2 ∨ k=3) (hc : ∀ n : ℕ, n<k → coef d A B a b i j n = 0) :
    ∃ C D : ℤ, C ≡ coef d A B a b i j k*u^k [ZMOD (p:ℤ)^m] ∧
      D ≡ B*j^6*HD d b [ZMOD (p:ℤ)^m] ∧
      (i*X+j*Y+w)*D = (p:ℤ)^(r*k)*C := by
  have zero (z : ℤ) : (p:ℤ)^r*z ≡ 0 [ZMOD (p:ℤ)^m] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) z)
  have zy : Y ≡ b [ZMOD (p:ℤ)^m] := by
    rw [hy]
    simpa only [add_zero] using (zero v).add_left b
  have zt : j*b-i*((p:ℤ)^r*u) ≡ j*b [ZMOD (p:ℤ)^m] := by
    simpa only [mul_zero, sub_zero] using ((zero u).mul_left i).sub_left (j*b)
  let L := fun n : ℕ => coef d A B a b i j n * u^n
  have small (n : ℕ) (hn : n < k) : L n = 0 := by
    unfold L
    rw [hc n hn, zero_mul]
  obtain ⟨T, hT⟩ := leadingTerm L ((p:ℤ)^r) k hk small
  refine ⟨L k + (p:ℤ)^r*T, B*sec (j*d) (j*Y) (j*b-i*((p:ℤ)^r*u)), ?_, ?_, ?_⟩
  · simpa only [add_zero] using (zero T).add_left (L k)
  · rw [mul_assoc B (j^6)]
    exact (sec_mod _ _ _ _ _ _ (zy.mul_left j) zt).mul_left B
  · rw [residual X Y d A B a b i j w _ hx eq hw, pow_mul, ← hT]
    unfold L
    ring

lemma highCoprime {p : ℕ} [Fact p.Prime] (_hp : 5 < p) {U : ℤ}
    (hu : ¬ (p:ℤ) ∣ U) (n k : ℕ) : Int.gcd ((p:ℤ)^n) (U^k) = 1 := by
  have hp' : Nat.Prime p := Fact.out
  have h : Nat.Coprime p U.natAbs := hp'.coprime_iff_not_dvd.mpr (by
    intro q
    exact hu (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using q)))
  simpa only [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast] using
    ((h.pow_left n).pow_right k).gcd_eq_one

lemma high_extract {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {d A B X Y a b : ℤ} (hx : d*X ≡ a [ZMOD (p:ℤ)^m]) (hy : d*Y ≡ b [ZMOD (p:ℤ)^m])
    (hne : d*X ≠ a) (eq : B*F Y = A*F X) (hc : B*HF d b = A*HF d a)
    (hder : ¬ (p:ℤ) ∣ B*HD d b) :
    ∃ (r : ℕ) (U V : ℤ), m ≤ r ∧ d*X=a+(p:ℤ)^r*U ∧ d*Y=b+(p:ℤ)^r*V ∧ ¬ (p:ℤ) ∣ U := by
  let r := (d*X-a).natAbs.factorization p
  have pp : Nat.Prime p := Fact.out
  have div_iff (k : ℕ) : (p:ℤ)^k ∣ d*X-a ↔ k ≤ r := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact pp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hr := (div_iff m).mp (Int.modEq_iff_dvd.mp hx.symm)
  have dx := (div_iff r).mpr (le_refl _)
  obtain ⟨U, ex⟩ := dx
  have hu : ¬ (p:ℤ) ∣ U := by
    intro h
    have hh : (p:ℤ)^(r+1) ∣ d*X-a := by
      rw [pow_succ, ex]
      exact mul_dvd_mul_left _ h
    exact Nat.not_succ_le_self _ ((div_iff _).mp hh)
  have sy : sec d (d*Y) b ≡ HD d b [ZMOD (p:ℤ)] := by
    have hy' : d*Y ≡ b [ZMOD (p:ℤ)] :=
      hy.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p:ℤ) hm)
    simpa only [one_pow, one_mul] using
      sec_mod d 1 b (d*Y) b p (by rw [one_mul]; exact hy') (by rw [one_mul])
  have nd : ¬ (p:ℤ) ∣ B*sec d (d*Y) b := by
    intro q
    exact hder (Int.modEq_zero_iff_dvd.mp ((sy.mul_left B).symm.trans (Int.modEq_zero_iff_dvd.mpr q)))
  have cop : Int.gcd ((p:ℤ)^r) (B*sec d (d*Y) b) = 1 := by
    simpa using highCoprime hp nd r 1
  have line : (d*Y-b)*(B*sec d (d*Y) b) = (d*X-a)*(A*sec d (d*X) a) := by
    rw [mul_left_comm, mul_left_comm (d*X-a), HF_sec, HF_sec,
      mul_sub, mul_sub, curve_scale eq d, hc]
  have dy : (p:ℤ)^r ∣ d*Y-b := by
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ cop
    rw [line]
    exact dvd_mul_of_dvd_left ((div_iff r).mpr (le_refl _)) _
  obtain ⟨V, ey⟩ := dy
  exact ⟨r,U,V,hr,by linear_combination ex,by linear_combination ey,hu⟩

end OMA.Exc

namespace OMA.Exc

abbrev Form := ℤ × ℤ × ℤ

def expr (X Y : ℤ) (w : Form) := w.1*X + w.2.1*Y + w.2.2

def homDigit (p m : ℕ) (d A B a b : ℤ) (s u : ℕ) (w : Form) : ℕ :=
  let i := w.1
  let j := w.2.1
  let g := i*a+j*b+d*w.2.2
  if g ≠ 0 then cap p m g
  else if j = 0 then
    let c := cap p m i
    if c = 4 then 4 else 2*s ^^^ c ^^^ u
  else
    let k := if coef d A B a b i j 1 ≠ 0 then 1 else if coef d A B a b i j 2 ≠ 0 then 2 else 3
    let c := cap p m (coef d A B a b i j k)
    let e := cap p m (B*j^6*HD d b)
    if c = 4 ∨ e = 4 then 4
    else 2*((s*k)%2) ^^^ c ^^^ (if k%2 = 1 then u else 0) ^^^ e

def highDigit (p m : ℕ) (d A B a b : ℤ) (s u : ℕ) (w : Form) : ℕ :=
  let c := homDigit p m d A B a b s u w
  if c = 4 then 4 else c ^^^ (nonsq p d).toNat

lemma highCapMul {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {C T z : ℤ}
    (h : C ≡ T*z [ZMOD (p:ℤ)^m]) (hz : Int.gcd ((p:ℤ)^m) z = 1)
    (hc : cap p m T ≠ 4) : C ≠ 0 ∧ atom p C = cap p m T ^^^ atom p z := by
  let v := Int.gcdB ((p:ℤ)^m) z
  have hv : z*v ≡ 1 [ZMOD (p:ℤ)^m] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨Int.gcdA ((p:ℤ)^m) z, ?_⟩
    have g := Int.gcd_eq_gcd_ab ((p:ℤ)^m) z
    rw [hz, Int.natCast_one] at g
    exact sub_eq_of_eq_add g
  have he : C*v ≡ T [ZMOD (p:ℤ)^m] := by
    have e := h.mul_right v
    rw [mul_assoc] at e
    exact e.trans (by simpa only [mul_one] using hv.mul_left T)
  have h1 : cap p m 1 = 0 := cap_one hp hm
  obtain ⟨zv, azv⟩ := cap_sound hp hv (by omega)
  obtain ⟨cv, acv⟩ := cap_sound hp he hc
  have nC := left_ne_zero_of_mul cv
  have nv := right_ne_zero_of_mul zv
  rw [atom_mul hp (left_ne_zero_of_mul zv) nv, h1] at azv
  rw [atom_mul hp nC nv] at acv
  refine ⟨nC, ?_⟩
  rw [← acv, Nat.xor_assoc, Nat.xor_comm (atom p v), azv, Nat.xor_zero]

lemma highUnit {p : ℕ} [Fact p.Prime] (hp : 5 < p) {U : ℤ} (hu : ¬ (p:ℤ) ∣ U)
    {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=3) :
    atom p (U^k) = if k%2 = 1 then (nonsq p U).toNat else 0 := by
  have n : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
  rw [← atom_unit hp hu]
  rcases hk with rfl | rfl | rfl
  · rw [pow_one]; rfl
  · rw [pow_two, atom_mul hp n n, Nat.xor_self]; rfl
  · rw [pow_succ, atom_mul hp (pow_ne_zero _ n) n, pow_two, atom_mul hp n n,
      Nat.xor_self, Nat.zero_xor]
    rfl

lemma highCenter {p m r : ℕ} (hr : m ≤ r) {X a U : ℤ}
    (hx : X = a+(p:ℤ)^r*U) : X ≡ a [ZMOD (p:ℤ)^m] := by
  have zero : (p:ℤ)^r*U ≡ 0 [ZMOD (p:ℤ)^m] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) U)
  rw [hx]
  simpa only [add_zero] using zero.add_left a

lemma pickHigh {d A B a b i j : ℤ}
    (hc : B*HF d b = A*HF d a) :
    let k := if coef d A B a b i j 1 ≠ 0 then 1 else if coef d A B a b i j 2 ≠ 0 then 2 else 3
    (k=1 ∨ k=2 ∨ k=3) ∧ ∀ n : ℕ, n<k → coef d A B a b i j n = 0 := by
  have z : coef d A B a b i j 0 = 0 := by
    simp only [coef, taylor, pow_zero, mul_one, Nat.sub_zero]
    linear_combination -(j^7) * hc
  dsimp only
  split
  · refine ⟨Or.inl rfl, fun n h => ?_⟩
    rwa [show n=0 by omega]
  · rename_i h1
    split
    · refine ⟨Or.inr (.inl rfl), fun n h => ?_⟩
      rcases show n=0 ∨ n=1 by omega with rfl | rfl
      · exact z
      · exact not_not.mp h1
    · rename_i h2
      refine ⟨Or.inr (.inr rfl), fun n h => ?_⟩
      rcases show n=0 ∨ n=1 ∨ n=2 by omega with rfl | rfl | rfl
      · exact z
      · exact not_not.mp h1
      · exact not_not.mp h2



set_option maxHeartbeats 900000 in
lemma hom_sound {p m r : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m) (hr : m ≤ r)
    {d A B X Y a b U V : ℤ} (hx : X = a+(p:ℤ)^r*U) (hy : Y = b+(p:ℤ)^r*V)
    (hu : ¬ (p:ℤ) ∣ U) (eq : B*HF d Y = A*HF d X) (hc : B*HF d b = A*HF d a)
    (w : Form) (npos : w.1*X+w.2.1*Y+d*w.2.2 ≠ 0)
    (hk : homDigit p m d A B a b (r%2) (nonsq p U).toNat w ≠ 4) :
    atom p (w.1*X+w.2.1*Y+d*w.2.2) = homDigit p m d A B a b (r%2) (nonsq p U).toNat w := by
  have np : (p:ℤ) ≠ 0 := by omega
  by_cases hw : w.1*a+w.2.1*b+d*w.2.2 ≠ 0
  · simp only [homDigit, if_pos hw] at hk ⊢
    have hg : w.1*X+w.2.1*Y+d*w.2.2 ≡ w.1*a+w.2.1*b+d*w.2.2 [ZMOD (p:ℤ)^m] :=
      (((highCenter hr hx).mul_left w.1).add
        ((highCenter hr hy).mul_left w.2.1)).add_right (d*w.2.2)
    exact (cap_sound hp hg hk).2
  simp only [homDigit, if_neg hw] at hk ⊢
  have ez := not_not.mp hw
  by_cases hj : w.2.1 = 0
  · rw [if_pos hj] at hk ⊢
    have hn : cap p m w.1 ≠ 4 := fun h => hk (if_pos h)
    rw [if_neg hn]
    obtain ⟨ni, ai⟩ := cap_sound hp (Int.ModEq.refl w.1) hn
    have line : w.1*X+w.2.1*Y+d*w.2.2 = (p:ℤ)^r*w.1*U := by
      rw [hj] at ez ⊢
      rw [hx]
      linear_combination ez
    have un : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
    rw [line, atom_mul hp (mul_ne_zero (pow_ne_zero r np) ni) un,
      atom_mul hp (pow_ne_zero r np) ni, atom_pow hp, ai, atom_unit hp hu]
  rw [if_neg hj] at hk ⊢
  let i := w.1
  let j := w.2.1
  let k := if coef d A B a b i j 1 ≠ 0 then 1 else if coef d A B a b i j 2 ≠ 0 then 2 else 3
  obtain ⟨small, lower⟩ := pickHigh (i := i) (j := j) hc
  have hn : ¬ (cap p m (coef d A B a b i j k) = 4 ∨ cap p m (B*j^6*HD d b) = 4) :=
    fun h => hk (if_pos h)
  rw [if_neg hn]
  obtain ⟨C, D, hC, hD, e⟩ :=
    highResidual X Y d A B a b i j (d*w.2.2) U V p m r k hr hx hy eq ez small lower
  obtain ⟨nc, ac⟩ := highCapMul hp hm hC (highCoprime hp hu m k) (fun h => hn (.inl h))
  obtain ⟨nd, ad⟩ := cap_sound hp hD (fun h => hn (.inr h))
  have ed := congrArg (atom p) e
  rw [atom_mul hp npos nd, ad, atom_mul hp (pow_ne_zero _ np) nc,
    atom_pow hp, ac, highUnit hp hu small] at ed
  have rev := congrArg (fun z => z ^^^ cap p m (B*j^6*HD d b)) ed
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, ← Nat.xor_assoc,
    ← Nat.mod_mul_mod] at rev
  exact rev

lemma high_sound {p m r : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m) (hr : m ≤ r)
    {d A B X Y a b U V : ℤ} (hd : ¬ (p:ℤ) ∣ d) (hx : d*X = a+(p:ℤ)^r*U)
    (hy : d*Y = b+(p:ℤ)^r*V) (hu : ¬ (p:ℤ) ∣ U)
    (eq : B*F Y = A*F X) (hc : B*HF d b = A*HF d a) (w : Form)
    (npos : expr X Y w ≠ 0) (hk : highDigit p m d A B a b (r%2) (nonsq p U).toNat w ≠ 4) :
    atom p (expr X Y w) = highDigit p m d A B a b (r%2) (nonsq p U).toNat w := by
  have h : homDigit p m d A B a b (r%2) (nonsq p U).toNat w ≠ 4 :=
    fun e => hk (if_pos e)
  have nd : d ≠ 0 := fun e => hd (e.symm ▸ dvd_zero _)
  have line : w.1*(d*X)+w.2.1*(d*Y)+d*w.2.2 = expr X Y w * d := by
    unfold expr
    ring
  have nz : w.1*(d*X)+w.2.1*(d*Y)+d*w.2.2 ≠ 0 := by
    rw [line]
    exact mul_ne_zero npos nd
  have e := hom_sound hp hm hr hx hy hu (curve_scale eq d) hc w nz h
  rw [line, atom_mul hp npos nd, atom_unit hp hd] at e
  simp only [highDigit, if_neg h]
  rw [← e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end OMA.Exc

namespace OMA.Exc



def allDigits (n : ℕ) (g : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => r && g i) n

lemma allDigits_spec {n : ℕ} {g : ℕ → Bool} (h : allDigits n g = true)
    {i : ℕ} (hi : i < n) : g i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allDigits n g && g n) = true at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ h₂
    · exact ih h₁ (by omega)

def treeStep (p : ℕ) (P next : ℕ → ℤ → ℤ → Bool) (m : ℕ) (x y : ℤ) : Bool :=
  P m x y ||
    let q := (p:ℤ)^m
    let M := q * p
    allDigits p fun i =>
      let a := x + q*i
      let r := (4*F a) % M
      allDigits p fun j =>
        let b := y + q*j
        if F b % M = r then next (m+1) a b else true

/-- Refine a residue pair only when the local check has not already succeeded.
Discard precisely the next digits incompatible with the curve. -/
def Tree (p : ℕ) (P : ℕ → ℤ → ℤ → Bool) (fuel : ℕ) : ℕ → ℤ → ℤ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℤ → ℤ → Bool) P (fun _ next => treeStep p P next) fuel

lemma refine_digit {p : ℕ} [Fact p.Prime] {m : ℕ} {X x : ℤ}
    (h : X ≡ x [ZMOD (p:ℤ)^m]) :
    ∃ i : ℕ, i < p ∧ X ≡ x + (p:ℤ)^m * i [ZMOD (p:ℤ)^(m+1)] := by
  have hp : 0 < (p:ℤ) := by have := (Fact.out : p.Prime).pos; omega
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
  let i := (t % p).toNat
  have hi : (i:ℤ) = t % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  refine ⟨i, by have := Int.emod_lt_of_pos t hp; omega, ?_⟩
  have he : X = x + (p:ℤ)^m * t := by omega
  rw [he, hi, pow_succ]
  exact ((Int.mod_modEq t (p:ℤ)).symm.mul_left').add_left x

lemma tree_sound {p : ℕ} [Fact p.Prime] {P : ℕ → ℤ → ℤ → Bool} {fuel m : ℕ}
    {x y X Y : ℤ} (eq : F Y = 4*F X) (hx : X ≡ x [ZMOD (p:ℤ)^m])
    (hy : Y ≡ y [ZMOD (p:ℤ)^m]) (h : Tree p P fuel m x y = true) :
    ∃ k a b, m ≤ k ∧ X ≡ a [ZMOD (p:ℤ)^k] ∧ Y ≡ b [ZMOD (p:ℤ)^k] ∧ P k a b = true := by
  induction fuel generalizing m x y with
  | zero => exact ⟨m, x, y, le_rfl, hx, hy, h⟩
  | succ fuel ih =>
    change treeStep p P (Tree p P fuel) m x y = true at h
    unfold treeStep at h
    obtain h|h := Bool.or_eq_true_iff.mp h
    · exact ⟨m, x, y, le_rfl, hx, hy, h⟩
    obtain ⟨i, hi, hx'⟩ := refine_digit hx
    obtain ⟨j, hj, hy'⟩ := refine_digit hy
    let a := x + (p:ℤ)^m*i
    let b := y + (p:ℤ)^m*j
    have ha : F X ≡ F a [ZMOD (p:ℤ)^(m+1)] := by
      unfold F a
      gcongr
    have hb : F Y ≡ F b [ZMOD (p:ℤ)^(m+1)] := by
      unfold F b
      gcongr
    have hc : F b ≡ 4*F a [ZMOD (p:ℤ)^(m+1)] := by
      rw [eq] at hb
      exact hb.symm.trans (ha.mul_left 4)
    have hh := allDigits_spec (allDigits_spec h hi) hj
    change (if F b % ((p:ℤ)^m*p) = (4*F a) % ((p:ℤ)^m*p) then
      Tree p P fuel (m+1) a b else true) = true at hh
    rw [pow_succ] at hc
    rw [if_pos (show F b % ((p:ℤ)^m*p) = (4*F a) % ((p:ℤ)^m*p) from hc)] at hh
    obtain ⟨k,u,v,hk,hu,hv,hs⟩ := ih hx' hy' hh
    exact ⟨k,u,v,by omega,hu,hv,hs⟩

end OMA.Exc

namespace OMA.Exc

def resDepth (p m : ℕ) (z : ℤ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun n r => if z % (p:ℤ)^(n+1) = 0 then n+1 else r) m

def resDigit (p m : ℕ) (x y : ℤ) (w : Form) : ℕ :=
  let z := cap p m (expr x y w)
  if z ≠ 4 then z else
  let i := w.1
  let j := w.2.1
  let a := -i*x-w.2.2
  let D := j^6*HD 1 y
  if D % p = 0 then 4 else
  let q := 4*j^7*F x-HF j a
  let der := 4*j^7*HD 1 x+i*HD j a
  let k := m+resDepth p m der
  let c := cap p k q
  if c = 4 then 4 else c ^^^ (nonsq p D).toNat

lemma resDepth_spec (p m : ℕ) (z : ℤ) :
    resDepth p m z ≤ m ∧ (p:ℤ)^(resDepth p m z) ∣ z := by
  induction m with
  | zero => exact ⟨le_refl _, by change (p:ℤ)^0 ∣ z; rw [pow_zero]; exact one_dvd _⟩
  | succ m ih =>
    change (if z % (p:ℤ)^(m+1) = 0 then m+1 else resDepth p m z) ≤ m+1 ∧
      (p:ℤ)^(if z % (p:ℤ)^(m+1) = 0 then m+1 else resDepth p m z) ∣ z
    split
    · rename_i h
      exact ⟨le_refl _, Int.dvd_of_emod_eq_zero h⟩
    · exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩

lemma resCapZero {p m : ℕ} (hm : 1 ≤ m) {x : ℤ} (h : cap p m x = 4) :
    (p:ℤ) ∣ x := by
  obtain _|m := m
  · omega
  rw [cap_succ] at h
  by_cases hz : x % p = 0
  · exact Int.dvd_of_emod_eq_zero hz
  rw [if_neg hz] at h
  cases hn : nonsq p x <;> simp [hn] at h

lemma resSec {N d x X : ℤ} (hx : X ≡ x [ZMOD N]) :
    sec d X x ≡ HD d x [ZMOD N] := by
  simpa only [one_pow, one_mul] using
    sec_mod d 1 x X x N (by rw [one_mul]; exact hx) (by rw [one_mul])

lemma resQ {p m : ℕ} {X x : ℤ} (hx : X ≡ x [ZMOD (p:ℤ)^m])
    (i j t : ℤ) :
    4*j^7*F X-HF j (-i*X-t) ≡ 4*j^7*F x-HF j (-i*x-t)
      [ZMOD (p:ℤ)^(m+resDepth p m (4*j^7*HD 1 x+i*HD j (-i*x-t)))] := by
  let L := 4*j^7*sec 1 X x+i*sec j (-i*X-t) (-i*x-t)
  let d := 4*j^7*HD 1 x+i*HD j (-i*x-t)
  have hd : L ≡ d [ZMOD (p:ℤ)^m] :=
    ((resSec (d:=1) hx).mul_left (4*j^7)).add
      ((resSec (d:=j) ((hx.mul_left (-i)).sub_right t)).mul_left i)
  obtain ⟨hl, hz⟩ := resDepth_spec p m d
  have dv : (p:ℤ)^(resDepth p m d) ∣ L :=
    Int.modEq_zero_iff_dvd.mp ((hd.of_dvd (pow_dvd_pow _ hl)).trans
      (Int.modEq_zero_iff_dvd.mpr hz))
  have one : (X-x)*sec 1 X x = F X - F x := by
    unfold sec F
    ring
  have e : (4*j^7*F X-HF j (-i*X-t))-(4*j^7*F x-HF j (-i*x-t)) = (X-x)*L := by
    unfold L
    linear_combination -(4*j^7)*one + HF_sec j (-i*X-t) (-i*x-t)
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, e, pow_add]
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp hx.symm) dv

lemma resEq (X Y i j t : ℤ) (eq : F Y = 4*F X) :
    (i*X+j*Y+t)*sec j (j*Y) (-i*X-t) = 4*j^7*F X-HF j (-i*X-t) := by
  have scale : HF j (j*Y) = j^7*F Y := by
    unfold F HF
    ring
  rw [show i*X+j*Y+t = j*Y-(-i*X-t) by ring, HF_sec, scale, eq]
  ring

set_option maxHeartbeats 600000 in
lemma res_sound {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {X Y x y : ℤ} (hx : X ≡ x [ZMOD (p:ℤ)^m]) (hy : Y ≡ y [ZMOD (p:ℤ)^m])
    (eq : F Y = 4*F X) (w : Form) (npos : expr X Y w ≠ 0)
    (hk : resDigit p m x y w ≠ 4) :
    atom p (expr X Y w) = resDigit p m x y w := by
  by_cases hz : cap p m (expr x y w) ≠ 4
  · simp only [resDigit, if_pos hz]
    exact (cap_sound hp (((hx.mul_left w.1).add (hy.mul_left w.2.1)).add_right w.2.2) hz).2
  simp only [resDigit, if_neg hz] at hk ⊢
  let i := w.1
  let j := w.2.1
  let t := w.2.2
  let D := j^6*HD 1 y
  let q := 4*j^7*F x-HF j (-i*x-t)
  let k := m+resDepth p m (4*j^7*HD 1 x+i*HD j (-i*x-t))
  have hD : D % p ≠ 0 := fun h => hk (if_pos h)
  rw [if_neg hD] at hk ⊢
  have hq : cap p k q ≠ 4 := fun h => hk (if_pos h)
  rw [if_neg hq]
  have ha : -i*x-t ≡ j*y [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd, show j*y-(-i*x-t) = expr x y w by
      unfold i j t expr
      ring]
    exact resCapZero hm (not_not.mp hz)
  have hpm : (p:ℤ) ∣ (p:ℤ)^m := by simpa only [pow_one] using pow_dvd_pow (p:ℤ) hm
  let S := sec j (j*Y) (-i*X-t)
  have hs : S ≡ D [ZMOD (p:ℤ)] := by
    have h := sec_mod 1 j y (j*Y) (-i*X-t) p ((hy.of_dvd hpm).mul_left j)
      ((((hx.of_dvd hpm).mul_left (-i)).sub_right t).trans ha)
    rw [mul_one] at h
    exact h
  have hu : ¬ (p:ℤ) ∣ S := by
    intro h
    exact hD (Int.emod_eq_zero_of_dvd
      (Int.modEq_zero_iff_dvd.mp (hs.symm.trans (Int.modEq_zero_iff_dvd.mpr h))))
  have sn : S ≠ 0 := fun e => hu (e.symm ▸ dvd_zero _)
  have e : expr X Y w*S = 4*j^7*F X-HF j (-i*X-t) := resEq X Y i j t eq
  have hg : expr X Y w*S ≡ q [ZMOD (p:ℤ)^k] := by
    rw [e]
    exact resQ hx i j t
  have ev := (cap_sound hp hg hq).2
  rw [atom_mul hp npos sn, atom_unit hp hu, atom_nsq_mod hs] at ev
  rw [← ev, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

end OMA.Exc

namespace OMA.Exc
open Finset

def forms : List Form :=
  [(0,0,2), (0,0,3), (0,0,5), (0,0,7), (1,0,0), (0,1,0),
   (1,0,-1), (1,0,1), (0,1,-1), (0,1,1), (-1,1,0), (1,1,0),
   (1,0,-2), (1,0,2), (0,1,-2), (0,1,2), (-1,1,-1), (-1,1,1),
   (1,1,-1), (1,1,1), (1,0,-3), (1,0,3), (0,1,-3), (-1,1,-2),
   (-1,1,2), (1,1,-2), (1,1,2), (2,1,0), (4,-1,0), (2,1,-1),
   (2,1,1), (-1,2,-1), (-1,2,1), (2,-1,1), (2,-1,-1), (1,1,-3),
   (1,1,3), (-1,1,-3), (2,1,-3), (2,1,3), (-1,2,-3), (-1,2,3),
   (2,-1,3), (4,-1,9), (4,-1,-9), (-1,2,0), (2,-1,2), (2,-1,-2)]
def axis (i : ℕ) := forms.getD i (0,0,1)
def actual (p X Y i : ℕ) := atom p (expr X Y (axis i))

def vals (X Y : ℕ) : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]

lemma getMapped {K : Type} (g : ℕ → K) (l : List ℕ) (i : ℕ) :
    (l.map g).getD i (g 1) = g (l.getD i 1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma line_value {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
    ((vals X Y).getD i 1 : ℤ) = expr X Y (axis i) := by
  let g := fun l : ℤ × ℤ × ℤ => l.1*X + l.2.1*Y + l.2.2
  have ht : (vals X Y).map (fun a : ℕ => (a : ℤ)) = forms.map g := by
    simp (disch := omega) only [vals, forms, g, List.map_cons, List.map_nil,
      Nat.cast_add, Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    simp only [List.cons.injEq]
    repeat' first | constructor | ring
  change ((vals X Y).getD i 1 : ℤ) = g (forms.getD i (0,0,1))
  rw [← getMapped (fun a : ℕ => (a : ℤ)) (vals X Y) i, ht]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases forms[i]? <;> simp [g]

lemma positive_vals {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
    0 < (vals X Y).getD i 1 := by
  have h : ∀ x ∈ vals X Y, 0 < x := by
    simp only [vals, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' first | apply And.intro | omega
  rw [List.getD_eq_getElem?_getD]
  by_cases b : i < (vals X Y).length
  · rw [List.getElem?_eq_getElem b]
    exact h _ (List.getElem_mem _)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.one_pos

lemma convert_form {X Y p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (i : ℕ) :
    ∃ k a : ℕ, (vals X Y).getD i 1 = p^k*a ∧ ¬p∣a ∧
      actual p X Y i = tag p k a := by
  let l := (vals X Y).getD i 1
  have pos : 0 < (l:ℤ) := by exact_mod_cast positive_vals gap le i
  obtain ⟨k,a,e,u,h⟩ := decomp hp pos.ne'
  have na : 0 ≤ a := by
    by_contra! ha
    have neg := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Int.natCast_nonneg p) k) ha.le
    exact pos.not_ge (e.trans_le neg)
  have he := Int.toNat_of_nonneg na
  refine ⟨k,a.toNat,?_,?_,?_⟩
  · have aux : (l:ℤ)=(p:ℤ)^k*(a.toNat:ℤ) := by rw [he];exact e
    exact_mod_cast aux
  · intro dv
    apply u
    rw [← he]
    exact_mod_cast dv
  · unfold actual
    rw [← line_value gap le,he]
    exact h

lemma intCurve {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9))) :
    F Y = 4*F X := by
  have u : 9 ≤ X^2 := by nlinarith [show 11≤X by omega]
  have v : 9 ≤ Y^2 := by nlinarith [show 11≤Y by omega]
  have hh := congrArg (fun t : ℕ => (t:ℤ)) eq
  simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hh
  exact hh


def Out (X Y p : ℕ) : Prop :=
  ∃ (r : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ) (w : ℤ), 0 < r ∧ w.gcd p=1 ∧
    (∀ i<48, ∃ a : ℕ, (vals X Y).getD i 1=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) ∧
    ∀ t ∈ ([maskA, maskB] : List ℕ), ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p = z^2%p


lemma actual_lt (p X Y i : ℕ) : actual p X Y i < 4 := by
  unfold actual atom tag
  cases nonsq p _ <;> simp <;> omega

lemma outputGood {X Y p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (g : Good p (actual p X Y)) : Out X Y p := by
  choose I A h using convert_form hp gap le
  let B := fun i => (A i : ℤ)
  have hu (i : ℕ) (_ : i < 48) : ¬(p:ℤ)∣B i := by unfold B; exact_mod_cast (h i).2.1
  let v := word (fun i => actual p X Y i / 2 == 1)
  let u := word (fun i => actual p X Y i % 2 == 1)
  have hv (i : ℕ) (hi : i<48) : v.testBit i = (I i % 2 == 1) := by
    unfold v
    rw [word_bit _ _ hi, (h i).2.2]
    unfold tag
    cases nonsq p _ <;> simp
    omega
  have hn (i : ℕ) (hi : i<48) : u.testBit i = nonsq p (B i) := by
    unfold u B
    rw [word_bit _ _ hi, (h i).2.2]
    unfold tag
    cases nonsq p _ <;> simp
  refine ⟨1,I,B,1,by decide,by simp,?_,?_⟩
  · intro i _
    refine ⟨A i,?_,(h i).2.1,?_⟩
    · rw [one_mul]
      exact (h i).1
    · simp [B]
  · intro t ht
    apply signSound hp I B t v u hu hv hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl
    · exact g.1
    · exact g.2

end OMA.Exc

namespace OMA.Exc

def prof (p : ℕ) (f : Form → ℕ) := passes p (forms.map f)

lemma prof_sound {p X Y : ℕ} {f : Form → ℕ}
    (h : ∀ i < 48, f (axis i) ≠ 4 → actual p X Y i = f (axis i))
    (v : prof p f = true) : Good p (actual p X Y) := by
  refine passes_sound (fun i _ => actual_lt p X Y i) ?_ v
  intro i hi
  have hl : i < forms.length := hi
  have el : i < (forms.map f).length := by rwa [List.length_map]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem el,List.getElem_map]
  simpa only [axis,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
    using h i hi

structure Aim where
  a : ℤ
  b : ℤ
  d : ℤ
  rev : Bool
  depth : ℕ

def flipF (r : Bool) (w : Form) : Form := if r then (w.2.1,w.1,w.2.2) else w

def testHigh (p m : ℕ) (x y d A B a b : ℤ) (r : Bool) : Bool :=
  decide (0<d ∧ a<d*11 ∧ ¬(p:ℤ) ∣ d ∧ B*HF d b = A*HF d a ∧ ¬ (p:ℤ) ∣ B*HD d b ∧
    (d*x) % (p:ℤ)^m = a % (p:ℤ)^m ∧ (d*y) % (p:ℤ)^m = b % (p:ℤ)^m) &&
    allDigits 2 (fun s => allDigits 2 fun u =>
      prof p (fun w => highDigit p m d A B a b s u (flipF r w)))

def tryAim (p m : ℕ) (x y : ℤ) (t : Aim) : Bool :=
  decide (t.depth ≤ m) &&
    if t.rev then testHigh p m y x t.d 1 4 t.b t.a true
    else testHigh p m x y t.d 4 1 t.a t.b false

lemma testHigh_sound {p m X Y : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    {x y d A B a b V W : ℤ} {r : Bool}
    (lo : 11 ≤ V) (eq : B*F W = A*F V)
    (hx : V ≡ x [ZMOD (p:ℤ)^m]) (hy : W ≡ y [ZMOD (p:ℤ)^m])
    (el : ∀ w, expr V W (flipF r w) = expr X Y w)
    (pos : ∀ i < 48, expr X Y (axis i) ≠ 0)
    (h : testHigh p m x y d A B a b r = true) : Good p (actual p X Y) := by
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,ha,nd,ce,der,h1,h2⟩ := of_decide_eq_true hc
  have hv : d*V ≠ a := (ha.trans_le (mul_le_mul_of_nonneg_left lo hd.le)).ne'
  have hx' : d*V ≡ a [ZMOD (p:ℤ)^m] := (hx.mul_left d).trans h1
  have hy' : d*W ≡ b [ZMOD (p:ℤ)^m] := (hy.mul_left d).trans h2
  obtain ⟨k,U,T,hr,hu,ht,nu⟩ := high_extract hp hm hx' hy' hv eq ce der
  have hc := allDigits_spec (allDigits_spec hh (Nat.mod_lt k (by decide : 0<2)))
    (show (nonsq p U).toNat < 2 by cases nonsq p U <;> decide)
  refine prof_sound ?_ hc
  intro i hi hne
  unfold actual
  rw [← el]
  exact high_sound hp hm hr nd hu ht nu eq ce _ (by rw [el]; exact pos i hi) hne

def localTest (p : ℕ) (ts : List Aim) (m : ℕ) (x y : ℤ) : Bool :=
  ts.any (tryAim p m x y) ||
    ((m > 1 || ts.isEmpty) && prof p (resDigit p m x y))

lemma test_sound {p X Y m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 1 ≤ m)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (eq : F Y = 4*F X)
    {x y : ℤ} {ts : List Aim}
    (hx : (X:ℤ) ≡ x [ZMOD (p:ℤ)^m]) (hy : (Y:ℤ) ≡ y [ZMOD (p:ℤ)^m])
    (h : localTest p ts m x y = true) : Out X Y p := by
  have pos (i : ℕ) (_ : i < 48) : expr X Y (axis i) ≠ 0 := by
    rw [← line_value gap le]
    exact_mod_cast (positive_vals gap le i).ne'
  apply outputGood hp gap le
  rcases Bool.or_eq_true_iff.mp h with ha | hb
  · obtain ⟨t,_,ht⟩ := List.any_eq_true.mp ha
    have h1 := (Bool.and_eq_true_iff.mp ht).2
    split at h1
    · exact testHigh_sound hp hm (by omega) (by rw [one_mul,eq]) hy hx
        (fun w => by simp only [flipF,if_true,expr];ring) pos h1
    · exact testHigh_sound hp hm (by omega) (by rw [one_mul,eq]) hx hy
        (fun _ => rfl) pos h1
  · refine prof_sound ?_ (Bool.and_eq_true_iff.mp hb).2
    intro i hi hk
    exact res_sound hp hm hx hy eq _ (pos i hi) hk

def job (p : ℕ) (x y : ℤ) (ts : List Aim) (fuel : ℕ) :=
  Tree p (localTest p ts) fuel 1 x y

lemma job_sound {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (eq : F Y = 4*F X)
    {x y : ℤ} {ts : List Aim} {fuel : ℕ}
    (hx : (X:ℤ) ≡ x [ZMOD (p:ℤ)]) (hy : (Y:ℤ) ≡ y [ZMOD (p:ℤ)])
    (h : job p x y ts fuel = true) : Out X Y p := by
  rw [← pow_one (p:ℤ)] at hx hy
  obtain ⟨m,a,b,hm,h1,h2,h3⟩ := tree_sound eq hx hy h
  exact test_sound hp hm gap le eq h1 h2 h3

end OMA.Exc

namespace OMA.Exc

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_0 : job 7 0 0 [⟨0,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_1 : job 7 0 1 [⟨0,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_2 : job 7 0 2 [⟨0,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_3 : job 7 0 3 [⟨0,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_4 : job 7 0 4 [⟨0,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_5 : job 7 0 5 [⟨0,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_0_6 : job 7 0 6 [⟨0,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_0 : job 7 1 0 [⟨1,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_1 : job 7 1 1 [⟨1,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_2 : job 7 1 2 [⟨1,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_3 : job 7 1 3 [⟨1,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_4 : job 7 1 4 [⟨1,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_5 : job 7 1 5 [⟨1,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_1_6 : job 7 1 6 [⟨1,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_0 : job 7 2 0 [⟨2,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_1 : job 7 2 1 [⟨2,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_2 : job 7 2 2 [⟨2,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_3 : job 7 2 3 [⟨2,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_4 : job 7 2 4 [⟨2,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_5 : job 7 2 5 [⟨2,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_2_6 : job 7 2 6 [⟨2,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_0 : job 7 3 0 [⟨3,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_1 : job 7 3 1 [⟨3,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_2 : job 7 3 2 [⟨3,2,1,false,3⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_3 : job 7 3 3 [⟨3,3,1,false,3⟩,⟨8,-13,5,false,4⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_4 : job 7 3 4 [⟨3,-3,1,false,2⟩,⟨16,19,3,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_5 : job 7 3 5 [⟨3,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_3_6 : job 7 3 6 [⟨3,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_0 : job 7 4 0 [⟨-3,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_1 : job 7 4 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_2 : job 7 4 2 [⟨-3,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_3 : job 7 4 3 [⟨-3,3,1,false,2⟩,⟨-16,-19,3,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_4 : job 7 4 4 [⟨-3,-3,1,false,3⟩,⟨-8,13,5,false,4⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_5 : job 7 4 5 [⟨-3,-2,1,false,3⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_4_6 : job 7 4 6 [⟨-3,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_0 : job 7 5 0 [⟨-2,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_1 : job 7 5 1 [⟨-2,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_2 : job 7 5 2 [⟨-2,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_3 : job 7 5 3 [⟨-2,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_4 : job 7 5 4 [⟨-2,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_5 : job 7 5 5 [⟨-2,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_5_6 : job 7 5 6 [⟨-2,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_0 : job 7 6 0 [⟨-1,0,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_1 : job 7 6 1 [⟨-1,1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_2 : job 7 6 2 [⟨-1,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_3 : job 7 6 3 [⟨-1,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_4 : job 7 6 4 [⟨-1,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_5 : job 7 6 5 [⟨-1,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_7_6_6 : job 7 6 6 [⟨-1,-1,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_0_2 : job 11 0 2 [⟨0,2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_0_3 : job 11 0 3 [⟨0,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_0_9 : job 11 0 9 [⟨0,-2,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_1_0 : job 11 1 0 [⟨1,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_1_2 : job 11 1 2 [⟨1,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_1_3 : job 11 1 3 [⟨1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_2_1 : job 11 2 1 [⟨2,1,1,false,1⟩,⟨-16,-19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_2_8 : job 11 2 8 [⟨2,-3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_1 : job 11 3 1 [⟨3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_2 : job 11 3 2 [⟨3,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_8 : job 11 3 8 [⟨3,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_9 : job 11 3 9 [⟨3,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_3_10 : job 11 3 10 [⟨3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_5_7 : job 11 5 7 [⟨-8,13,5,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_6_4 : job 11 6 4 [⟨8,-13,5,true,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_1 : job 11 8 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_3 : job 11 8 3 [⟨-3,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_9 : job 11 8 9 [⟨-3,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_8_10 : job 11 8 10 [⟨-3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_9_1 : job 11 9 1 [⟨-2,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_9_3 : job 11 9 3 [⟨-2,3,1,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_9_10 : job 11 9 10 [⟨-2,-1,1,false,1⟩,⟨16,19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_10_0 : job 11 10 0 [⟨-1,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_10_8 : job 11 10 8 [⟨-1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11_10_9 : job 11 10 9 [⟨-1,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_1_0 : job 13 1 0 [⟨1,0,1,false,2⟩,⟨-8,13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_1_2 : job 13 1 2 [⟨1,2,1,false,1⟩,⟨16,19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_1_3 : job 13 1 3 [⟨1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_3_12 : job 13 3 12 [⟨3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_10_1 : job 13 10 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_0 : job 13 12 0 [⟨-1,0,1,false,2⟩,⟨8,-13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_2 : job 13 12 2 [⟨-1,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_10 : job 13 12 10 [⟨-1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_13_12_11 : job 13 12 11 [⟨-1,-2,1,false,1⟩,⟨-16,-19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_1_14 : job 17 1 14 [⟨1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_2_0 : job 17 2 0 [⟨2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_3_1 : job 17 3 1 [⟨3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_5_11 : job 17 5 11 [⟨8,-13,5,true,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_6_5 : job 17 6 5 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_11_12 : job 17 11 12 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_12_6 : job 17 12 6 [⟨-8,13,5,true,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_14_16 : job 17 14 16 [⟨-3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_15_0 : job 17 15 0 [⟨-2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_17_16_3 : job 17 16 3 [⟨-1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_1_0 : job 19 1 0 [⟨1,0,1,false,1⟩,⟨-16,-19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_1_16 : job 19 1 16 [⟨1,-3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_2_17 : job 19 2 17 [⟨2,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_3_2 : job 19 3 2 [⟨3,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_6_14 : job 19 6 14 [⟨-8,13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_13_5 : job 19 13 5 [⟨8,-13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_16_17 : job 19 16 17 [⟨-3,-2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_17_2 : job 19 17 2 [⟨-2,2,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_18_0 : job 19 18 0 [⟨-1,0,1,false,1⟩,⟨16,19,3,false,2⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_19_18_3 : job 19 18 3 [⟨-1,3,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_3_0 : job 23 3 0 [⟨3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_3_21 : job 23 3 21 [⟨3,-2,1,false,2⟩,⟨-8,13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_20_0 : job 23 20 0 [⟨-3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_23_20_2 : job 23 20 2 [⟨-3,2,1,false,2⟩,⟨8,-13,5,false,2⟩] 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_10_20 : job 29 10 20 [⟨-8,13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_14_13 : job 29 14 13 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_15_16 : job 29 15 16 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_29_19_9 : job 29 19 9 [⟨8,-13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_5_4 : job 31 5 4 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_14_16 : job 31 14 16 [⟨8,-13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_17_15 : job 31 17 15 [⟨-8,13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_31_26_27 : job 31 26 27 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_37_2_0 : job 37 2 0 [⟨2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_37_35_0 : job 37 35 0 [⟨-2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_41_19_20 : job 41 19 20 [⟨16,19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_41_22_21 : job 41 22 21 [⟨-16,-19,3,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_43_2_0 : job 43 2 0 [⟨2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_43_41_0 : job 43 41 0 [⟨-2,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_3_1 : job 59 3 1 [⟨3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_22_38 : job 59 22 38 [⟨-8,13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_37_21 : job 59 37 21 [⟨8,-13,5,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_59_56_58 : job 59 56 58 [⟨-3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_61_3_60 : job 61 3 60 [⟨3,-1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_61_58_1 : job 61 58 1 [⟨-3,1,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_79_3_0 : job 79 3 0 [⟨3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_79_76_0 : job 79 76 0 [⟨-3,0,1,false,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_137_29_107 : job 137 29 107 [⟨8,-13,5,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_137_108_30 : job 137 108 30 [⟨-8,13,5,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_263_93_94 : job 263 93 94 [⟨16,19,3,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_263_170_169 : job 263 170 169 [⟨-16,-19,3,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11953_3979_3978 : job 11953 3979 3978 [⟨-16,-19,3,true,1⟩] 0 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma job_11953_7974_7975 : job 11953 7974 7975 [⟨16,19,3,true,1⟩] 0 = true := by decide +kernel

end OMA.Exc

namespace OMA.Exc
open Finset

def Witness (X Y p : ℕ) : Prop :=
  ∃ (R:ℕ) (s C:ℤ) (I:ℕ→ℕ) (U:ℕ→ℤ),
    let Z:=s*(Y:ℤ)
    let T:=s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ))
    0<R∧p∣R∧¬ (p:ℤ)∣s∧(p:ℤ)∣Z-C∧¬ (p:ℤ)∣(7*C^6-70*s^2*C^4+147*s^4*C^2-36*s^6)∧
    (R:ℤ)^4∣C*(C^2-s^2)*(C^2-4*s^2)*(C^2-9*s^2)-T∧
    (∀ i<48, I i<4∧¬ (p:ℤ)∣U i∧
      ∃ A b:ℤ, s*((vals X Y).getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b∧A≡s*U i [ZMOD (p:ℤ)])∧
    ∀ t∈([maskA,maskB]:List ℕ), ∃ z:ℤ, z.gcd p=1∧
    (∏ i∈range 48, ∏ j∈range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      z^2%p

private def input (X : ℕ) : ℤ := 4 * ((X*(X^2-1)*(X^2-4)*(X^2-9) : ℕ) : ℤ)

private lemma input_eq {X : ℕ} (lo : 11 ≤ X) :
    input X = 4 * ((X:ℤ)*((X:ℤ)^2-1)*((X:ℤ)^2-4)*((X:ℤ)^2-9)) := by
  have h : 9 ≤ X^2 := by nlinarith
  simp (disch := omega) only [input, Nat.cast_mul, Nat.cast_sub, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]

private lemma notDvd {p : ℕ} {v : ℤ} (h : (v : ZMod p) ≠ 0) : ¬ (p:ℤ) ∣ v :=
  fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr e)

def jet (c0 c1 c2 c3 r : ℤ) := c0+c1*r+c2*r^2+c3*r^3

private def jetD1 (s t : ℤ) := 7*t^6-70*s^2*t^4+147*s^4*t^2-36*s^6
private def jetD2 (s t : ℤ) := 21*t^5-140*s^2*t^3+147*s^4*t
private def jetD3 (s t : ℤ) := 35*t^4-140*s^2*t^2+49*s^4

def jetsOK (a d h c0 c1 c2 c3 : ℤ) : Bool :=
  decide (HF (d*h) c0 = 4*h^7*HF d a ∧
    c1*jetD1 (d*h) c0 = 4*h^7*jetD1 d a ∧
    c2*jetD1 (d*h) c0+c1^2*jetD2 (d*h) c0 = 4*h^7*jetD2 d a ∧
    c3*jetD1 (d*h) c0+2*c1*c2*jetD2 (d*h) c0+c1^3*jetD3 (d*h) c0 =
      4*h^7*jetD3 d a)

-- Keep the increment v independent until the fourth-order remainder is removed.
private lemma jetTaylor (s t v r : ℤ) :
    ∃ q : ℤ, HF s (t+r*v) = HF s t + v*jetD1 s t*r + v^2*jetD2 s t*r^2 +
      v^3*jetD3 s t*r^3 + r^4*q := by
  refine ⟨v^4*(35*t^3-70*s^2*t+(21*t^2-14*s^2)*(r*v)+7*t*(r*v)^2+(r*v)^3), ?_⟩
  unfold HF jetD1 jetD2 jetD3
  ring

private lemma jetCompose (s c0 c1 c2 c3 r : ℤ) :
    ∃ q : ℤ, HF s (jet c0 c1 c2 c3 r) =
      jet (HF s c0) (c1*jetD1 s c0)
        (c2*jetD1 s c0+c1^2*jetD2 s c0)
        (c3*jetD1 s c0+2*c1*c2*jetD2 s c0+c1^3*jetD3 s c0) r + r^4*q := by
  let v := c1+c2*r+c3*r^2
  obtain ⟨q,hq⟩ := jetTaylor s c0 v r
  refine ⟨q + jetD2 s c0*(2*c1*c3+c2^2+2*c2*c3*r+c3^2*r^2) +
    jetD3 s c0*(c2+c3*r)*(v^2+v*c1+c1^2), ?_⟩
  rw [show jet c0 c1 c2 c3 r = c0+r*v by unfold jet v; ring, hq]
  unfold jet v
  ring

lemma jetsLift (a d h c0 c1 c2 c3 X r : ℤ) (hr : d*X=a+r)
    (ok : jetsOK a d h c0 c1 c2 c3 = true) :
    r^4 ∣ HF (d*h) (jet c0 c1 c2 c3 r) -
      (d*h)^7 * (4*(X*(X^2-1)*(X^2-4)*(X^2-9))) := by
  unfold jetsOK at ok
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true ok
  obtain ⟨u,hu⟩ := jetCompose (d*h) c0 c1 c2 c3 r
  obtain ⟨v,hv⟩ := jetTaylor d a 1 r
  simp only [mul_one, one_pow, one_mul] at hv
  have hs : (d*h)^7 * (4*(X*(X^2-1)*(X^2-4)*(X^2-9))) = 4*h^7*HF d (a+r) := by
    rw [← hr]
    unfold HF
    ring
  rw [hu, h0, h1, h2, h3, hs, hv]
  refine ⟨u-4*h^7*v, ?_⟩
  unfold jet
  ring

def maskZ (t : ℕ) (I : ℕ → ℕ) (A : ℕ → ℤ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 1 (fun i r =>
    r * Nat.rec (motive := fun _ => ℤ) 1 (fun j q =>
      if t.testBit (i*(i+1)/2+j) then
        q * ((-1)^(I i*I j)*A i^(I j)*A j^(I i))
      else q) (i+1)) 48

private lemma maskFold (n : ℕ) (f : ℕ → ℤ) :
    Nat.rec (motive := fun _ => ℤ) 1 (fun i r => r * f i) n =
      ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ← ih]

private lemma maskFoldIf (n : ℕ) (b : ℕ → Bool) (f : ℕ → ℤ) :
    Nat.rec (motive := fun _ => ℤ) 1 (fun j q => if b j then q * f j else q) n =
      ∏ j ∈ range n, if b j then f j else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    cases h : b n <;> simp [h]

private lemma maskZ_eq (t : ℕ) (I : ℕ → ℕ) (A : ℕ → ℤ) :
    maskZ t I A =
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*A i^(I j)*A j^(I i) else (1:ℤ)) := by
  unfold maskZ
  rw [maskFold]
  refine prod_congr rfl fun i _ => ?_
  exact maskFoldIf (i+1) (fun j => t.testBit (i*(i+1)/2+j))
    (fun j => (-1)^(I i*I j)*A i^(I j)*A j^(I i))

private def SqScale (p : ℕ) (a b : ℤ) : Prop :=
  (b : ZMod p) ≠ 0 ∧ ∃ q : ZMod p, q ≠ 0 ∧ (a : ZMod p) = q^2 * (b : ZMod p)

private lemma SqScale.self {p : ℕ} [Fact p.Prime] {a : ℤ}
    (h : (a : ZMod p) ≠ 0) : SqScale p a a :=
  ⟨h, 1, one_ne_zero, by simp⟩

private lemma SqScale.mul {p : ℕ} [Fact p.Prime] {a b c d : ℤ}
    (h : SqScale p a b) (k : SqScale p c d) : SqScale p (a*c) (b*d) := by
  obtain ⟨hb, q, hq, eq⟩ := h
  obtain ⟨hd, r, hr, er⟩ := k
  refine ⟨?_, q*r, mul_ne_zero hq hr, ?_⟩
  · rw [Int.cast_mul]
    exact mul_ne_zero hb hd
  · rw [Int.cast_mul, Int.cast_mul, eq, er, mul_pow]
    ac_rfl

private lemma SqScale.pow {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : SqScale p a b) (n : ℕ) : SqScale p (a^n) (b^n) := by
  obtain ⟨hb, q, hq, eq⟩ := h
  refine ⟨?_, q^n, pow_ne_zero _ hq, ?_⟩
  · rw [Int.cast_pow]
    exact pow_ne_zero _ hb
  · rw [Int.cast_pow, Int.cast_pow, eq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]

private lemma SqScale.prod {p : ℕ} [Fact p.Prime] (n : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i < n, SqScale p (f i) (g i)) :
    SqScale p (∏ i ∈ range n, f i) (∏ i ∈ range n, g i) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty, prod_empty]
    exact SqScale.self (by simp)
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).mul (h n (Nat.lt_succ_self n))

lemma maskMany {p : ℕ} [Fact p.Prime] (t : ℕ) (I : ℕ → ℕ) (A U : ℕ → ℤ)
    (v w : ℤ) (hv : ¬ (p:ℤ) ∣ v) (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i)
    (ha : ∀ i < 48, A i ≡ v^2 * U i [ZMOD (p:ℤ)]) (hw : maskZ t I A = w^2) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = z^2 % p := by
  have hscale (i : ℕ) (hi : i < 48) : SqScale p (A i) (U i) := by
    refine ⟨fun h => hu i hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h),
      (v : ZMod p), fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h), ?_⟩
    have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (ha i hi)
    rw [Int.cast_mul, Int.cast_pow] at e
    exact e
  have hs : SqScale p (maskZ t I A) (maskZ t I U) := by
    rw [maskZ_eq, maskZ_eq]
    refine SqScale.prod _ _ _ fun i hi => SqScale.prod _ _ _ fun j hj => ?_
    split
    · have hn : SqScale p (-1) (-1) := SqScale.self (by simp)
      exact ((hn.pow _).mul ((hscale i hi).pow _)).mul
        ((hscale j (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi)).pow _)
    · exact SqScale.self (by simp)
  obtain ⟨hne, q, hq, e⟩ := hs
  rw [hw, Int.cast_pow] at e
  let r := (w : ZMod p) / q
  have hr : r^2 = (maskZ t I U : ZMod p) := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ hq), e, mul_comm]
  have rn : r ≠ 0 := by
    intro h
    exact hne (by rw [← hr, h, sq, zero_mul])
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · rw [← maskZ_eq]
    apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

structure Pt where
  a : ℤ
  b : ℤ
  d : ℤ
  h : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  sc : ℕ

private def coeff (g : Pt) (i : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let l := forms.getD i (0,0,1)
  (g.h*(l.1*g.a + l.2.2*g.d) + l.2.1*(g.h*g.b), g.h*l.1+l.2.1*g.c1, l.2.1*g.c2, l.2.1*g.c3)

private def ord4 (q : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  if q.1 = 0 then if q.2.1 = 0 then if q.2.2.1 = 0 then 3 else 2 else 1 else 0

private def top4 (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  if q.1 = 0 then if q.2.1 = 0 then if q.2.2.1 = 0 then q.2.2.2 else q.2.2.1 else q.2.1 else q.1

private def ind (g : Pt) (i : ℕ) := ord4 (coeff g i)
private def lead (g : Pt) (i : ℕ) := top4 (coeff g i)

private def good (g : Pt) (z : ℤ) := g.sc^61 % z.natAbs = 0

def valid (g : Pt) : Prop :=
  0 < g.d ∧ g.a < g.d*11 ∧ g.d*g.h = g.v^2 ∧
  jetsOK g.a g.d g.h (g.h*g.b) g.c1 g.c2 g.c3 = true ∧
  good g g.v ∧ good g (HD (g.d*g.h) (g.h*g.b)) ∧
  (List.range 48).all (fun i => g.sc^61 % (lead g i).natAbs == 0) = true ∧
  maskZ maskA (ind g) (lead g) = g.w^2 ∧ maskZ maskB (ind g) (lead g) = g.z^2

private lemma good_ne {p : ℕ} [Fact p.Prime] {g : Pt}
    (ok : (g.sc : ZMod p) ≠ 0) {z : ℤ} (hz : good g z) : (z : ZMod p) ≠ 0 := by
  intro e
  have h : (p:ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have h' : p ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  have hv := (ZMod.natCast_eq_zero_iff _ p).mpr
    (dvd_trans h' (Nat.dvd_of_mod_eq_zero (show g.sc^61 % z.natAbs = 0 from hz)))
  rw [Nat.cast_pow] at hv
  exact pow_ne_zero 61 ok hv

private lemma split_four {p : ℕ} (a b c d r : ℤ) (hr : (r : ZMod p) = 0) :
    let q := (a,b,c,d)
    ord4 q < 4 ∧ ∃ A : ℤ, jet a b c d r = r^(ord4 q)*A ∧
      A ≡ top4 q [ZMOD (p:ℤ)] := by
  dsimp only [ord4, top4]
  by_cases ha : a = 0
  · subst a
    simp only [if_true]
    by_cases hb : b = 0
    · subst b
      simp only [if_true]
      by_cases hc : c = 0
      · subst c
        simp only [if_true]
        exact ⟨by decide, d, by unfold jet; ring, Int.ModEq.refl _⟩
      · simp only [if_neg hc]
        refine ⟨by decide, c+d*r, by unfold jet; ring, ?_⟩
        apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
        simp [hr]
    · simp only [if_neg hb]
      refine ⟨by decide, b+c*r+d*r^2, by unfold jet; ring, ?_⟩
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      simp [hr]
  · simp only [if_neg ha]
    refine ⟨by decide, jet a b c d r, by ring, ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp [jet, hr]

private lemma expand_form {X Y p : ℕ} (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X)
    (g : Pt) (r : ℤ) (hx : g.d*X = g.a+r) (hr : (r : ZMod p) = 0) (i : ℕ) :
    let C := jet (g.h*g.b) g.c1 g.c2 g.c3 r
    ind g i < 4 ∧ ∃ A b : ℤ, g.d*g.h*((vals X Y).getD i 1:ℤ) =
      r^(ind g i)*A + (g.d*g.h*Y-C)*b ∧ A ≡ lead g i [ZMOD (p:ℤ)] := by
  let q := coeff g i
  let l := forms.getD i (0,0,1)
  obtain ⟨hi, A, hA, ha⟩ := split_four q.1 q.2.1 q.2.2.1 q.2.2.2 r hr
  refine ⟨hi, A, l.2.1, ?_, ha⟩
  change jet q.1 q.2.1 q.2.2.1 q.2.2.2 r = r^(ind g i)*A at hA
  rw [← hA, line_value gap le]
  have eq : g.a = g.d*X-r := by omega
  dsimp only [q, coeff, l, jet, expr, axis]
  rw [eq]
  ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma rational {X Y p : ℕ} [Fact p.Prime] (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (g : Pt) (ok : (g.sc : ZMod p) ≠ 0) (hc : valid g)
    (hx : (g.d : ZMod p)*X = (g.a : ZMod p))
    (hy : (g.d : ZMod p)*Y = (g.b : ZMod p)) : Witness X Y p := by
  obtain ⟨hd, hb, hs, hj, hv, hf, hU, hw, hz⟩ := hc
  have lo : 11 ≤ X := by omega
  let r := g.d*X - g.a
  have rp : 0 < r := by
    have hl : (11 : ℤ) ≤ X := by exact_mod_cast lo
    exact sub_pos.mpr (hb.trans_le (mul_le_mul_of_nonneg_left hl hd.le))
  have rx : g.d*X = g.a + r := by unfold r; ring
  have hr : (r : ZMod p) = 0 := by simp only [r, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, hx, sub_self]
  have nr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg rp.le
  have pr : p ∣ r.toNat := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Int.cast_natCast] using (show ((r.toNat : ℤ) : ZMod p) = 0 by rw [nr, hr])
  let s := g.d * g.h
  let C := jet (g.h*g.b) g.c1 g.c2 g.c3 r
  have nv := good_ne ok hv
  have ns : (s : ZMod p) ≠ 0 := by rw [show s = g.v^2 from hs, Int.cast_pow]; exact pow_ne_zero _ nv
  have c : (C : ZMod p) = ((g.h*g.b : ℤ) : ZMod p) := by simp [C, jet, hr]
  have zc : (p:ℤ) ∣ s*Y-C := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, c, Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_mul, ← hy]
    ring
  have dd : ¬ (p:ℤ) ∣ HD s C := by
    apply notDvd
    have eq : ((HD s C : ℤ) : ZMod p) = ((HD s (g.h*g.b) : ℤ) : ZMod p) := by
      simp only [HD, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, c, Int.cast_ofNat]
    rw [eq]
    exact good_ne ok hf
  have du : r^4 ∣ HF s C - s^7 * input X := by
    rw [input_eq lo]
    exact jetsLift g.a g.d g.h (g.h*g.b) g.c1 g.c2 g.c3 X r rx hj
  let U := fun i : ℕ => (((lead g i : ZMod p) / (s : ZMod p)).val : ℤ)
  have castU (i : ℕ) : (U i : ZMod p) = (lead g i : ZMod p) / (s : ZMod p) := by
    simp only [U, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hu (i : ℕ) (hi : i < 48) : ¬ (p:ℤ) ∣ U i := by
    apply notDvd
    rw [castU]
    apply div_ne_zero _ ns
    exact good_ne ok (show good g (lead g i) from
      eq_of_beq (List.all_eq_true.mp hU i (List.mem_range.mpr hi)))
  have ha (i : ℕ) : lead g i ≡ s*U i [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [Int.cast_mul, castU, mul_div_cancel₀ _ ns]
  refine ⟨r.toNat, s, C, ind g, U, by omega, pr, notDvd ns, zc, dd, ?_, ?_, ?_⟩
  · rw [nr]
    exact du
  · intro i hi
    obtain ⟨lt, A, b, eq, mod⟩ := expand_form gap le g r rx hr i
    refine ⟨lt, hu i hi, A, b, ?_, mod.trans (ha i)⟩
    rw [nr]
    exact eq
  · intro t ht
    have hh (i : ℕ) (_ : i < 48) : lead g i ≡ g.v^2*U i [ZMOD (p:ℤ)] := by
      rw [← hs]
      exact ha i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact maskMany maskA (ind g) (lead g) U g.v g.w (notDvd nv) hu hh hw
    · exact maskMany maskB (ind g) (lead g) U g.v g.z (notDvd nv) hu hh hz

private lemma pt_clear {p : ℕ} [Fact p.Prime] (hp : 5 < p) {g : Pt}
    (h : (g.sc : ZMod p) = 0) (t : ℕ) (e : g.sc = 2*3*5*t) : p ∣ t := by
  have pp : Nat.Prime p := Fact.out
  have q := (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [e, pp.dvd_mul, pp.dvd_mul, pp.dvd_mul] at q
  rcases q with ((h2 | h3) | h5) | ht
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) h5
    omega
  · exact ht

private lemma pt_prime7 : Nat.Prime 7 := by decide +kernel
private lemma pt_prime11 : Nat.Prime 11 := by decide +kernel
private lemma pt_prime13 : Nat.Prime 13 := by decide +kernel
private lemma pt_prime17 : Nat.Prime 17 := by decide +kernel
private lemma pt_prime19 : Nat.Prime 19 := by decide +kernel
private lemma pt_prime23 : Nat.Prime 23 := by decide +kernel
private lemma pt_prime29 : Nat.Prime 29 := by decide +kernel
private lemma pt_prime31 : Nat.Prime 31 := by decide +kernel
private lemma pt_prime37 : Nat.Prime 37 := by decide +kernel
private lemma pt_prime41 : Nat.Prime 41 := by decide +kernel
private lemma pt_prime43 : Nat.Prime 43 := by decide +kernel
private lemma pt_prime59 : Nat.Prime 59 := by decide +kernel
private lemma pt_prime61 : Nat.Prime 61 := by decide +kernel
private lemma pt_prime79 : Nat.Prime 79 := by decide +kernel
private lemma pt_prime137 : Nat.Prime 137 := by decide +kernel
private lemma pt_prime263 : Nat.Prime 263 := by decide +kernel
private lemma pt_prime11953 : Nat.Prime 11953 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide, fun m lo hi => ?_⟩
  have chk : ∀ i ≤ Nat.sqrt 11953, 2 ≤ i → ¬ i ∣ 11953 := by decide +kernel
  exact chk m hi lo

def pt0 : Pt :=
  ⟨(-3), (-3), 1, 225, 900, 6615, 99204, 15, 0x32517eb94b4fdd25b8daaf63ea41eb0ac785ea8ff154790ea7af8716a7156f424c17d7f42e7595aeabb70000000, 0x808f95b5867b7511a3dd36b492ceffa8b2208329a070f6e067a8000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt0_valid : valid pt0 := by
  unfold valid good
  decide +kernel

lemma pt0_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt0.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt1 : Pt :=
  ⟨(-3), (-2), 1, 225, (-5400), 179550, (-12342540), 15, 0x55a2f455e05d216176966ff13dbd8e85edcff8124580, 0x2760283a4c5fff98fa84b8a5adf1513d8a5cebb28d69f19741101568000, 43890⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt1_valid : valid pt1 := by
  unfold valid good
  decide +kernel

lemma pt1_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt1.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt2 : Pt :=
  ⟨(-3), (-1), 1, 9, 540, 17577, 3499608, 3, 0x1e693ebc791a98c286b4800, 0x12fe406155355433fd21d0f16800, 2316930⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt2_valid : valid pt2 := by
  unfold valid good
  decide +kernel

lemma pt2_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt2.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 59 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(17*(59)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59] at d
  exact d

def pt3 : Pt :=
  ⟨(-3), 0, 1, 9, (-720), 1764, (-6273624), 3, 0xf5077d574321d74f8df8e7294a5214000, 0x7e4ad0a8726c93a2d5a85610000, 381570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt3_valid : valid pt3 := by
  unfold valid good
  decide +kernel

lemma pt3_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt3.sc : ZMod p) = 0) :
    p = 7 ∨ p = 23 ∨ p = 79 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(23*(79))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime79] at d
  exact d

def pt4 : Pt :=
  ⟨(-3), 1, 1, 9, 540, (-20223), 3684828, 3, 0x17559c90e6a31f366712c88000, 0x6896a6ff62302053dcd1000, 1831830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt4_valid : valid pt4 := by
  unfold valid good
  decide +kernel

lemma pt4_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt4.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 61 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(61)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime61] at d
  exact d

def pt5 : Pt :=
  ⟨(-3), 2, 1, 225, (-5400), (-153090), (-10712604), 15, 0x53eefc9142728d149daf14fd2bc90f5343fe03dd8b6400, 0xb127ba5bcd090fc91a8e9c110c6472dc2b0de64a00, 4830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt5_valid : valid pt5 := by
  unfold valid good
  decide +kernel

lemma pt5_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt5.sc : ZMod p) = 0) :
    p = 7 ∨ p = 23 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(23)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23] at d
  exact d

def pt6 : Pt :=
  ⟨(-3), 3, 1, 225, 900, (-11025), 185640, 15, 0xfd5d56a1d087e64af3d74420cd509d90d06c7e2718d8000, 0x5fef001183e42731c979622b2e5bf9115230129d1ad3d011e00, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt6_valid : valid pt6 := by
  unfold valid good
  decide +kernel

lemma pt6_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt6.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt7 : Pt :=
  ⟨(-2), (-3), 1, 72900, (-48600), 141750, (-394485), 270, 0x73caea8e1f98e9374757f4ee3376e56af35f9d3cc6e0000000, 0xb7029f96bfb4035cd091a6dd1749e85b4c00a966af37b845a42f0136b31831d4826a000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt7_valid : valid pt7 := by
  unfold valid good
  decide +kernel

lemma pt7_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt7.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt8 : Pt :=
  ⟨(-2), (-2), 1, 900, 3600, 13860, 164346, 30, 0x7dfd5a651845c9c47cbf307dc31289e7e1c3b3bd463143dbeab4000000000000, 0x1ef9311124de8b7fff62b0a30e4cbb373d0a2f7c4cb797fb68fab3698e082860000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt8_valid : valid pt8 := by
  unfold valid good
  decide +kernel

lemma pt8_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt8.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt9 : Pt :=
  ⟨(-2), (-1), 1, 36, (-360), 2562, (-71743), 6, 0x1950c617b5a135eb2876c6e73469c9400000000000000000000, 0xaaafe248a101a17aa3ae6e2cc8d800000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt9_valid : valid pt9 := by
  unfold valid good
  decide +kernel

lemma pt9_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt9.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt10 : Pt :=
  ⟨(-2), 0, 1, 729, 9720, (-12474), 2348031, 27, 0x136873b12a08fd4a9335c7add57496461af5fb80c49d08a402b1bf7a72a67eb4a9000, 0x173f14c973429488af8dfc0e2a943a3737c11dec529222d478f7fa7d9a000, 5679870⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt10_valid : valid pt10 := by
  unfold valid good
  decide +kernel

lemma pt10_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt10.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 37 ∨ p = 43 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(37*(43)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime37,
      Nat.prime_dvd_prime_iff_eq pp pt_prime43] at d
  exact d

def pt11 : Pt :=
  ⟨(-2), 1, 1, 36, (-360), (-1638), (-60963), 6, 0x19b8094b01ce0048d7cc4a8ec31effe96b09f65661a00000000000000000000000000, 0x4c084652e973238e3b516bb619bccf7c8580000000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt11_valid : valid pt11 := by
  unfold valid good
  decide +kernel

lemma pt11_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt11.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt12 : Pt :=
  ⟨(-2), 2, 1, 900, 3600, (-23100), 259210, 30, 0x35104667a57736aa560f65f8df99933aa92b0a2aba5e00000000000, 0x87ea55545b599af7a6a8f30db9abb61a5a72a73770a985160000000000000, 3990⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt12_valid : valid pt12 := by
  unfold valid good
  decide +kernel

lemma pt12_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt12.sc : ZMod p) = 0) :
    p = 7 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(19)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt13 : Pt :=
  ⟨(-2), 3, 1, 72900, (-48600), (-17010), 12999, 270, 0xfe77c8d0c71c17f0ed0d95c948e2c6f1f9c4a78b843ff4dbed534fab03b3f3416139cd72000000000000, 0x20fd6d24933af4d747b1366f94b1e149f9e3a4b71dabc40a978b70d1dfa83e59064bca73a00000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt13_valid : valid pt13 := by
  unfold valid good
  decide +kernel

lemma pt13_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt13.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt14 : Pt :=
  ⟨(-1), (-3), 1, 11390625, 3037500, 212625, (-3753120), 3375, 0x3026e9a0580e9b1dad34fb6bdd6dda9cc713a4972440735e96e438d202c990272ca690e6d9c366a3f25f53f3078ee0f649000, 0x4738df96ec497c87d3d1aa7e52369ff797c77e41a1b592c03efc75b8ca8d1ef243689a404a8401a142163772d86f35888000, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt14_valid : valid pt14 := by
  unfold valid good
  decide +kernel

lemma pt14_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt14.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt15 : Pt :=
  ⟨(-1), (-2), 1, 140625, (-225000), 593250, (-2408980), 375, 0x5f0dc6c0fa495b3502804fe681a6871f3e7e91922352fda30a0dcf1333ea177561e36a46f8ef131efaebed0c0d2286661e1a72ae36d8a504819f000, 0xd2e8acfeb268ada0c2c05530d078bce1cd1e90ee2b9660cb4187bd993211d1401f7c143b88939723f49c5363f15a73205809b59722282eea9a6ed99deede2fb1f800, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt15_valid : valid pt15 := by
  unfold valid good
  decide +kernel

lemma pt15_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt15.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt16 : Pt :=
  ⟨(-1), (-1), 1, 9, 36, 63, 924, 3, 0x547607514734b645a47d8e2e0df6501b2600000, 0x54a6e29c2ee66756284b9076ce4bb3a41e7b7cb8d80000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt16_valid : valid pt16 := by
  unfold valid good
  decide +kernel

lemma pt16_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt16.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt17 : Pt :=
  ⟨(-1), 0, 1, 729, (-3888), 2268, (-145992), 27, 0x1d68ba059842eefeca0ed0a5516992cd3f61d03fc8a8571d991584fa364306e6ac36afc12f420000, 0x1eb258f83650372a9836470fbf065f0700807bda086b639b5611642f89f3cbf80cd13bfef0e7f9efa67e0000, 570570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt17_valid : valid pt17 := by
  unfold valid good
  decide +kernel

lemma pt17_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt17.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(19)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt18 : Pt :=
  ⟨(-1), 1, 1, 9, 36, (-105), 1120, 3, 0x27e86893d80b77674e5c9adc2928390cd3e00000, 0x215e09363bbc54a693281ee2c9776ea8c00000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt18_valid : valid pt18 := by
  unfold valid good
  decide +kernel

lemma pt18_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt18.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt19 : Pt :=
  ⟨(-1), 2, 1, 140625, (-225000), (-330750), (-1330980), 375, 0x1cc990ce7a690635689612e04db58a25d7fd3ad819d83c7fb189b12be1b41bb852dcedcd5cdb800c54e2eb942f3530dc035a2eb9bf455565e4528043bdbddefe774a8000, 0x250f33175847687fcceadff0b6aeb3f1d0b7100a1ea18ef0e95b9a9675656d9cbb17dbd43e3aeb85862dc35add6c7bba71bb000, 2730⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt19_valid : valid pt19 := by
  unfold valid good
  decide +kernel

lemma pt19_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt19.sc : ZMod p) = 0) :
    p = 7 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(13)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt20 : Pt :=
  ⟨(-1), 3, 1, 11390625, 3037500, (-3756375), 877380, 3375, 0x6ad700036bebfc5f5ed363c2ecf5920b7deefab0f7a6281635c072cb06763f5cb0118186d624c0465bf7414bb72b1ba335abe9b9ad5919885add654861522b02fd8000, 0x416252f3a6ed23ea1ef7b0f10f1c82c7e65a2277df438f40954845e2593910ba78b64212b81aed1a8c891fbd7aeef580a1fd43d2000, 67830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt20_valid : valid pt20 := by
  unfold valid good
  decide +kernel

lemma pt20_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt20.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt21 : Pt :=
  ⟨0, (-3), 1, 2250000, (-450000), 220500, 437010, 1500, 0x1921eb42715e345e39cd48de85aacfb30c0b4227c0709053b6418300d064658091533c5be1892e0e7f0d256d90f0bc934620df80000000000000000000000000, 0x1f09b90ffe2266ecbce5fabe34c8a9825d8c9805ec2fff3a7638c1010bba2701c1ec3799c972a2fa7147d003ef6416fcc5e94a04a431d7d7acf00000000000000000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt21_valid : valid pt21 := by
  unfold valid good
  decide +kernel

lemma pt21_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt21.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt22 : Pt :=
  ⟨0, (-2), 1, 562500, 675000, 1039500, 2679810, 750, 0x27af8a8b50409e247618e385b8762f0801022e5f144baebc5e8011d413e68b36dae666d45bed9946555b2943b369be9b4e49bd94e69954fa6202bbfd62fdab54f7f3c9a00000000000000000, 0x29a97eac46b435ace619197678967e5d16723b82404efa8f45c91699e26e0721ff6fc0d2e130e90e2c89d5042cdc77712f47baf79631b238c4c44dbe27e6652e1ae71ebcafa3cbb60dc0000000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt22_valid : valid pt22 := by
  unfold valid good
  decide +kernel

lemma pt22_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt22.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt23 : Pt :=
  ⟨0, (-1), 1, 144, (-432), 756, (-6594), 12, 0x7245f2cae74c8f3e4764592c59a30000000000000000000000000000000000, 0x64370b2eb03ccb4521ebf9732511018c36568000000000000000000000000000000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt23_valid : valid pt23 := by
  unfold valid good
  decide +kernel

lemma pt23_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt23.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt24 : Pt :=
  ⟨0, 0, 1, 9, 36, 0, 735, 3, 0x62d976417eb29c33009da0d40f83f0a83af689775be3f0000, 0x456cd5b04820bc5d696e5b2ebf6571e35dbc403d5ae000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt24_valid : valid pt24 := by
  unfold valid good
  decide +kernel

lemma pt24_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt24.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt25 : Pt :=
  ⟨0, 1, 1, 144, (-432), (-756), (-6594), 12, 0x10af049b1dde2a5349940f7164bbb7546000000000000000000000000000000000000000, 0x504335acbc9630acb65306210047c6c553e4f734000000000000000000000000000000000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt25_valid : valid pt25 := by
  unfold valid good
  decide +kernel

lemma pt25_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt25.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt26 : Pt :=
  ⟨0, 2, 1, 562500, 675000, (-1039500), 2679810, 750, 0x32ba939791e8aa228fde6696efb7893b890878b0b3e81688f54419d31f13366f54728e3224f47a8e9e79312a530deb2d7870cbc530e458e7d24cab034801f159740000000000000000, 0x8231abda5cf327bc4f0e6f9238d64ae2e624f9f708f6ceffba1466a0e397d64a3e3d3a92ffb8d84c4b2eb9ad0c30f541b3c02845b55b4cf166e572f23caffc301412400da4dfdc98eaf80000000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt26_valid : valid pt26 := by
  unfold valid good
  decide +kernel

lemma pt26_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt26.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt27 : Pt :=
  ⟨0, 3, 1, 2250000, (-450000), (-220500), 437010, 1500, 0x364a78c6bbbacecf9baa202616aaa9a5164424ed3d21172b059b2a4928d65dea9c3447a671ff94c7452940a02a0f216a5bfc947b391683a62a6dc7f18bc7a87a27100933428000000000000000000000000000000000, 0x4299abf2da0f2f9c4200f77e3d61070234de1b80cd62a98821071ddc4f7aeb8d1c6deefa64ab94c8a62cd8d141a063f75a67ea8c5f96d7a6d11c67f000000000000000000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt27_valid : valid pt27 := by
  unfold valid good
  decide +kernel

lemma pt27_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt27.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt28 : Pt :=
  ⟨1, (-3), 1, 11390625, 3037500, 3756375, 877380, 3375, 0x941fb3acbee0ee29ca507b6a4fa76dfd4664eccef00442e5792b0cca07930af081da62be22e0963d54143ebe19c005059d8f8000, 0xe7212e34d9dfb55b3f64b6d28d427fbd552b1608ae0229c6077aaa5673c780bc0985eaba7ba9ecac8b632c8e8aadd16af800, 67830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt28_valid : valid pt28 := by
  unfold valid good
  decide +kernel

lemma pt28_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt28.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt29 : Pt :=
  ⟨1, (-2), 1, 140625, (-225000), 330750, (-1330980), 375, 0x56f9d2194034f35ad628dd5d94b4d028b07e364171898c78b38b574ca12e71049eecfdb238d2acd34acf8eb6dcc81d99eb8163770800, 0x18b4ccba3ada45aa889c954b247477f68b24b55c146bb4a09b92670ef8ee491327653d38297c9d03aec92ce73e48527c4bd2000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt29_valid : valid pt29 := by
  unfold valid good
  decide +kernel

lemma pt29_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt29.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt30 : Pt :=
  ⟨1, (-1), 1, 9, 36, 105, 1120, 3, 0x18468695236a0b968fe231cd7b0000, 0x8cc4b6dccc02851ebcd1424cc1efdad7ea0000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt30_valid : valid pt30 := by
  unfold valid good
  decide +kernel

lemma pt30_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt30.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt31 : Pt :=
  ⟨1, 0, 1, 729, (-3888), (-2268), (-145992), 27, 0x4e98c4878ff5e24043e4c7ef82f9bf3eb347818ec43c6daff84864849a71d1edfbe0a000, 0x27f363148247e3dc1a7b5bf9f93fddbacfe237b062472b719142c06072cd602c83466bd22b2e18e3aab22a2600000, 570570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt31_valid : valid pt31 := by
  unfold valid good
  decide +kernel

lemma pt31_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt31.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(19)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt32 : Pt :=
  ⟨1, 1, 1, 9, 36, (-63), 924, 3, 0x30363f0fc04f9f40de8ca2e076b11d4fabc2bad5463800000, 0x14169a4690212d05b20fee88317476e1323bcdd8dd4200000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt32_valid : valid pt32 := by
  unfold valid good
  decide +kernel

lemma pt32_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt32.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt33 : Pt :=
  ⟨1, 2, 1, 140625, (-225000), (-593250), (-2408980), 375, 0xa5b6d11143091ab52b4df9caecf126b16a4edf968ff6277b2133cbd3cbe96d8dcf98590a3473f6c0d27ad3ce86c71150452c333fe3fb004a9de961d784d325798c00, 0x1c48fb69cf130ef78b184158ca384e3440054737a9ed5482883d7d58c85d90d61b8cf0da612bab9d2edf3a44bb7365682ca08ad7f9111fb53f56a95c28c3b1095c0277800, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt33_valid : valid pt33 := by
  unfold valid good
  decide +kernel

lemma pt33_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt33.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt34 : Pt :=
  ⟨1, 3, 1, 11390625, 3037500, (-212625), (-3753120), 3375, 0x2bc3e39595f18f0d0f7556c9f44bb85a576df964e14a3a47ce275ba38fdac13220a009dca77ce2400, 0x7b1cc517b64b00356581828061837f83e99c8fc9f040e0fa8341d4956dde8fde72f7917c87fb339952f516757dc9b19e7d6aec7fc897e000, 30030⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt34_valid : valid pt34 := by
  unfold valid good
  decide +kernel

lemma pt34_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt34.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13] at d
  exact d

def pt35 : Pt :=
  ⟨2, (-3), 1, 72900, (-48600), 17010, 12999, 270, 0x5dd68bc8bf3b9bfdf3bf2ec03add8682c6cbc9254eb560d42c374c49989ffb4cdeb5731000000000000, 0x12f01fcdf7a1cb425aceabc1036d37d055553b6380bdcd8f8784a155b0a7a000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt35_valid : valid pt35 := by
  unfold valid good
  decide +kernel

lemma pt35_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt35.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt36 : Pt :=
  ⟨2, (-2), 1, 900, 3600, 23100, 259210, 30, 0x1ae660e35cbf115658fc1ac56214a6b5373c066da3a18d01b000000000000, 0x1775adf289d3b1c491d64d6b556189d942b4b658f41400000000000, 3990⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt36_valid : valid pt36 := by
  unfold valid good
  decide +kernel

lemma pt36_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt36.sc : ZMod p) = 0) :
    p = 7 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(19)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt37 : Pt :=
  ⟨2, (-1), 1, 36, (-360), 1638, (-60963), 6, 0x17184600397869d70afa54e097d159e76c640000000000000000000000, 0xc03d60440b403171bb45f66bb603503e000000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt37_valid : valid pt37 := by
  unfold valid good
  decide +kernel

lemma pt37_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt37.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt38 : Pt :=
  ⟨2, 0, 1, 729, 9720, 12474, 2348031, 27, 0x42f68b150cc97ee57689157ca292c263682661a218fd47fbb82362609e6a7f4fe8328a24924000, 0x4e479e35f9d809d351221ec28962de0f348b6725fecb7f295b7000, 5679870⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt38_valid : valid pt38 := by
  unfold valid good
  decide +kernel

lemma pt38_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt38.sc : ZMod p) = 0) :
    p = 7 ∨ p = 17 ∨ p = 37 ∨ p = 43 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(17*(37*(43)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime37,
      Nat.prime_dvd_prime_iff_eq pp pt_prime43] at d
  exact d

def pt39 : Pt :=
  ⟨2, 1, 1, 36, (-360), (-2562), (-71743), 6, 0x140664b1c12c05268381f455e2f5adb120000000000000000000000, 0x5ed37db692563d44220b928aa8780000000000000000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt39_valid : valid pt39 := by
  unfold valid good
  decide +kernel

lemma pt39_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt39.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt40 : Pt :=
  ⟨2, 2, 1, 900, 3600, (-13860), 164346, 30, 0x14469d3387ba602ef0e6e942e73c1c654b1d558da87b36e894eb188580000000000000, 0x104b07771f5a566edd02b24c9e6296d16580b708b087954409f3c5fd9000000000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt40_valid : valid pt40 := by
  unfold valid good
  decide +kernel

lemma pt40_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt40.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt41 : Pt :=
  ⟨2, 3, 1, 72900, (-48600), (-141750), (-394485), 270, 0x84da1508edc50bec25a0b99ace8916a8acbe1c28687081f9aa629895b16ab07fb7cc00000000000, 0x1073cce3b397e33299584d69ae58f96ed5c311a8b27212a67a03ae3ecb911810400000000000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt41_valid : valid pt41 := by
  unfold valid good
  decide +kernel

lemma pt41_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt41.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt42 : Pt :=
  ⟨3, (-3), 1, 225, 900, 11025, 185640, 15, 0x1acfa239c216820538f4eac3cf4ae6af27a9f4f7f2600, 0x579a08ff5ee0c0e19e6ae4a7d8abac5efc4be5c6bb9d42c72e000, 2310⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt42_valid : valid pt42 := by
  unfold valid good
  decide +kernel

lemma pt42_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt42.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11)) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11] at d
  exact d

def pt43 : Pt :=
  ⟨3, (-2), 1, 225, (-5400), 153090, (-10712604), 15, 0x139d85518ce6cc6660f6a70f2a920d85f4873a07e232ab7917b4d76000, 0xd87f81c6c4f020088bdc31770770a2a37e18b4cbe87a92000, 53130⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt43_valid : valid pt43 := by
  unfold valid good
  decide +kernel

lemma pt43_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt43.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 23 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(23))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23] at d
  exact d

def pt44 : Pt :=
  ⟨3, (-1), 1, 9, 540, 20223, 3684828, 3, 0x26b7c534b1e30bf7a9211000, 0x1919eaa3b12a4532d8d6000, 1831830⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt44_valid : valid pt44 := by
  unfold valid good
  decide +kernel

lemma pt44_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt44.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 61 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(61)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime61] at d
  exact d

def pt45 : Pt :=
  ⟨3, 0, 1, 9, (-720), (-1764), (-6273624), 3, 0x2288750e0f49b05e866c07886000, 0x48d7d6e9a83f7007638bdfe3aa8000, 381570⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt45_valid : valid pt45 := by
  unfold valid good
  decide +kernel

lemma pt45_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt45.sc : ZMod p) = 0) :
    p = 7 ∨ p = 23 ∨ p = 79 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(23*(79))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime79] at d
  exact d

def pt46 : Pt :=
  ⟨3, 1, 1, 9, 540, (-17577), 3499608, 3, 0x61729dd74ecf099ed4444268000, 0x4c0ef77fc55fd67950a3f2df372040000, 2316930⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt46_valid : valid pt46 := by
  unfold valid good
  decide +kernel

lemma pt46_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt46.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 59 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(17*(59)))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59] at d
  exact d

def pt47 : Pt :=
  ⟨3, 2, 1, 225, (-5400), (-179550), (-12342540), 15, 0x24f6fb1dc41a4429494893bd41921d809c35e5a0769549b57abb58bf7a158000, 0x162dc9dea8dc8f4bf8c525718dbe11b390ed236047265f6ce33d353fafa68000, 43890⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt47_valid : valid pt47 := by
  unfold valid good
  decide +kernel

lemma pt47_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt47.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 19 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(19))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19] at d
  exact d

def pt48 : Pt :=
  ⟨3, 3, 1, 225, 900, (-6615), 99204, 15, 0xea801e2b8cfb59f86c9ec49fe99b672b6fac73ab84e8ffee14c33e88f8c58a8839bddcc717983146000000, 0xda35ff691ac30595eb641d146dccf62b4645010fce858f1860b7adf1a40000, 210⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt48_valid : valid pt48 := by
  unfold valid good
  decide +kernel

lemma pt48_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt48.sc : ZMod p) = 0) :
    p = 7 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7) (by decide +kernel)
  simp only [Nat.prime_dvd_prime_iff_eq pp pt_prime7] at d
  exact d

def pt49 : Pt :=
  ⟨16, 19, 3, 0x3c43267e50ed195f8db972016d46f993261c74f22f1fca1b0, 0x4be32fcc5da4cbaed8dac9220246e91038ee34704ed7dca70, (-85894379125740399357601140328908724437490758488859249300), 0x598530136d30066a6ce0d1629ab3f81d8cf612f428825a, 0x35c86642ff22a879fa2addc24, 0x343b1bb9b0cd8c5bed9914d4dec72b7c1266941cea1086c0f75fe03fed09b28fe61464539051e2022c592fb5673ebe3fa287a13540606a96d586df9bbd914e571526a21201a42c55bdf47d8b486dd5fa9c50026bdcdd73a26277646c12d8e6035200000, 0x5a68567b33100fc299e79e7ab0df12d37878813ba21c18416c396c6e79b8a01f8b4feeb0c0b2a1ffd1926ebdd08c3504a36588c69878a8233b02dd42c704502ed4bdf056d227e21c3d0a03d117e4072c3a0fa6f029595ae75eba4740b6f52ec39cffb0bb84263dfa4be9fecef7b8d5965726dfa24371af59ec0776dd340c26fb2d6bae62508000000, 0xf98f42885c111e2⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt49_valid : valid pt49 := by
  unfold valid good
  decide +kernel

lemma pt49_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt49.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 29 ∨ p = 31 ∨ p = 41 ∨ p = 263 ∨ p = 11953 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(29*(31*(41*(263*(11953)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime41,
      Nat.prime_dvd_prime_iff_eq pp pt_prime263,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11953] at d
  exact d

def pt50 : Pt :=
  ⟨(-16), (-19), 3, 0x3c43267e50ed195f8db972016d46f993261c74f22f1fca1b0, 0x4be32fcc5da4cbaed8dac9220246e91038ee34704ed7dca70, 0x380c7771f61139eedb734f4baecd04a3e1bacca7d2a8a94, 0x598530136d30066a6ce0d1629ab3f81d8cf612f428825a, 0x35c86642ff22a879fa2addc24, 0x16dc578c0247d7ec1b923a94851896f33b649939994b4bf8c12e7d3898c2a491e74f3d528ebb9ed54fa2cba284c6e6fa7142f31b20f9ce504e78c0149689693ae29d8b768e8553f62b38f065bf105053b1b7c96710550ce8889fb9ad983e3205f0333c2da2a40b22568f706f30600000, 0x5a68567b33100fc299e79e7ab0df12d37878813ba21c18416c396c6e79b8a01f8b4feeb0c0b2a1ffd1926ebdd08c3504a36588c69878a8233b02dd42c704502ed4bdf056d227e21c3d0a03d117e4072c3a0fa6f029595ae75eba4740b6f52ec39cffb0bb84263dfa4be9fecef7b8d5965726dfa24371af59ec0776dd340c26fb2d6bae62508000000, 0xf98f42885c111e2⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt50_valid : valid pt50 := by
  unfold valid good
  decide +kernel

lemma pt50_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt50.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 29 ∨ p = 31 ∨ p = 41 ∨ p = 263 ∨ p = 11953 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(29*(31*(41*(263*(11953)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime41,
      Nat.prime_dvd_prime_iff_eq pp pt_prime263,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11953] at d
  exact d

def pt51 : Pt :=
  ⟨(-8), 13, 5, 0x291c1f69352cc98db9ba3fc50, 0x21255a91481a1e4e5b4a88d0, (-243704488780071040209248722500), 0x1702711fcd5e2772ddb3b04e, 0x395913ced1794, 0xea7e123a4d9daad6d58de94479a33c897029257876572bd9818105f20c43e15d1de77d29e4e57fba692575b4beb9ab6f93800ae41a4c0e59c778c26fb969275267e80359a991f6afc8da598382dd12cf48de3401ece815f53f7983ee3d17360e7d49a8b4d87cfb8893567db0f80668860dfcccb937c3e84dc62298cac1c6a981f001c1dce6fdab4593d04d16d9f7c666c00cff4890174283dbe8ad95016604a09e1b9d112b4ebee7664590d6d474d95c8ad4fc16e2b8bc9245f2e85b0ac1eaa59b6d7b4cbad0c000086c04ebaa08373eefa38e00000000000000000000, 0xd5de80f547e693a00e7579aa94c631c106857302434ba480fccb6867534ecaac3cdf9d2a3e5e8a351a6029ed44617c952513816541ff3561128f3540a55e22fb7fb5676f8c44e7511411410cf9d2004acf4d8e676e7fdbd0adc7658f5254596f9820502dcb215d108c9b1e7de0000000000, 0x5c268d81d03d6⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt51_valid : valid pt51 := by
  unfold valid good
  decide +kernel

lemma pt51_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt51.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 59 ∨ p = 137 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(23*(29*(31*(59*(137)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59,
      Nat.prime_dvd_prime_iff_eq pp pt_prime137] at d
  exact d

def pt52 : Pt :=
  ⟨8, (-13), 5, 0x291c1f69352cc98db9ba3fc50, 0x21255a91481a1e4e5b4a88d0, 0x31373a0d8fdb9968f02ba1e44, 0x1702711fcd5e2772ddb3b04e, 0x395913ced1794, 0x270482e3e16e8623a93d012b4fcc0121514d1c8d9636d56debbe1a6d3d4fafe359b425a5c9dcc73bb54ab0b9624cf2e175fe803647569c2f4195f8d3dc5cf236f4e9400bc9c399da29f70c08f4a5734e43108d2a198bfd96c68301d627709aacaa1a1b3a7a467bc1ff5a003f0846bed5ec1fdc5f51fef564babe8aec5ec272bdf7c5fe94082f5edcf811d20000000000000, 0x6672682a24303fcac9da5fdb55ea8766fb7f03540a87cf20707860367331275618bf85a89ff77a49125dd3a0acaf63c7fd290b4e17a48e18f6255543daa53360341e13a182779d4f2f8cc877f5f72ef8975bcb6d775cf53e607565d9468ca01de000000000, 0x5c268d81d03d6⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma pt52_valid : valid pt52 := by
  unfold valid good
  decide +kernel

lemma pt52_ex {p : ℕ} [Fact p.Prime] (hp : 5 < p) (h : (pt52.sc : ZMod p) = 0) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 59 ∨ p = 137 := by
  have pp : Nat.Prime p := Fact.out
  have d := pt_clear hp h (7*(11*(13*(17*(19*(23*(29*(31*(59*(137)))))))))) (by decide +kernel)
  simp only [pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp pt_prime7,
      Nat.prime_dvd_prime_iff_eq pp pt_prime11,
      Nat.prime_dvd_prime_iff_eq pp pt_prime13,
      Nat.prime_dvd_prime_iff_eq pp pt_prime17,
      Nat.prime_dvd_prime_iff_eq pp pt_prime19,
      Nat.prime_dvd_prime_iff_eq pp pt_prime23,
      Nat.prime_dvd_prime_iff_eq pp pt_prime29,
      Nat.prime_dvd_prime_iff_eq pp pt_prime31,
      Nat.prime_dvd_prime_iff_eq pp pt_prime59,
      Nat.prime_dvd_prime_iff_eq pp pt_prime137] at d
  exact d

end OMA.Exc

namespace OMA.Exc
open Finset
private lemma factor_cancel {p k : ℕ} (pp : p.Prime) {u v : ℤ}
    (hu : ¬ (p:ℤ) ∣ u) (h : (p:ℤ)^k ∣ u*v) : (p:ℤ)^k ∣ v := by
  rw [← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_mul] at h
  rw [← Int.natCast_pow, Int.natCast_dvd]
  rw [Int.natCast_dvd] at hu
  exact ((pp.coprime_iff_not_dvd.mpr hu).pow_left k).dvd_of_dvd_mul_left h

private lemma transfer_item {p r u n w : ℕ} (pp : p.Prime) (hw : ¬ p ∣ w)
    {s U A D b : ℤ} (hs : ¬ (p:ℤ) ∣ s) (hU : ¬ (p:ℤ) ∣ U)
    (hA : A ≡ s*U [ZMOD (p:ℤ)])
    (hD : (p:ℤ)^(r*u+1) ∣ D)
    (h : s * n = ((p:ℤ)^r * w)^u * A + D * b) :
    ∃ a : ℕ, n = p^(r*u)*a ∧ ¬p∣a ∧ (a:ℤ)%p = ((w:ℤ)^u*U)%p := by
  rw [mul_pow, ← pow_mul, mul_assoc] at h
  obtain ⟨t, ht⟩ := hD
  rw [ht, pow_succ, mul_assoc ((p:ℤ)^(r*u)) (p:ℤ) t, mul_assoc ((p:ℤ)^(r*u)),
    ← mul_add] at h
  have hn : (p:ℤ)^(r*u) ∣ n := factor_cancel pp hs ⟨_, h⟩
  rw [← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_natCast] at hn
  obtain ⟨a,ha⟩ := hn
  have ht' : s * a = (w:ℤ)^u*A + p*t*b := by
    apply mul_left_cancel₀ (pow_ne_zero (r*u) (Int.natCast_ne_zero.mpr pp.ne_zero))
    rw [mul_left_comm, ← Int.natCast_pow, ← Int.natCast_mul, ← ha]
    exact h
  have hh : s*a ≡ (w:ℤ)^u*A [ZMOD (p:ℤ)] := by
    rw [ht', add_comm]
    simpa only [zero_add] using (show (p:ℤ) ∣ (p:ℤ)*t*b from ⟨t*b, mul_assoc _ _ _⟩).zero_modEq_int.symm.add_right ((w:ℤ)^u*A)
  have hmod : (a:ℤ) ≡ (w:ℤ)^u*U [ZMOD (p:ℤ)] := by
    have hc := hh.trans (hA.mul_left ((w:ℤ)^u))
    rw [mul_left_comm ((w:ℤ)^u), Int.modEq_iff_dvd, ← mul_sub] at hc
    rw [Int.modEq_iff_dvd]
    simpa only [pow_one] using factor_cancel (k:=1) pp hs (by simpa only [pow_one] using hc)
  refine ⟨a, ha, ?_, hmod⟩
  intro hd
  have hc := hmod.dvd_iff.mp (Int.natCast_dvd_natCast.mpr hd)
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hc
  rw [Int.natCast_dvd] at hU
  exact pp.not_dvd_mul (fun h' => hw (pp.dvd_of_dvd_pow h')) hU hc

lemma transfer {X Y p : ℕ} [Fact p.Prime] (_hp : 5 < p)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (lo : 11 ≤ Y) (hw : Witness X Y p) : Out X Y p := by
  have pp : p.Prime := Fact.out
  obtain ⟨R,s,C,I,U,hR,hpR,hs,hZ,hD,hC,hvals,hm⟩ := hw
  let r := R.factorization p
  let w := R / p^r
  let Z := s*(Y:ℤ)
  have hr : 0 < r := (pp.dvd_iff_one_le_factorization hR.ne').mp hpR
  have hw' : ¬ p ∣ w := Nat.not_dvd_ordCompl pp hR.ne'
  have hR' : (R:ℤ) = (p:ℤ)^r*w := by
    rw [← Int.natCast_pow, ← Int.natCast_mul]
    exact congrArg Nat.cast (Nat.ordProj_mul_ordCompl_eq_self R p).symm
  have hSec : ¬ (p:ℤ) ∣ sec s C Z := by
    have hz : Z ≡ C [ZMOD (p:ℤ)] := (Int.modEq_iff_dvd.mpr hZ).symm
    have hsec : sec s C Z ≡ HD s C [ZMOD (p:ℤ)] := by
      simpa only [one_mul, one_pow] using
        sec_mod s 1 C C Z p (by rw [one_mul]) (by simpa only [one_mul] using hz)
    exact fun hd => hD (hsec.dvd_iff.mp hd)
  have hF : HF s Z = s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ)) := by
    have h : 9 ≤ Y^2 := by have : 11^2 ≤ Y^2 := Nat.pow_le_pow_left lo 2; omega
    have he : (4:ℤ)*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ) = ((Y*(Y^2-1)*(Y^2-4)*(Y^2-9):ℕ):ℤ) := by
      simp only [eq, Nat.cast_mul, Nat.cast_ofNat]
    rw [he]
    simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, Nat.cast_pow, Nat.cast_ofNat]
    unfold Z HF
    ring
  have hDiv : (p:ℤ)^(r*4) ∣ Z-C := by
    have hd : (p:ℤ)^(r*4) ∣ (R:ℤ)^4 := by
      rw [hR', pow_mul, mul_pow]
      exact dvd_mul_right _ _
    have he : (R:ℤ)^4 ∣ HF s C - HF s Z := by rw [hF]; exact hC
    have hc : (p:ℤ)^(r*4) ∣ C-Z := by
      apply factor_cancel pp hSec
      rw [mul_comm (sec s C Z), HF_sec]
      exact hd.trans he
    simpa only [neg_sub] using (dvd_neg.mpr hc)
  refine ⟨r, I, U, w, hr, ?_, ?_, hm⟩
  · change Nat.gcd (w:ℤ).natAbs (p:ℤ).natAbs = 1
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact (pp.coprime_iff_not_dvd.mpr hw').symm
  intro i hi
  obtain ⟨hu,hU,A,b,h,hA⟩ := hvals i hi
  have he : r*I i + 1 ≤ r*4 := Nat.mul_lt_mul_of_pos_left hu hr
  rw [hR'] at h
  exact transfer_item pp hw' hs hU hA ((pow_dvd_pow _ he).trans hDiv) h

end OMA.Exc

namespace OMA.Exc

def Covered (g : Pt) (p : ℕ) : Prop :=
  ∃ (x y : ℤ) (ts : List Aim) (fuel : ℕ),
    ¬(p:ℤ) ∣ g.d ∧ g.d*x ≡ g.a [ZMOD (p:ℤ)] ∧ g.d*y ≡ g.b [ZMOD (p:ℤ)] ∧
    job p x y ts fuel = true

lemma cancelCenter {p : ℕ} [Fact p.Prime] {d x a : ℤ} {X : ℕ}
    (hd : ¬(p:ℤ) ∣ d) (h : (d : ZMod p)*X = (a : ZMod p))
    (e : d*x ≡ a [ZMOD (p:ℤ)]) : (X:ℤ) ≡ x [ZMOD (p:ℤ)] := by
  have he := (ZMod.intCast_eq_intCast_iff _ _ p).mpr e
  rw [Int.cast_mul] at he
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  rw [Int.cast_natCast]
  exact mul_left_cancel₀ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd) (h.trans he.symm)

lemma dispatch {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (g : Pt) (validity : valid g)
    (exc : (g.sc : ZMod p) = 0 → Covered g p)
    (hx : (g.d : ZMod p)*X = (g.a : ZMod p))
    (hy : (g.d : ZMod p)*Y = (g.b : ZMod p)) : Out X Y p := by
  by_cases h : (g.sc : ZMod p) = 0
  · obtain ⟨x,y,ts,k,hd,h1,h2,h3⟩ := exc h
    exact job_sound hp gap le (intCurve gap le eq) (cancelCenter hd hx h1) (cancelCenter hd hy h2) h3
  · exact transfer hp eq (by omega) (rational gap le g h validity hx hy)

lemma atPt0 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt0 pt0_valid ?_ ?_ ?_
  · intro h
    rcases pt0_ex hp h with rfl
    · exact ⟨4,4,[⟨-3,-3,1,false,3⟩,⟨-8,13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_4⟩
  · norm_num [pt0]
    exact x
  · norm_num [pt0]
    exact y

lemma atPt1 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt1 pt1_valid ?_ ?_ ?_
  · intro h
    rcases pt1_ex hp h with rfl | rfl | rfl
    · exact ⟨4,5,[⟨-3,-2,1,false,3⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_5⟩
    · exact ⟨8,9,[⟨-3,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_9⟩
    · exact ⟨16,17,[⟨-3,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_16_17⟩
  · norm_num [pt1]
    exact x
  · norm_num [pt1]
    exact y

lemma atPt2 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt2 pt2_valid ?_ ?_ ?_
  · intro h
    rcases pt2_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨4,6,[⟨-3,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_6⟩
    · exact ⟨8,10,[⟨-3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_10⟩
    · exact ⟨14,16,[⟨-3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_14_16⟩
    · exact ⟨56,58,[⟨-3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_56_58⟩
  · norm_num [pt2]
    exact x
  · norm_num [pt2]
    exact y

lemma atPt3 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt3 pt3_valid ?_ ?_ ?_
  · intro h
    rcases pt3_ex hp h with rfl | rfl | rfl
    · exact ⟨4,0,[⟨-3,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_0⟩
    · exact ⟨20,0,[⟨-3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_23_20_0⟩
    · exact ⟨76,0,[⟨-3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_79_76_0⟩
  · norm_num [pt3]
    exact x
  · norm_num [pt3]
    exact y

lemma atPt4 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt4 pt4_valid ?_ ?_ ?_
  · intro h
    rcases pt4_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨4,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_1⟩
    · exact ⟨8,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_1⟩
    · exact ⟨10,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_10_1⟩
    · exact ⟨58,1,[⟨-3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_61_58_1⟩
  · norm_num [pt4]
    exact x
  · norm_num [pt4]
    exact y

lemma atPt5 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt5 pt5_valid ?_ ?_ ?_
  · intro h
    rcases pt5_ex hp h with rfl | rfl
    · exact ⟨4,2,[⟨-3,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_2⟩
    · exact ⟨20,2,[⟨-3,2,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_20_2⟩
  · norm_num [pt5]
    exact x
  · norm_num [pt5]
    exact y

lemma atPt6 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -3) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt6 pt6_valid ?_ ?_ ?_
  · intro h
    rcases pt6_ex hp h with rfl | rfl
    · exact ⟨4,3,[⟨-3,3,1,false,2⟩,⟨-16,-19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_3⟩
    · exact ⟨8,3,[⟨-3,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_8_3⟩
  · norm_num [pt6]
    exact x
  · norm_num [pt6]
    exact y

lemma atPt7 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt7 pt7_valid ?_ ?_ ?_
  · intro h
    rcases pt7_ex hp h with rfl
    · exact ⟨5,4,[⟨-2,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_4⟩
  · norm_num [pt7]
    exact x
  · norm_num [pt7]
    exact y

lemma atPt8 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt8 pt8_valid ?_ ?_ ?_
  · intro h
    rcases pt8_ex hp h with rfl
    · exact ⟨5,5,[⟨-2,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_5⟩
  · norm_num [pt8]
    exact x
  · norm_num [pt8]
    exact y

lemma atPt9 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt9 pt9_valid ?_ ?_ ?_
  · intro h
    rcases pt9_ex hp h with rfl | rfl
    · exact ⟨5,6,[⟨-2,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_6⟩
    · exact ⟨9,10,[⟨-2,-1,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_10⟩
  · norm_num [pt9]
    exact x
  · norm_num [pt9]
    exact y

lemma atPt10 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt10 pt10_valid ?_ ?_ ?_
  · intro h
    rcases pt10_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨5,0,[⟨-2,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_0⟩
    · exact ⟨15,0,[⟨-2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_15_0⟩
    · exact ⟨35,0,[⟨-2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_37_35_0⟩
    · exact ⟨41,0,[⟨-2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_43_41_0⟩
  · norm_num [pt10]
    exact x
  · norm_num [pt10]
    exact y

lemma atPt11 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt11 pt11_valid ?_ ?_ ?_
  · intro h
    rcases pt11_ex hp h with rfl | rfl
    · exact ⟨5,1,[⟨-2,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_1⟩
    · exact ⟨9,1,[⟨-2,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_1⟩
  · norm_num [pt11]
    exact x
  · norm_num [pt11]
    exact y

lemma atPt12 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt12 pt12_valid ?_ ?_ ?_
  · intro h
    rcases pt12_ex hp h with rfl | rfl
    · exact ⟨5,2,[⟨-2,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_2⟩
    · exact ⟨17,2,[⟨-2,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_17_2⟩
  · norm_num [pt12]
    exact x
  · norm_num [pt12]
    exact y

lemma atPt13 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -2) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt13 pt13_valid ?_ ?_ ?_
  · intro h
    rcases pt13_ex hp h with rfl | rfl
    · exact ⟨5,3,[⟨-2,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_5_3⟩
    · exact ⟨9,3,[⟨-2,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_3⟩
  · norm_num [pt13]
    exact x
  · norm_num [pt13]
    exact y

lemma atPt14 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt14 pt14_valid ?_ ?_ ?_
  · intro h
    rcases pt14_ex hp h with rfl | rfl | rfl
    · exact ⟨6,4,[⟨-1,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_4⟩
    · exact ⟨10,8,[⟨-1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_10_8⟩
    · exact ⟨12,10,[⟨-1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_10⟩
  · norm_num [pt14]
    exact x
  · norm_num [pt14]
    exact y

lemma atPt15 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt15 pt15_valid ?_ ?_ ?_
  · intro h
    rcases pt15_ex hp h with rfl | rfl | rfl
    · exact ⟨6,5,[⟨-1,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_5⟩
    · exact ⟨10,9,[⟨-1,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_10_9⟩
    · exact ⟨12,11,[⟨-1,-2,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_11⟩
  · norm_num [pt15]
    exact x
  · norm_num [pt15]
    exact y

lemma atPt16 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt16 pt16_valid ?_ ?_ ?_
  · intro h
    rcases pt16_ex hp h with rfl
    · exact ⟨6,6,[⟨-1,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_6⟩
  · norm_num [pt16]
    exact x
  · norm_num [pt16]
    exact y

lemma atPt17 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt17 pt17_valid ?_ ?_ ?_
  · intro h
    rcases pt17_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨6,0,[⟨-1,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_0⟩
    · exact ⟨10,0,[⟨-1,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_10_0⟩
    · exact ⟨12,0,[⟨-1,0,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_0⟩
    · exact ⟨18,0,[⟨-1,0,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_18_0⟩
  · norm_num [pt17]
    exact x
  · norm_num [pt17]
    exact y

lemma atPt18 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt18 pt18_valid ?_ ?_ ?_
  · intro h
    rcases pt18_ex hp h with rfl
    · exact ⟨6,1,[⟨-1,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_1⟩
  · norm_num [pt18]
    exact x
  · norm_num [pt18]
    exact y

lemma atPt19 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt19 pt19_valid ?_ ?_ ?_
  · intro h
    rcases pt19_ex hp h with rfl | rfl
    · exact ⟨6,2,[⟨-1,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_2⟩
    · exact ⟨12,2,[⟨-1,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_2⟩
  · norm_num [pt19]
    exact x
  · norm_num [pt19]
    exact y

lemma atPt20 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = -1) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt20 pt20_valid ?_ ?_ ?_
  · intro h
    rcases pt20_ex hp h with rfl | rfl | rfl
    · exact ⟨6,3,[⟨-1,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_6_3⟩
    · exact ⟨16,3,[⟨-1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_16_3⟩
    · exact ⟨18,3,[⟨-1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_18_3⟩
  · norm_num [pt20]
    exact x
  · norm_num [pt20]
    exact y

lemma atPt21 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt21 pt21_valid ?_ ?_ ?_
  · intro h
    rcases pt21_ex hp h with rfl
    · exact ⟨0,4,[⟨0,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_4⟩
  · norm_num [pt21]
    exact x
  · norm_num [pt21]
    exact y

lemma atPt22 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt22 pt22_valid ?_ ?_ ?_
  · intro h
    rcases pt22_ex hp h with rfl | rfl
    · exact ⟨0,5,[⟨0,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_5⟩
    · exact ⟨0,9,[⟨0,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_0_9⟩
  · norm_num [pt22]
    exact x
  · norm_num [pt22]
    exact y

lemma atPt23 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt23 pt23_valid ?_ ?_ ?_
  · intro h
    rcases pt23_ex hp h with rfl
    · exact ⟨0,6,[⟨0,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_6⟩
  · norm_num [pt23]
    exact x
  · norm_num [pt23]
    exact y

lemma atPt24 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt24 pt24_valid ?_ ?_ ?_
  · intro h
    rcases pt24_ex hp h with rfl
    · exact ⟨0,0,[⟨0,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_0⟩
  · norm_num [pt24]
    exact x
  · norm_num [pt24]
    exact y

lemma atPt25 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt25 pt25_valid ?_ ?_ ?_
  · intro h
    rcases pt25_ex hp h with rfl
    · exact ⟨0,1,[⟨0,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_1⟩
  · norm_num [pt25]
    exact x
  · norm_num [pt25]
    exact y

lemma atPt26 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt26 pt26_valid ?_ ?_ ?_
  · intro h
    rcases pt26_ex hp h with rfl | rfl
    · exact ⟨0,2,[⟨0,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_2⟩
    · exact ⟨0,2,[⟨0,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_0_2⟩
  · norm_num [pt26]
    exact x
  · norm_num [pt26]
    exact y

lemma atPt27 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 0) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt27 pt27_valid ?_ ?_ ?_
  · intro h
    rcases pt27_ex hp h with rfl | rfl
    · exact ⟨0,3,[⟨0,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_0_3⟩
    · exact ⟨0,3,[⟨0,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_0_3⟩
  · norm_num [pt27]
    exact x
  · norm_num [pt27]
    exact y

lemma atPt28 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt28 pt28_valid ?_ ?_ ?_
  · intro h
    rcases pt28_ex hp h with rfl | rfl | rfl
    · exact ⟨1,4,[⟨1,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_4⟩
    · exact ⟨1,14,[⟨1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_1_14⟩
    · exact ⟨1,16,[⟨1,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_1_16⟩
  · norm_num [pt28]
    exact x
  · norm_num [pt28]
    exact y

lemma atPt29 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt29 pt29_valid ?_ ?_ ?_
  · intro h
    rcases pt29_ex hp h with rfl
    · exact ⟨1,5,[⟨1,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_5⟩
  · norm_num [pt29]
    exact x
  · norm_num [pt29]
    exact y

lemma atPt30 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt30 pt30_valid ?_ ?_ ?_
  · intro h
    rcases pt30_ex hp h with rfl
    · exact ⟨1,6,[⟨1,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_6⟩
  · norm_num [pt30]
    exact x
  · norm_num [pt30]
    exact y

lemma atPt31 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt31 pt31_valid ?_ ?_ ?_
  · intro h
    rcases pt31_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨1,0,[⟨1,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_0⟩
    · exact ⟨1,0,[⟨1,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_1_0⟩
    · exact ⟨1,0,[⟨1,0,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_0⟩
    · exact ⟨1,0,[⟨1,0,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_1_0⟩
  · norm_num [pt31]
    exact x
  · norm_num [pt31]
    exact y

lemma atPt32 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt32 pt32_valid ?_ ?_ ?_
  · intro h
    rcases pt32_ex hp h with rfl
    · exact ⟨1,1,[⟨1,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_1⟩
  · norm_num [pt32]
    exact x
  · norm_num [pt32]
    exact y

lemma atPt33 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt33 pt33_valid ?_ ?_ ?_
  · intro h
    rcases pt33_ex hp h with rfl | rfl | rfl
    · exact ⟨1,2,[⟨1,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_2⟩
    · exact ⟨1,2,[⟨1,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_1_2⟩
    · exact ⟨1,2,[⟨1,2,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_2⟩
  · norm_num [pt33]
    exact x
  · norm_num [pt33]
    exact y

lemma atPt34 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 1) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt34 pt34_valid ?_ ?_ ?_
  · intro h
    rcases pt34_ex hp h with rfl | rfl | rfl
    · exact ⟨1,3,[⟨1,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_1_3⟩
    · exact ⟨1,3,[⟨1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_1_3⟩
    · exact ⟨1,3,[⟨1,3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_3⟩
  · norm_num [pt34]
    exact x
  · norm_num [pt34]
    exact y

lemma atPt35 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt35 pt35_valid ?_ ?_ ?_
  · intro h
    rcases pt35_ex hp h with rfl | rfl
    · exact ⟨2,4,[⟨2,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_4⟩
    · exact ⟨2,8,[⟨2,-3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_2_8⟩
  · norm_num [pt35]
    exact x
  · norm_num [pt35]
    exact y

lemma atPt36 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt36 pt36_valid ?_ ?_ ?_
  · intro h
    rcases pt36_ex hp h with rfl | rfl
    · exact ⟨2,5,[⟨2,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_5⟩
    · exact ⟨2,17,[⟨2,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_2_17⟩
  · norm_num [pt36]
    exact x
  · norm_num [pt36]
    exact y

lemma atPt37 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt37 pt37_valid ?_ ?_ ?_
  · intro h
    rcases pt37_ex hp h with rfl
    · exact ⟨2,6,[⟨2,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_6⟩
  · norm_num [pt37]
    exact x
  · norm_num [pt37]
    exact y

lemma atPt38 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt38 pt38_valid ?_ ?_ ?_
  · intro h
    rcases pt38_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨2,0,[⟨2,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_0⟩
    · exact ⟨2,0,[⟨2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_2_0⟩
    · exact ⟨2,0,[⟨2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_37_2_0⟩
    · exact ⟨2,0,[⟨2,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_43_2_0⟩
  · norm_num [pt38]
    exact x
  · norm_num [pt38]
    exact y

lemma atPt39 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt39 pt39_valid ?_ ?_ ?_
  · intro h
    rcases pt39_ex hp h with rfl | rfl
    · exact ⟨2,1,[⟨2,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_1⟩
    · exact ⟨2,1,[⟨2,1,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_2_1⟩
  · norm_num [pt39]
    exact x
  · norm_num [pt39]
    exact y

lemma atPt40 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt40 pt40_valid ?_ ?_ ?_
  · intro h
    rcases pt40_ex hp h with rfl
    · exact ⟨2,2,[⟨2,2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_2⟩
  · norm_num [pt40]
    exact x
  · norm_num [pt40]
    exact y

lemma atPt41 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 2) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt41 pt41_valid ?_ ?_ ?_
  · intro h
    rcases pt41_ex hp h with rfl
    · exact ⟨2,3,[⟨2,3,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_2_3⟩
  · norm_num [pt41]
    exact x
  · norm_num [pt41]
    exact y

lemma atPt42 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = -3) : Out X Y p := by
  refine dispatch hp gap le eq pt42 pt42_valid ?_ ?_ ?_
  · intro h
    rcases pt42_ex hp h with rfl | rfl
    · exact ⟨3,4,[⟨3,-3,1,false,2⟩,⟨16,19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_4⟩
    · exact ⟨3,8,[⟨3,-3,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_8⟩
  · norm_num [pt42]
    exact x
  · norm_num [pt42]
    exact y

lemma atPt43 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = -2) : Out X Y p := by
  refine dispatch hp gap le eq pt43 pt43_valid ?_ ?_ ?_
  · intro h
    rcases pt43_ex hp h with rfl | rfl | rfl
    · exact ⟨3,5,[⟨3,-2,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_5⟩
    · exact ⟨3,9,[⟨3,-2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_9⟩
    · exact ⟨3,21,[⟨3,-2,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_3_21⟩
  · norm_num [pt43]
    exact x
  · norm_num [pt43]
    exact y

lemma atPt44 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = -1) : Out X Y p := by
  refine dispatch hp gap le eq pt44 pt44_valid ?_ ?_ ?_
  · intro h
    rcases pt44_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨3,6,[⟨3,-1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_6⟩
    · exact ⟨3,10,[⟨3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_10⟩
    · exact ⟨3,12,[⟨3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_3_12⟩
    · exact ⟨3,60,[⟨3,-1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_61_3_60⟩
  · norm_num [pt44]
    exact x
  · norm_num [pt44]
    exact y

lemma atPt45 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 0) : Out X Y p := by
  refine dispatch hp gap le eq pt45 pt45_valid ?_ ?_ ?_
  · intro h
    rcases pt45_ex hp h with rfl | rfl | rfl
    · exact ⟨3,0,[⟨3,0,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_0⟩
    · exact ⟨3,0,[⟨3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_23_3_0⟩
    · exact ⟨3,0,[⟨3,0,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_79_3_0⟩
  · norm_num [pt45]
    exact x
  · norm_num [pt45]
    exact y

lemma atPt46 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 1) : Out X Y p := by
  refine dispatch hp gap le eq pt46 pt46_valid ?_ ?_ ?_
  · intro h
    rcases pt46_ex hp h with rfl | rfl | rfl | rfl
    · exact ⟨3,1,[⟨3,1,1,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_1⟩
    · exact ⟨3,1,[⟨3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_1⟩
    · exact ⟨3,1,[⟨3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_3_1⟩
    · exact ⟨3,1,[⟨3,1,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_3_1⟩
  · norm_num [pt46]
    exact x
  · norm_num [pt46]
    exact y

lemma atPt47 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 2) : Out X Y p := by
  refine dispatch hp gap le eq pt47 pt47_valid ?_ ?_ ?_
  · intro h
    rcases pt47_ex hp h with rfl | rfl | rfl
    · exact ⟨3,2,[⟨3,2,1,false,3⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_2⟩
    · exact ⟨3,2,[⟨3,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_3_2⟩
    · exact ⟨3,2,[⟨3,2,1,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_3_2⟩
  · norm_num [pt47]
    exact x
  · norm_num [pt47]
    exact y

lemma atPt48 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : (X : ZMod p) = 3) (y : (Y : ZMod p) = 3) : Out X Y p := by
  refine dispatch hp gap le eq pt48 pt48_valid ?_ ?_ ?_
  · intro h
    rcases pt48_ex hp h with rfl
    · exact ⟨3,3,[⟨3,3,1,false,3⟩,⟨8,-13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_3⟩
  · norm_num [pt48]
    exact x
  · norm_num [pt48]
    exact y

lemma atPt49 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 3*(X : ZMod p) = 16) (y : 3*(Y : ZMod p) = 19) : Out X Y p := by
  refine dispatch hp gap le eq pt49 pt49_valid ?_ ?_ ?_
  · intro h
    rcases pt49_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3,4,[⟨3,-3,1,false,2⟩,⟨16,19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_4⟩
    · exact ⟨9,10,[⟨-2,-1,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_9_10⟩
    · exact ⟨1,2,[⟨1,2,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_2⟩
    · exact ⟨11,12,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_11_12⟩
    · exact ⟨18,0,[⟨-1,0,1,false,1⟩,⟨16,19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_18_0⟩
    · exact ⟨15,16,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_15_16⟩
    · exact ⟨26,27,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_26_27⟩
    · exact ⟨19,20,[⟨16,19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_41_19_20⟩
    · exact ⟨93,94,[⟨16,19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_263_93_94⟩
    · exact ⟨7974,7975,[⟨16,19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11953_7974_7975⟩
  · norm_num [pt49]
    exact x
  · norm_num [pt49]
    exact y

lemma atPt50 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 3*(X : ZMod p) = -16) (y : 3*(Y : ZMod p) = -19) : Out X Y p := by
  refine dispatch hp gap le eq pt50 pt50_valid ?_ ?_ ?_
  · intro h
    rcases pt50_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4,3,[⟨-3,3,1,false,2⟩,⟨-16,-19,3,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_3⟩
    · exact ⟨2,1,[⟨2,1,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_2_1⟩
    · exact ⟨12,11,[⟨-1,-2,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_11⟩
    · exact ⟨6,5,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_17_6_5⟩
    · exact ⟨1,0,[⟨1,0,1,false,1⟩,⟨-16,-19,3,false,2⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_19_1_0⟩
    · exact ⟨14,13,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_14_13⟩
    · exact ⟨5,4,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_5_4⟩
    · exact ⟨22,21,[⟨-16,-19,3,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_41_22_21⟩
    · exact ⟨170,169,[⟨-16,-19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_263_170_169⟩
    · exact ⟨3979,3978,[⟨-16,-19,3,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11953_3979_3978⟩
  · norm_num [pt50]
    exact x
  · norm_num [pt50]
    exact y

lemma atPt51 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 5*(X : ZMod p) = -8) (y : 5*(Y : ZMod p) = 13) : Out X Y p := by
  refine dispatch hp gap le eq pt51 pt51_valid ?_ ?_ ?_
  · intro h
    rcases pt51_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4,4,[⟨-3,-3,1,false,3⟩,⟨-8,13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_4_4⟩
    · exact ⟨5,7,[⟨-8,13,5,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_11_5_7⟩
    · exact ⟨1,0,[⟨1,0,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_1_0⟩
    · exact ⟨12,6,[⟨-8,13,5,true,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_17_12_6⟩
    · exact ⟨6,14,[⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_19_6_14⟩
    · exact ⟨3,21,[⟨3,-2,1,false,2⟩,⟨-8,13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_3_21⟩
    · exact ⟨10,20,[⟨-8,13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_10_20⟩
    · exact ⟨17,15,[⟨-8,13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_17_15⟩
    · exact ⟨22,38,[⟨-8,13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_22_38⟩
    · exact ⟨108,30,[⟨-8,13,5,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_137_108_30⟩
  · norm_num [pt51]
    exact x
  · norm_num [pt51]
    exact y

lemma atPt52 {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9)))
    (x : 5*(X : ZMod p) = 8) (y : 5*(Y : ZMod p) = -13) : Out X Y p := by
  refine dispatch hp gap le eq pt52 pt52_valid ?_ ?_ ?_
  · intro h
    rcases pt52_ex hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3,3,[⟨3,3,1,false,3⟩,⟨8,-13,5,false,4⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_7_3_3⟩
    · exact ⟨6,4,[⟨8,-13,5,true,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_11_6_4⟩
    · exact ⟨12,0,[⟨-1,0,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_13_12_0⟩
    · exact ⟨5,11,[⟨8,-13,5,true,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_17_5_11⟩
    · exact ⟨13,5,[⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_19_13_5⟩
    · exact ⟨20,2,[⟨-3,2,1,false,2⟩,⟨8,-13,5,false,2⟩],3,by decide +kernel,by decide +kernel,by decide +kernel,job_23_20_2⟩
    · exact ⟨19,9,[⟨8,-13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_29_19_9⟩
    · exact ⟨14,16,[⟨8,-13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_31_14_16⟩
    · exact ⟨37,21,[⟨8,-13,5,false,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_59_37_21⟩
    · exact ⟨29,107,[⟨8,-13,5,true,1⟩],0,by decide +kernel,by decide +kernel,by decide +kernel,job_137_29_107⟩
  · norm_num [pt52]
    exact x
  · norm_num [pt52]
    exact y

end OMA.Exc

namespace OMA.Exc
open Finset

def adj (k t : ℕ) : List ℕ :=
  (List.range 48).filter (fun j => (j != k) && t.testBit (max k j * (max k j + 1) / 2 + min k j))

def diag (k t : ℕ) : Bool := t.testBit (k * (k + 1) / 2 + k)

private lemma maskFiltered (n : ℕ) (b : ℕ → Bool) (U : ℕ → ℤ) :
    (∏ j ∈ range n, if b j then U j else (1 : ℤ)) =
      (((List.range n).filter b).map U).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, List.range_succ, List.filter_append, List.map_append,
      List.prod_append]
    cases h : b n <;> simp [h]

private lemma twoTriangles (f : ℕ → ℕ → ℤ) (n : ℕ) (hd : ∀ i < n, f i i = 1) :
    (∏ i ∈ range n, ∏ j ∈ range (i+1), f j i * f i j) =
      ∏ i ∈ range n, ∏ j ∈ range n, f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hg : (∏ i ∈ range n, ∏ j ∈ range (n+1), f i j) =
        (∏ i ∈ range n, ∏ j ∈ range n, f i j) * ∏ i ∈ range n, f i n := by
      simp only [prod_range_succ, prod_mul_distrib]
    rw [prod_range_succ, ih (fun i hi => hd i (Nat.lt_succ_of_lt hi)),
      prod_range_succ (fun i => ∏ j ∈ range (n+1), f i j) n, hg]
    rw [prod_range_succ, prod_range_succ, hd n (Nat.lt_succ_self n), mul_one,
      mul_one, mul_one, prod_mul_distrib, mul_assoc]

private def NeighborSquare (p : ℕ) (x : ℤ) : Prop :=
  ∃ z : ℤ, z.gcd p = 1 ∧ x ≡ z^2 [ZMOD (p : ℤ)]

private lemma NeighborSquare.one (p : ℕ) : NeighborSquare p 1 :=
  ⟨1, by simp, by rw [one_pow]⟩

private lemma NeighborSquare.pow {p : ℕ} {x : ℤ} (hx : NeighborSquare p x) (n : ℕ) :
    NeighborSquare p (x^n) := by
  obtain ⟨z, hz, he⟩ := hx
  refine ⟨z^n, ?_, ?_⟩
  · change Nat.Coprime (z^n).natAbs (p:ℤ).natAbs
    rw [Int.natAbs_pow]
    exact Nat.Coprime.pow_left n hz
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact he.pow n

private lemma NeighborSquare.prod (p n : ℕ) (f : ℕ → ℤ)
    (h : ∀ i < n, NeighborSquare p (f i)) : NeighborSquare p (∏ i ∈ range n, f i) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty]
    exact NeighborSquare.one p
  | succ n ih =>
    rw [prod_range_succ]
    obtain ⟨r, hr, er⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨s, hs, es⟩ := h n (Nat.lt_succ_self n)
    refine ⟨r*s, ?_, ?_⟩
    · change Nat.Coprime (r*s).natAbs (p:ℤ).natAbs
      rw [Int.natAbs_mul]
      exact Nat.Coprime.mul_left hr hs
    · rw [mul_pow]
      exact er.mul es

private lemma NeighborSquare.mul_square {p : ℕ} {x u : ℤ} (hx : NeighborSquare p x)
    (hu : u.gcd p = 1) : NeighborSquare p (x*u^2) := by
  obtain ⟨v, hv, he⟩ := hx
  refine ⟨v*u, ?_, ?_⟩
  · change Nat.Coprime (v*u).natAbs (p:ℤ).natAbs
    rw [Int.natAbs_mul]
    exact Nat.Coprime.mul_left hv hu
  · rw [mul_pow]
    exact he.mul_right _

private lemma sameSign (m : ℕ) : (-1:ℤ)^(m*m) = (-1:ℤ)^m :=
  neg_one_pow_congr (by simp [Nat.even_mul])

lemma manyMask {p : ℕ} [Fact p.Prime] (t : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ)
    (hu : ∀ i < 48, (U i).gcd p = 1)
    (kn : ∀ i < 48, I i ≠ 0 → (∀ j ∈ adj i t, I j = 0) ∧
      ∃ v : ℤ, v.gcd p = 1 ∧
        ((if diag i t then -1 else 1)*((adj i t).map U).prod) % p = v^2 % p) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = z^2 % p := by
  let hit := fun i j : ℕ => (j != i) && t.testBit (max i j * (max i j + 1) / 2 + min i j)
  let f := fun i j : ℕ => (if hit i j then U j else (1:ℤ)) ^ I i
  let a := fun i : ℕ => if diag i t then (-1:ℤ) else 1
  let u := fun i : ℕ => if diag i t then U i else 1
  let G := fun i j : ℕ => if t.testBit (i*(i+1)/2+j) then
    (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)
  have hd (i : ℕ) (_ : i < 48) : f i i = 1 := by simp [f, hit]
  have mainDiag (i : ℕ) : G i i = (a i*u i^2)^I i := by
    change (if diag i t then (-1:ℤ)^(I i*I i)*U i^(I i)*U i^(I i) else 1) = _
    by_cases h : diag i t
    · simp only [if_pos h, a, u, sameSign, mul_pow, pow_two, mul_assoc]
    · simp [a, u, h]
  have he : (∏ i ∈ range 48, ∏ j ∈ range (i+1), G i j) =
      ∏ i ∈ range 48, (a i*u i^2)^I i * (∏ j ∈ range 48, f i j) := by
    rw [prod_mul_distrib, ← twoTriangles f 48 hd, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h' : i < 48 := mem_range.mp hi
    rw [prod_range_succ, prod_range_succ, mainDiag, hd i h', mul_one, mul_one, mul_comm]
    apply congrArg fun z => (a i*u i^2)^I i * z
    refine prod_congr rfl fun j hj => ?_
    have hji : j < i := mem_range.mp hj
    have e : hit i j = t.testBit (i*(i+1)/2+j) := by
      simp [hit, max_eq_left hji.le, min_eq_right hji.le, ne_of_lt hji]
    have e' : hit j i = hit i j := by
      rw [e]
      simp [hit, max_eq_right hji.le, min_eq_left hji.le, ne_of_gt hji]
    unfold G
    rw [← e]
    by_cases hh : hit i j
    · have h0 : I i * I j = 0 := by
        by_cases h : I i = 0
        · rw [h, zero_mul]
        have hj' : j ∈ adj i t :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (lt_trans hji h'), hh⟩
        rw [(kn i h' h).1 j hj', mul_zero]
      simp [f, e', hh, h0]
    · simp [f, e', hh]
  change NeighborSquare p (∏ i ∈ range 48, ∏ j ∈ range (i+1), G i j)
  rw [he]
  apply NeighborSquare.prod
  intro i hi
  unfold f
  rw [prod_pow, maskFiltered, ← mul_pow]
  by_cases h : I i = 0
  · rw [h, pow_zero]
    exact NeighborSquare.one p
  · apply NeighborSquare.pow
    rw [mul_right_comm]
    apply NeighborSquare.mul_square (show NeighborSquare p
      (a i*((adj i t).map U).prod) from (kn i hi h).2)
    unfold u
    split
    · exact hu i hi
    · simp

lemma scaleNeighbors {p : ℕ} [Fact p.Prime]
    (U : ℕ → ℤ) (g : ℕ → ZMod p) (s : ZMod p) (l : List ℕ)
    (hv : ∀ j ∈ l, g j = s * (U j : ZMod p) ∧ (U j : ZMod p) ≠ 0) :
    (l.map g).prod = s^l.length * ((l.map U).prod : ZMod p) ∧
      ((l.map U).prod : ZMod p) ≠ 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨a, b⟩ := hv j List.mem_cons_self
    obtain ⟨c, d⟩ := ih (fun i h => hv i (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.prod_cons, Int.cast_mul, List.length_cons]
    refine ⟨?_, mul_ne_zero b d⟩
    rw [a, c, pow_succ]
    ac_rfl

lemma liftMaskSquare {p : ℕ} [Fact p.Prime] (A : ℤ) (ha : (A : ZMod p) ≠ 0)
    (s : ZMod p) (hs : s ≠ 0) (n : ℕ)
    (hsq : ∃ w : ZMod p, s^(n%2) * (s^n * (A : ZMod p)) = w^2) :
    ∃ z : ℤ, z.gcd p = 1 ∧ A % p = z^2 % p := by
  obtain ⟨w, hw⟩ := hsq
  let r := w / s^((n+1)/2)
  have hr : r^2 = (A : ZMod p) := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hs)), ← hw, ← pow_mul,
      show (n+1)/2*2 = n%2 + n by omega, pow_add]
    ac_rfl
  have rn : r ≠ 0 := by
    intro h
    exact ha (by rw [← hr, h, sq, zero_mul])
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

def grid {K : Type} [Field K] (s x y : K) : List K :=
  [2*s, 3*s, 5*s, 7*s, x,
    y, x - s, x + s, y - s, y + s,
    y - x, x + y, x - 2*s, x + 2*s, y - 2*s,
    y + 2*s, y - x - s, y + s - x, x + y - s, x + y + s,
    x - 3*s, x + 3*s, y - 3*s, y - x - 2*s, y + 2*s - x,
    x + y - 2*s, x + y + 2*s, 2*x + y, 4*x - y, 2*x + y - s,
    2*x + y + s, 2*y - x - s, 2*y + s - x, 2*x + s - y, 2*x - y - s,
    x + y - 3*s, x + y + 3*s, y - x - 3*s, 2*x + y - 3*s, 2*x + y + 3*s,
    2*y - x - 3*s, 2*y + 3*s - x, 2*x + 3*s - y, 4*x + 9*s - y, 4*x - y - 9*s,
    2*y - x, 2*x + 2*s - y, 2*x - y - 2*s]

def testAt {K : Type} [Field K] (s x t : K) (j : ℕ) : K :=
  (grid s (s*x) t).getD j s

def sqTest {K : Type} [Field K] (s : K) (g : ℕ → K) (l : List ℕ) (b : Bool) : Prop :=
  ∃ w : K, s^(l.length % 2) * ((if b then -1 else 1) * (l.map g).prod) = w^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma scaled {K : Type} [Field K] {X Y : ℕ} (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (s : K) (i : ℕ) :
    testAt s (X:K) (s*(Y:K)) i = s*(((vals X Y).getD i 1 : ℕ) : K) := by
  have ht : (vals X Y).map (fun a : ℕ => s * (a : K)) = grid s (s*(X:K)) (s*(Y:K)) := by
    simp (disch := omega) only [vals, grid, List.map_cons, List.map_nil, Nat.cast_add,
      Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_add, mul_sub, mul_one]
    simp only [List.cons.injEq]
    repeat' first | constructor | ring
  have q := getMapped (fun a : ℕ => s * (a : K)) (vals X Y) i
  rw [ht, Nat.cast_one, mul_one] at q
  exact q


def Isolated {K : Type} [Field K] (x y : K) (i : ℕ) : Prop :=
  ∃ s : K, s ≠ 0 ∧ ∀ t ∈ ([maskA, maskB] : List ℕ),
    (∀ j ∈ adj i t, testAt s x (s*y) j ≠ 0) ∧ sqTest s (testAt s x (s*y)) (adj i t) (diag i t)

lemma connect {X Y p : ℕ} [Fact p.Prime] (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X)
    (h : ∀ i < 48, testAt (1 : ZMod p) X Y i = 0 → Isolated (X : ZMod p) Y i) :
    Out X Y p := by
  let L := fun i => (vals X Y).getD i 1
  let I := fun i => (L i).factorization p
  let A := fun i => ordCompl[p] (L i)
  let U := fun i => (A i : ℤ)
  have fac (i : ℕ) : L i = p^(I i) * A i := (Nat.ordProj_mul_ordCompl_eq_self (L i) p).symm
  have hz (i : ℕ) (hi : I i ≠ 0) : (L i : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact Classical.byContradiction fun nd => hi (Nat.factorization_eq_zero_of_not_dvd nd)
  refine ⟨1, I, U, 1, by decide, by simp, ?_, ?_⟩
  · intro i _
    refine ⟨A i, ?_, Nat.not_dvd_ordCompl (Fact.out : p.Prime) (positive_vals gap le i).ne', ?_⟩
    · rw [one_mul]
      exact fac i
    · simp [U]
  intro t ht
  apply manyMask
  · intro i _
    unfold U
    rw [Int.gcd_natCast_natCast]
    have pp : Nat.Prime p := Fact.out
    exact (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl pp
      (positive_vals gap le i).ne')).symm.gcd_eq_one
  intro i hi hn
  have hi0 : testAt (1 : ZMod p) X Y i = 0 := by
    have e := scaled gap le (1 : ZMod p) i
    simp only [one_mul] at e
    exact e.trans (hz i hn)
  obtain ⟨s, hs, hm⟩ := h i hi hi0
  obtain ⟨hnz, hsquare⟩ := hm t ht
  have hL (j : ℕ) (hj : j ∈ adj i t) : (L j : ZMod p) ≠ 0 := by
    intro h0
    apply hnz j hj
    rw [scaled gap le]
    exact mul_eq_zero.mpr (Or.inr h0)
  have hI (j : ℕ) (hj : j ∈ adj i t) : I j = 0 :=
    Classical.byContradiction fun e => hL j hj (hz j e)
  refine ⟨hI, ?_⟩
  have hv (j : ℕ) (hj : j ∈ adj i t) :
      testAt s X (s*Y) j = s * (U j : ZMod p) ∧ (U j : ZMod p) ≠ 0 := by
    have ea : A j = L j := by
      simpa only [hI j hj, pow_zero, one_mul] using (fac j).symm
    unfold U
    rw [Int.cast_natCast, ea]
    exact ⟨scaled gap le s j, hL j hj⟩
  obtain ⟨e, ne⟩ := scaleNeighbors U (testAt s X (s*Y)) s (adj i t) hv
  unfold sqTest at hsquare
  rw [e] at hsquare
  let a : ℤ := if diag i t then -1 else 1
  have ha : (a : ZMod p) = (if diag i t then -1 else 1) := by
    unfold a
    split <;> simp
  have nz : (a : ZMod p) ≠ 0 := by rw [ha]; split <;> simp
  have hn' : ((a*((adj i t).map U).prod : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]
    exact mul_ne_zero nz ne
  apply liftMaskSquare _ hn' s hs (adj i t).length
  obtain ⟨v, hv'⟩ := hsquare
  refine ⟨v, ?_⟩
  rw [Int.cast_mul, ha, ← hv']
  ac_rfl

end OMA.Exc

namespace OMA.Exc

def Rat {p : ℕ} (x y : ZMod p) : Prop :=
  (3*x=16 ∧ 3*y=19) ∨ (3*x= -16 ∧ 3*y= -19) ∨
  (5*x= -8 ∧ 5*y=13) ∨ (5*x=8 ∧ 5*y= -13)

private def ratCheck (p : ℕ) (x y : ℤ) : Bool :=
  let q := (p:ℤ)
  decide (((3*x)%q = 16%q ∧ (3*y)%q = 19%q) ∨
    ((3*x)%q = (-16)%q ∧ (3*y)%q = (-19)%q) ∨
    ((5*x)%q = (-8)%q ∧ (5*y)%q = 13%q) ∨
    ((5*x)%q = 8%q ∧ (5*y)%q = (-13)%q))

private lemma ratCheck_iff (p : ℕ) (x y : ℤ) :
    ratCheck p x y = true ↔ Rat (x : ZMod p) y := by
  simp only [ratCheck, decide_eq_true_eq, ← ZMod.intCast_eq_intCast_iff', Int.cast_ofNat,
    Int.cast_mul, Int.cast_neg, Rat]

private def awayCheck (p : ℕ) : Bool :=
  allDigits p fun x =>
    if F x % (p:ℤ) = 0 then true else
    let t := (4 * F x) % (p:ℤ)
    allDigits p fun y =>
      if F y % (p:ℤ) = t then
        ratCheck p x y || job p x y [] 1
      else true

set_option maxHeartbeats 3000000 in
private lemma away_small {p : ℕ} (sm : p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73) :
    awayCheck p = true := by
  rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma smallAway {X Y p : ℕ} [Fact p.Prime] (hp : 5 < p) (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (eq : F Y = 4*F X) (nx : ¬ (p:ℤ) ∣ F X)
    (nr : ¬ Rat (X : ZMod p) Y) (sm : p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73) :
    Out X Y p := by
  let x := X%p
  let y := Y%p
  have pp : 0 < p := by omega
  have hx : (X:ℤ) ≡ x [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast]
    exact (ZMod.natCast_mod X p).symm
  have hy : (Y:ℤ) ≡ y [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast]
    exact (ZMod.natCast_mod Y p).symm
  have hfx : F X ≡ F x [ZMOD (p:ℤ)] := by unfold F; gcongr
  have hfy : F Y ≡ F y [ZMOD (p:ℤ)] := by unfold F; gcongr
  have he : F y % (p:ℤ) = (4 * F x) % (p:ℤ) := by
    rw [eq] at hfy
    exact hfy.symm.trans (hfx.mul_left 4)
  have hn : F x % (p:ℤ) ≠ 0 :=
    fun hz => nx (hfx.dvd_iff.mpr (Int.dvd_of_emod_eq_zero hz))
  have h := allDigits_spec (away_small sm) (Nat.mod_lt X pp)
  change (if F x % (p:ℤ) = 0 then true else
    allDigits p fun z => if F z % (p:ℤ) = (4*F x) % (p:ℤ) then
      ratCheck p x z || job p x z [] 1 else true) = true at h
  rw [if_neg hn] at h
  have h' := allDigits_spec h (Nat.mod_lt Y pp)
  change (if F y % (p:ℤ) = (4*F x) % (p:ℤ) then
    ratCheck p x y || job p x y [] 1 else true) = true at h'
  rw [if_pos he] at h'
  rcases Bool.or_eq_true_iff.mp h' with hr | hg
  · apply False.elim
    apply nr
    simpa only [Int.cast_natCast, x, y, ZMod.natCast_mod] using (ratCheck_iff p x y).mp hr
  exact job_sound hp gap le eq hx hy hg

end OMA.Exc

namespace OMA.Exc.Sections

variable {K : Type} [Field K]

def F (x : K) := x*(x^2-1)*(x^2-4)*(x^2-9)
def G (x : K) := x*(x^2-4)*(x^2-16)*(x^2-36)

lemma double {x y : K} (h : F y = 4 * F x) : G (2*y) = 512 * F x := by
  calc
    _ = 128 * F y := by unfold F G; ring
    _ = _ := by rw [h]; ring

structure UnitsOK (K : Type) [Field K] : Prop where
  n2 : (2 : K) ≠ 0
  n3 : (3 : K) ≠ 0
  n5 : (5 : K) ≠ 0
  n7 : (7 : K) ≠ 0

structure Away (x : K) : Prop where
  plus3 : x+3 ≠ 0
  plus2 : x+2 ≠ 0
  plus1 : x+1 ≠ 0
  center : x ≠ 0
  minus1 : x-1 ≠ 0
  minus2 : x-2 ≠ 0
  minus3 : x-3 ≠ 0

lemma away {x : K} (hx : F x ≠ 0) : Away x := by
  rw [show F x = (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) by unfold F; ring] at hx
  simp only [mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := hx
  exact ⟨a,b,c,d,e,f,g⟩

structure Outside (x y : K) : Prop where
  unit : UnitsOK K
  curve : F y = 4 * F x
  X : Away x
  Y : Away y

  nonrat : ¬ ((3*x=16 ∧ 3*y=19) ∨ (3*x= -16 ∧ 3*y= -19) ∨
    (5*x= -8 ∧ 5*y=13) ∨ (5*x=8 ∧ 5*y= -13))
  ok : (21950398470 : K) ≠ 0

variable {x y : K}

lemma scalar (h : (21950398470 : K) ≠ 0) (a : ℕ)
    (hd : 21950398470^64 % a = 0) : (a : K) ≠ 0 := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hd
  have q := congrArg (fun z : ℕ => (z : K)) hu
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q
  intro hz
  rw [hz, zero_mul] at q
  exact pow_ne_zero 64 h q

lemma divideSquare {K : Type} [Field K] (a b c : K) (ha : a ≠ 0)
    (h : c^2 = a^2*b) : ∃ w : K, b = w^2 := by
  refine ⟨c/a, ?_⟩
  rw [div_pow, h, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]

lemma row01 (h : Outside x y) {P : Prop} (hu : 3*x-16 = 0) (hv : 3*y-19 = 0) : P := by
  exfalso
  apply h.nonrat
  left; constructor
  · linear_combination hu
  · linear_combination hv

lemma row02 (h : Outside x y) {P : Prop} (hu : 3*x+16 = 0) (hv : 3*y+19 = 0) : P := by
  exfalso
  apply h.nonrat
  right; left; constructor
  · linear_combination hu
  · linear_combination hv

lemma row03 (h : Outside x y) {P : Prop} (hu : 5*x+8 = 0) (hv : 5*y-13 = 0) : P := by
  exfalso
  apply h.nonrat
  right; right; left; constructor
  · linear_combination hu
  · linear_combination hv

lemma row04 (h : Outside x y) {P : Prop} (hu : 5*x-8 = 0) (hv : 5*y+13 = 0) : P := by
  exfalso
  apply h.nonrat
  right; right; right; constructor
  · linear_combination hu
  · linear_combination hv

set_option maxHeartbeats 1100000 in
lemma line10 (h : Outside x y) (hl : y-x = 0) : False := by
  have e : y = x := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 3*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n3 h.X.plus3) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : 3*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) = 0 := by
    calc
      _ = 4 * F x - F (x) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  exact (nz fac).elim

set_option maxHeartbeats 1100000 in
lemma line11 (h : Outside x y) (hl : x+y = 0) : False := by
  have e : y = -x := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 5*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n5 h.X.plus3) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : 5*(x+3)*(x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) = 0 := by
    calc
      _ = 4 * F x - F (-x) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  exact (nz fac).elim

set_option maxHeartbeats 1100000 in
lemma line16 (h : Outside x y) (hl : y-x-1 = 0) : False := by
  have e : y = x+1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) * ((3*x-16)) = 0 := by
    calc
      _ = 4 * F x - F (x+1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row01 h remn (by linear_combination remn + 3 * hl)

set_option maxHeartbeats 1100000 in
lemma line17 (h : Outside x y) (hl : y-x+1 = 0) : False := by
  have e : y = x-1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus2 h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) * ((3*x+16)) = 0 := by
    calc
      _ = 4 * F x - F (x-1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row02 h remn (by linear_combination remn + 3 * hl)

set_option maxHeartbeats 1100000 in
lemma line18 (h : Outside x y) (hl : x+y-1 = 0) : False := by
  have e : y = -x+1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus2 h.X.plus1) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+2)*(x+1)*x*(x-1)*(x-2)*(x-3) * ((5*x+8)) = 0 := by
    calc
      _ = 4 * F x - F (-x+1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row03 h remn (by linear_combination -remn + 5 * hl)

set_option maxHeartbeats 1100000 in
lemma line19 (h : Outside x y) (hl : x+y+1 = 0) : False := by
  have e : y = -x-1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1)*(x-2) * ((5*x-8)) = 0 := by
    calc
      _ = 4 * F x - F (-x-1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row04 h remn (by linear_combination -remn + 5 * hl)

set_option maxHeartbeats 2500000 in
lemma early (h : Outside x y) (d : K) (hd : d ≠ 0) (j : ℕ) (hj : j < 23) :
    testAt d x (d*y) j ≠ 0 := by
  intro he
  interval_cases j
  · change 2*d = 0 at he
    apply h.unit.n2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change 3*d = 0 at he
    apply h.unit.n3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change 5*d = 0 at he
    apply h.unit.n5
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change 7*d = 0 at he
    apply h.unit.n7
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) = 0 at he
    apply h.X.center
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) = 0 at he
    apply h.Y.center
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) - d = 0 at he
    apply h.X.minus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + d = 0 at he
    apply h.X.plus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - d = 0 at he
    apply h.Y.minus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) + d = 0 at he
    apply h.Y.plus1
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - (d*x) = 0 at he
    apply line10 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + (d*y) = 0 at he
    apply line11 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) - 2*d = 0 at he
    apply h.X.minus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + 2*d = 0 at he
    apply h.X.plus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - 2*d = 0 at he
    apply h.Y.minus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) + 2*d = 0 at he
    apply h.Y.plus2
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - (d*x) - d = 0 at he
    apply line16 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) + d - (d*x) = 0 at he
    apply line17 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + (d*y) - d = 0 at he
    apply line18 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + (d*y) + d = 0 at he
    apply line19 h
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) - 3*d = 0 at he
    apply h.X.minus3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*x) + 3*d = 0 at he
    apply h.X.plus3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he
  · change (d*y) - 3*d = 0 at he
    apply h.Y.minus3
    apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
    linear_combination he

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row05 (h : Outside x y) (q : 3*x^2-29*x+4 = 0) (hv : y-x-2 = 0) : Isolated x y 23 := by
  have he : 1*y = (x + 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (x + 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + (x + 2) - 1)*((1*x) + (x + 2) - 3*1)*(2*(1*x) + (x + 2) - 3*1)*(2*(1*x) + (x + 2) + 3*1)*(4*(1*x) + 9*1 - (x + 2))*(2*(1*x) - (x + 2) - 2*1) ≠ 0 := by
    have nc : (1537536 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 1537536 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1779*x - 16948) * hz + (-96066*x^5 + 34587*x^4 + 1178973*x^3 + 1072233*x^2 - 726979*x - 208796) * q
  obtain ⟨cross,n47⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n39⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n38⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n35⟩ := mul_ne_zero_iff.mp cross
  have n29 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 23 maskA = [1,4,7,18,35,38,39,43] by decide +kernel]
    rw [show diag 23 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 4 (by decide),small 7 (by decide),small 18 (by decide),n35,n38,n39,n43, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * (((1*x)) * (((1*x) + 1) * (((1*x) + (x + 2) - 1) * (((1*x) + (x + 2) - 3*1) * ((2*(1*x) + (x + 2) - 3*1) * ((2*(1*x) + (x + 2) + 3*1) * ((4*(1*x) + 9*1 - (x + 2)) * (1)))))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (6382*x - 890) nc ?_
      linear_combination (-108*x^5 - 1548*x^4 - 15465*x^3 - 147441*x^2 - 1404335*x + 198025) * q
  · rw [show adj 23 maskB = [0,12,18,29,35,38,39,43,47] by decide +kernel]
    rw [show diag 23 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 12 (by decide),small 18 (by decide),n29,n35,n38,n39,n43,n47, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((2*1) * (((1*x) - 2*1) * (((1*x) + (x + 2) - 1) * ((2*(1*x) + (x + 2) - 1) * (((1*x) + (x + 2) - 3*1) * ((2*(1*x) + (x + 2) - 3*1) * ((2*(1*x) + (x + 2) + 3*1) * ((4*(1*x) + 9*1 - (x + 2)) * ((2*(1*x) - (x + 2) - 2*1) * (1))))))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (18256*x - 2576) nc ?_
      linear_combination (-216*x^6 - 1656*x^5 - 13026*x^4 - 125738*x^3 - 1205770*x^2 - 11487438*x + 1658804) * q

set_option maxHeartbeats 1100000 in
lemma line23 (h : Outside x y) (hl : y-x-2 = 0) : Isolated x y 23 := by
  have e : y = x+2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1) * ((3*x^2-29*x+4)) = 0 := by
    calc
      _ = 4 * F x - F (x+2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row05 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row06 (h : Outside x y) (q : 3*x^2+29*x+4 = 0) (hv : y-x+2 = 0) : Isolated x y 24 := by
  have he : 1*y = (x - 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (x - 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + (x - 2) + 1)*((1*x) + (x - 2) + 3*1)*(2*(1*x) + (x - 2) - 3*1)*(2*(1*x) + (x - 2) + 3*1)*(4*(1*x) + 9*1 - (x - 2))*(4*(1*x) - (x - 2) - 9*1)*(2*(1*x) + 2*1 - (x - 2)) ≠ 0 := by
    have nc : (95327232 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 95327232 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-10425*x - 99316) * hz + (1688850*x^6 + 6800517*x^5 - 18497106*x^4 - 57146076*x^3 + 81886596*x^2 + 43290023*x - 14404852) * q
  obtain ⟨cross,n46⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n39⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n38⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n36⟩ := mul_ne_zero_iff.mp cross
  have n30 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 24 maskA = [0,1,4,13,18,19,21,39,43,44] by decide +kernel]
    rw [show diag 24 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 4 (by decide),small 13 (by decide),small 18 (by decide),small 19 (by decide),small 21 (by decide),n39,n43,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((3*1) * (((1*x)) * (((1*x) + 2*1) * (((1*x) + (x - 2) - 1) * (((1*x) + (x - 2) + 1) * (((1*x) + 3*1) * ((2*(1*x) + (x - 2) + 3*1) * ((4*(1*x) + 9*1 - (x - 2)) * ((4*(1*x) - (x - 2) - 9*1) * (1)))))))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (15596*x + 2212) nc ?_
      linear_combination (-216*x^6 + 1080*x^5 - 8778*x^4 + 92238*x^3 - 881778*x^2 + 8382794*x + 1223236) * q
  · rw [show adj 24 maskB = [0,13,19,30,36,38,39,44,46] by decide +kernel]
    rw [show diag 24 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 13 (by decide),small 19 (by decide),n30,n36,n38,n39,n44,n46, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((2*1) * (((1*x) + 2*1) * (((1*x) + (x - 2) + 1) * ((2*(1*x) + (x - 2) + 1) * (((1*x) + (x - 2) + 3*1) * ((2*(1*x) + (x - 2) - 3*1) * ((2*(1*x) + (x - 2) + 3*1) * ((4*(1*x) - (x - 2) - 9*1) * ((2*(1*x) + 2*1 - (x - 2)) * (1))))))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (18256*x + 2576) nc ?_
      linear_combination (-216*x^6 + 1656*x^5 - 13026*x^4 + 125738*x^3 - 1205770*x^2 + 11487438*x + 1658804) * q

set_option maxHeartbeats 1100000 in
lemma line24 (h : Outside x y) (hl : y-x+2 = 0) : Isolated x y 24 := by
  have e : y = x-2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus1 h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+1)*x*(x-1)*(x-2)*(x-3) * ((3*x^2+29*x+4)) = 0 := by
    calc
      _ = 4 * F x - F (x-2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row06 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row07 (h : Outside x y) (q : 5*x^2+11*x+44 = 0) (hv : y+x-2 = 0) : Isolated x y 25 := by
  have he : 1*y = (-x + 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x + 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + (-x + 2) + 3*1)*(4*(1*x) + 9*1 - (-x + 2))*(4*(1*x) - (-x + 2) - 9*1)*(2*(-x + 2) - (1*x))*(2*(1*x) - (-x + 2) - 2*1) ≠ 0 := by
    have nc : (4867365888 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 4867365888 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (3145*x + 30239) * hz + (141525*x^4 + 1266405*x^3 - 4280497*x^2 - 22633525*x + 106388492) * q
  obtain ⟨cross,n47⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n45⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  have n39 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 25 maskA = [0,1,2,4,6,13,15,21,39,43,44,45] by decide +kernel]
    rw [show diag 25 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 6 (by decide),small 13 (by decide),small 15 (by decide),small 21 (by decide),n39,n43,n44,n45, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((3*1) * ((5*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + 2*1) * (((-x + 2) + 2*1) * (((1*x) + 3*1) * ((2*(1*x) + (-x + 2) + 3*1) * ((4*(1*x) + 9*1 - (-x + 2)) * ((4*(1*x) - (-x + 2) - 9*1) * ((2*(-x + 2) - (1*x)) * (1)))))))))))))) = w^2
      have nc : (25 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 25 (by decide +kernel)
      refine divideSquare 25 _ (149184*x + 133056) nc ?_
      linear_combination (-281250*x^7 - 187500*x^6 + 10672500*x^5 - 5247000*x^4 - 140330850*x^3 + 274745220*x^2 + 785924496*x + 402361344) * q
  · rw [show adj 25 maskB = [1,6,8,15,21,39,47] by decide +kernel]
    rw [show diag 25 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 6 (by decide),small 8 (by decide),small 15 (by decide),small 21 (by decide),n39,n47, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((3*1) * (((1*x) - 1) * (((-x + 2) - 1) * (((-x + 2) + 2*1) * (((1*x) + 3*1) * ((2*(1*x) + (-x + 2) + 3*1) * ((2*(1*x) - (-x + 2) - 2*1) * (1))))))))) = w^2
      have nc : (25 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 25 (by decide +kernel)
      refine divideSquare 25 _ (1248*x - 1968) nc ?_
      linear_combination (-1125*x^4 + 1725*x^3 + 36105*x^2 - 105861*x + 77796) * q

set_option maxHeartbeats 1100000 in
lemma line25 (h : Outside x y) (hl : x+y-2 = 0) : Isolated x y 25 := by
  have e : y = -x+2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+1)*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus1 h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : (x+1)*x*(x-1)*(x-2)*(x-3) * ((5*x^2+11*x+44)) = 0 := by
    calc
      _ = 4 * F x - F (-x+2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row07 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row08 (h : Outside x y) (q : 5*x^2-11*x+44 = 0) (hv : y+x+2 = 0) : Isolated x y 26 := by
  have he : 1*y = (-x - 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x - 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + (-x - 2) - 3*1)*(4*(1*x) + 9*1 - (-x - 2))*(4*(1*x) - (-x - 2) - 9*1)*(2*(-x - 2) - (1*x))*(2*(1*x) + 2*1 - (-x - 2)) ≠ 0 := by
    have nc : (4867365888 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 4867365888 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (3145*x - 30239) * hz + (141525*x^4 - 1266405*x^3 - 4280497*x^2 + 22633525*x + 106388492) * q
  obtain ⟨cross,n46⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n45⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  have n38 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 26 maskA = [0,1,2,4,9,12,14,20,38,43,44,45] by decide +kernel]
    rw [show diag 26 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 9 (by decide),small 12 (by decide),small 14 (by decide),small 20 (by decide),n38,n43,n44,n45, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((3*1) * ((5*1) * (((1*x)) * (((-x - 2) + 1) * (((1*x) - 2*1) * (((-x - 2) - 2*1) * (((1*x) - 3*1) * ((2*(1*x) + (-x - 2) - 3*1) * ((4*(1*x) + 9*1 - (-x - 2)) * ((4*(1*x) - (-x - 2) - 9*1) * ((2*(-x - 2) - (1*x)) * (1)))))))))))))) = w^2
      have nc : (25 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 25 (by decide +kernel)
      refine divideSquare 25 _ (149184*x - 133056) nc ?_
      linear_combination (281250*x^7 - 187500*x^6 - 10672500*x^5 - 5247000*x^4 + 140330850*x^3 + 274745220*x^2 - 785924496*x + 402361344) * q
  · rw [show adj 26 maskB = [1,7,9,14,20,38,46] by decide +kernel]
    rw [show diag 26 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 7 (by decide),small 9 (by decide),small 14 (by decide),small 20 (by decide),n38,n46, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((3*1) * (((1*x) + 1) * (((-x - 2) + 1) * (((-x - 2) - 2*1) * (((1*x) - 3*1) * ((2*(1*x) + (-x - 2) - 3*1) * ((2*(1*x) + 2*1 - (-x - 2)) * (1))))))))) = w^2
      have nc : (25 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 25 (by decide +kernel)
      refine divideSquare 25 _ (1248*x + 1968) nc ?_
      linear_combination (-1125*x^4 - 1725*x^3 + 36105*x^2 + 105861*x + 77796) * q

set_option maxHeartbeats 1100000 in
lemma line26 (h : Outside x y) (hl : x+y+2 = 0) : Isolated x y 26 := by
  have e : y = -x-2 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : (x+3)*(x+2)*(x+1)*x*(x-1) * ((5*x^2-11*x+44)) = 0 := by
    calc
      _ = 4 * F x - F (-x-2) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row08 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row09 (h : Outside x y) (q : 11*x^2-9 = 0) (hv : y+2*x = 0) : Isolated x y 27 := by
  have he : 1*y = (-2*x) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 27 maskA = [0,3,12,13,20,21] by decide +kernel]
    rw [show diag 27 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 3 (by decide),small 12 (by decide),small 13 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((7*1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1)))))))) = w^2
      have nc : (11 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 11 (by decide +kernel)
      refine divideSquare 11 _ (210) nc ?_
      linear_combination (-154*x^2 + 1876) * q
  · rw [show adj 27 maskB = [0,3,12,13,20,21] by decide +kernel]
    rw [show diag 27 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 3 (by decide),small 12 (by decide),small 13 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((7*1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1)))))))) = w^2
      have nc : (11 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 11 (by decide +kernel)
      refine divideSquare 11 _ (210) nc ?_
      linear_combination (-154*x^2 + 1876) * q

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row10 (h : Outside x y) (q : x^2-2 = 0) (hv : y+2*x = 0) : Isolated x y 27 := by
  have he : 1*y = (-2*x) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 27 maskA = [0,3,12,13,20,21] by decide +kernel]
    rw [show diag 27 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 3 (by decide),small 12 (by decide),small 13 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((7*1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1)))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (14) nc ?_
      linear_combination (-14*x^2 + 154) * q
  · rw [show adj 27 maskB = [0,3,12,13,20,21] by decide +kernel]
    rw [show diag 27 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 3 (by decide),small 12 (by decide),small 13 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((7*1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1)))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (14) nc ?_
      linear_combination (-14*x^2 + 154) * q

set_option maxHeartbeats 1100000 in
lemma line27 (h : Outside x y) (hl : 2*x+y = 0) : Isolated x y 27 := by
  have e : y = -2*x := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.X.plus1) h.X.center) h.X.minus1)
  have fac : 2*2*3*(x+1)*x*(x-1) * ((11*x^2-9)*(x^2-2)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  rcases mul_eq_zero.mp remn with z | z
  · exact row09 h z (by linear_combination hl)
  · exact row10 h z (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row11 (h : Outside x y) (q : 13*x^2-7 = 0) (hv : y-4*x = 0) : Isolated x y 28 := by
  have he : 1*y = (4*x) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 28 maskA = [0,6,12,15,19] by decide +kernel]
    rw [show diag 28 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 6 (by decide),small 12 (by decide),small 15 (by decide),small 19 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((2*1) * (((1*x) - 1) * (((1*x) - 2*1) * (((4*x) + 2*1) * (((1*x) + (4*x) + 1) * (1))))))) = w^2
      have nc : (13 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 13 (by decide +kernel)
      refine divideSquare 13 _ (78*x - 6) nc ?_
      linear_combination (-520*x^2 + 1196*x + 188) * q
  · rw [show adj 28 maskB = [8,9,12,13,18,19,20,21] by decide +kernel]
    rw [show diag 28 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 8 (by decide),small 9 (by decide),small 12 (by decide),small 13 (by decide),small 18 (by decide),small 19 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * (((4*x) - 1) * (((4*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) + (4*x) - 1) * (((1*x) + (4*x) + 1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1)))))))))) = w^2
      have nc : (169 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 169 (by decide +kernel)
      refine divideSquare 169 _ (8910) nc ?_
      linear_combination (-878800*x^6 + 11041277*x^4 - 26864695*x^2 - 11194272) * q

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row12 (h : Outside x y) (q : 3*x^2-1 = 0) (hv : y-4*x = 0) : Isolated x y 28 := by
  have he : 1*y = (4*x) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 28 maskA = [0,6,12,15,19] by decide +kernel]
    rw [show diag 28 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 6 (by decide),small 12 (by decide),small 15 (by decide),small 19 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((2*1) * (((1*x) - 1) * (((1*x) - 2*1) * (((4*x) + 2*1) * (((1*x) + (4*x) + 1) * (1))))))) = w^2
      have nc : (3 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 3 (by decide +kernel)
      refine divideSquare 3 _ (6*x + 10) nc ?_
      linear_combination (-120*x^2 + 276*x - 28) * q
  · rw [show adj 28 maskB = [8,9,12,13,18,19,20,21] by decide +kernel]
    rw [show diag 28 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 8 (by decide),small 9 (by decide),small 12 (by decide),small 13 (by decide),small 18 (by decide),small 19 (by decide),small 20 (by decide),small 21 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * (((4*x) - 1) * (((4*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) + (4*x) - 1) * (((1*x) + (4*x) + 1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1)))))))))) = w^2
      have nc : (9 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 9 (by decide +kernel)
      refine divideSquare 9 _ (286) nc ?_
      linear_combination (-10800*x^6 + 137907*x^4 - 357249*x^2 - 78880) * q

set_option maxHeartbeats 1100000 in
lemma line28 (h : Outside x y) (hl : 4*x-y = 0) : Isolated x y 28 := by
  have e : y = 4*x := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*5*7*x*x*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.unit.n5) h.unit.n7) h.X.center) h.X.center) h.X.center)
  have fac : 2*2*3*5*7*x*x*x * ((13*x^2-7)*(3*x^2-1)) = 0 := by
    calc
      _ = F (4*x) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  rcases mul_eq_zero.mp remn with z | z
  · exact row11 h z (by linear_combination -hl)
  · exact row12 h z (by linear_combination -hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row13 (h : Outside x y) (q : 33*x^3-46*x^2-17*x-6 = 0) (hv : y+2*x-1 = 0) : Isolated x y 29 := by
  have he : 1*y = (-2*x + 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x + 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x + 1) - (1*x) - 2*1)*(2*(-2*x + 1) - (1*x) - 1)*((-2*x + 1) - (1*x) - 3*1)*(2*(-2*x + 1) - (1*x) - 3*1)*(4*(1*x) - (-2*x + 1) - 9*1) ≠ 0 := by
    have nc : (2304960 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 2304960 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (68277*x^2 - 95108*x - 41007) * hz + (-2793150*x^4 + 1859400*x^3 + 4382976*x^2 + 625624*x - 520850) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n40⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n37⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n31⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 29 maskA = [3,4,5,12,14,15,17,31,37,40,44] by decide +kernel]
    rw [show diag 29 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 3 (by decide),small 4 (by decide),small 5 (by decide),small 12 (by decide),small 14 (by decide),small 15 (by decide),small 17 (by decide),n31,n37,n40,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((7*1) * (((1*x)) * (((-2*x + 1)) * (((1*x) - 2*1) * (((-2*x + 1) - 2*1) * (((-2*x + 1) + 2*1) * (((-2*x + 1) + 1 - (1*x)) * ((2*(-2*x + 1) - (1*x) - 1) * (((-2*x + 1) - (1*x) - 3*1) * ((2*(-2*x + 1) - (1*x) - 3*1) * ((4*(1*x) - (-2*x + 1) - 9*1) * (1))))))))))))) = w^2
      have nc : (1331 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 1331 (by decide +kernel)
      refine divideSquare 1331 _ (25886*x^2 + 3430*x + 77196) nc ?_
      linear_combination (4058485200*x^7 - 15311557800*x^6 + 13616571892*x^5 + 6938832362*x^4 - 11863130202*x^3 + 1505126448*x^2 + 2229779412*x - 993203736) * q
  · rw [show adj 29 maskB = [1,2,4,12,13,14,15,17,20,23,31,40] by decide +kernel]
    rw [show diag 29 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 2 (by decide),small 4 (by decide),small 12 (by decide),small 13 (by decide),small 14 (by decide),small 15 (by decide),small 17 (by decide),small 20 (by decide),n23,n31,n40, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * ((5*1) * (((1*x)) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-2*x + 1) - 2*1) * (((-2*x + 1) + 2*1) * (((-2*x + 1) + 1 - (1*x)) * (((1*x) - 3*1) * (((-2*x + 1) - (1*x) - 2*1) * ((2*(-2*x + 1) - (1*x) - 1) * ((2*(-2*x + 1) - (1*x) - 3*1) * (1)))))))))))))) = w^2
      have nc : (1331 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 1331 (by decide +kernel)
      refine divideSquare 1331 _ (174160*x^2 - 33460*x - 41160) nc ?_
      linear_combination (-724729500*x^7 + 2130265500*x^6 + 3088126305*x^5 - 9148594620*x^4 - 143435985*x^3 + 3507912860*x^2 + 22061020*x - 282357600) * q

set_option maxHeartbeats 1100000 in
lemma line29 (h : Outside x y) (hl : 2*x+y-1 = 0) : Isolated x y 29 := by
  have e : y = -2*x+1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : 2*2*(x+1)*x*(x-1)*(x-2) * ((33*x^3-46*x^2-17*x-6)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x+1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row13 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row14 (h : Outside x y) (q : 33*x^3+46*x^2-17*x+6 = 0) (hv : y+2*x+1 = 0) : Isolated x y 30 := by
  have he : 1*y = (-2*x - 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x - 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x - 1) + 2*1 - (1*x))*(2*(-2*x - 1) + 1 - (1*x))*(2*(-2*x - 1) + 3*1 - (1*x))*(4*(1*x) + 9*1 - (-2*x - 1)) ≠ 0 := by
    have nc : (164640 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 164640 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-9768*x^2 - 14837*x + 3198) * hz + (-133200*x^3 - 194250*x^2 + 55328*x + 32770) * q
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n41⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n32⟩ := mul_ne_zero_iff.mp cross
  have n24 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 30 maskA = [1,4,7,15,16,20,43] by decide +kernel]
    rw [show diag 30 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 4 (by decide),small 7 (by decide),small 15 (by decide),small 16 (by decide),small 20 (by decide),n43, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((3*1) * (((1*x)) * (((1*x) + 1) * (((-2*x - 1) + 2*1) * (((-2*x - 1) - (1*x) - 1) * (((1*x) - 3*1) * ((4*(1*x) + 9*1 - (-2*x - 1)) * (1))))))))) = w^2
      have nc : (11 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 11 (by decide +kernel)
      refine divideSquare 11 _ (90*x^2 + 126*x + 72) nc ?_
      linear_combination (-396*x^3 + 618*x^2 + 1842*x + 864) * q
  · rw [show adj 30 maskB = [1,2,4,5,13,16,20,24,32,41] by decide +kernel]
    rw [show diag 30 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 2 (by decide),small 4 (by decide),small 5 (by decide),small 13 (by decide),small 16 (by decide),small 20 (by decide),n24,n32,n41, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * ((5*1) * (((1*x)) * (((-2*x - 1)) * (((1*x) + 2*1) * (((-2*x - 1) - (1*x) - 1) * (((1*x) - 3*1) * (((-2*x - 1) + 2*1 - (1*x)) * ((2*(-2*x - 1) + 1 - (1*x)) * ((2*(-2*x - 1) + 3*1 - (1*x)) * (1)))))))))))) = w^2
      have nc : (121 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 121 (by decide +kernel)
      refine divideSquare 121 _ (10050*x^2 - 4410*x + 3420) nc ?_
      linear_combination (2994750*x^5 - 4673625*x^4 - 12692790*x^3 - 379305*x^2 + 56670*x + 1949400) * q

set_option maxHeartbeats 1100000 in
lemma line30 (h : Outside x y) (hl : 2*x+y+1 = 0) : Isolated x y 30 := by
  have e : y = -2*x-1 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : 2*2*(x+2)*(x+1)*x*(x-1) * ((33*x^3+46*x^2-17*x+6)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x-1) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row14 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row15 (h : Outside x y) (q : 73*x^3-x^2-289*x+25 = 0) (hv : 2*y-x-1 = 0) : Isolated x y 31 := by
  have he : 2*y = (x + 1) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x + 1) j ≠ 0 := by
    have q0 := early h 2 hd j hj
    rw [he] at q0
    exact q0
  have cross : (2*(2*x) + (x + 1) - 2) ≠ 0 := by
    have nc : (4032 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 4032 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1825*x^2 + 340*x - 7157) * hz + (-125) * q
  have n29 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 31 maskA = [0,1,2,4,5,10,14,15,29] by decide +kernel]
    rw [show diag 31 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 5 (by decide),small 10 (by decide),small 14 (by decide),small 15 (by decide),n29, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((1) * ((2*2) * ((3*2) * ((5*2) * (((2*x)) * (((x + 1)) * (((x + 1) - (2*x)) * (((x + 1) - 2*2) * (((x + 1) + 2*2) * ((2*(2*x) + (x + 1) - 2) * (1))))))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (13920*x^2 - 6720*x + 2400) nc ?_
      linear_combination (350400*x^3 + 635520*x^2 - 1696320*x + 230400) * q
  · rw [show adj 31 maskB = [0,1,2,4,5,10,14,15,29] by decide +kernel]
    rw [show diag 31 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 5 (by decide),small 10 (by decide),small 14 (by decide),small 15 (by decide),n29, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((1) * ((2*2) * ((3*2) * ((5*2) * (((2*x)) * (((x + 1)) * (((x + 1) - (2*x)) * (((x + 1) - 2*2) * (((x + 1) + 2*2) * ((2*(2*x) + (x + 1) - 2) * (1))))))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (13920*x^2 - 6720*x + 2400) nc ?_
      linear_combination (350400*x^3 + 635520*x^2 - 1696320*x + 230400) * q

set_option maxHeartbeats 1100000 in
lemma line31 (h : Outside x y) (hl : 2*y-x-1 = 0) : Isolated x y 31 := by
  have e : 2*y = x+1 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3-x^2-289*x+25)) = 0 := by
    calc
      _ = 512 * F x - G (x+1) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row15 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row16 (h : Outside x y) (q : 73*x^3+x^2-289*x-25 = 0) (hv : 2*y-x+1 = 0) : Isolated x y 32 := by
  have he : 2*y = (x - 1) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x - 1) j ≠ 0 := by
    have q0 := early h 2 hd j hj
    rw [he] at q0
    exact q0
  have cross : (2*(2*x) + (x - 1) + 2) ≠ 0 := by
    have nc : (4032 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 4032 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1825*x^2 + 340*x + 7157) * hz + (125) * q
  have n30 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 32 maskA = [] by decide +kernel]
    rw [show diag 32 maskA = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩
  · rw [show adj 32 maskB = [0,1,2,4,5,10,14,15,30] by decide +kernel]
    rw [show diag 32 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 4 (by decide),small 5 (by decide),small 10 (by decide),small 14 (by decide),small 15 (by decide),n30, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((1) * ((2*2) * ((3*2) * ((5*2) * (((2*x)) * (((x - 1)) * (((x - 1) - (2*x)) * (((x - 1) - 2*2) * (((x - 1) + 2*2) * ((2*(2*x) + (x - 1) + 2) * (1))))))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (13920*x^2 + 6720*x + 2400) nc ?_
      linear_combination (350400*x^3 - 635520*x^2 - 1696320*x - 230400) * q

set_option maxHeartbeats 1100000 in
lemma line32 (h : Outside x y) (hl : 2*y-x+1 = 0) : Isolated x y 32 := by
  have e : 2*y = x-1 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3+x^2-289*x-25)) = 0 := by
    calc
      _ = 512 * F x - G (x-1) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row16 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row17 (h : Outside x y) (q : 31*x^3+50*x^2+x-30 = 0) (hv : y-2*x-1 = 0) : Isolated x y 33 := by
  have he : 1*y = (2*x + 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (2*x + 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(2*x + 1) + 3*1 - (1*x)) ≠ 0 := by
    have nc : (980 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 980 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (279*x^2 - 15*x + 34) * hz + (-27) * q
  have n41 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 33 maskA = [] by decide +kernel]
    rw [show diag 33 maskA = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩
  · rw [show adj 33 maskB = [0,3,4,7,14,15,20,41] by decide +kernel]
    rw [show diag 33 maskB = true by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 3 (by decide),small 4 (by decide),small 7 (by decide),small 14 (by decide),small 15 (by decide),small 20 (by decide),n41, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((-1) * ((2*1) * ((7*1) * (((1*x)) * (((1*x) + 1) * (((2*x + 1) - 2*1) * (((2*x + 1) + 2*1) * (((1*x) - 3*1) * ((2*(2*x + 1) + 3*1 - (1*x)) * (1)))))))))) = w^2
      have nc : (31 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 31 (by decide +kernel)
      refine divideSquare 31 _ (784*x^2 + 658*x - 210) nc ?_
      linear_combination (5208*x^3 - 4928*x^2 - 11018*x - 1470) * q

set_option maxHeartbeats 1100000 in
lemma line33 (h : Outside x y) (hl : 2*x-y+1 = 0) : Isolated x y 33 := by
  have e : y = 2*x+1 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+2)*(x+1)*x*(x-1) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus2) h.X.plus1) h.X.center) h.X.minus1)
  have fac : 2*2*(x+2)*(x+1)*x*(x-1) * ((31*x^3+50*x^2+x-30)) = 0 := by
    calc
      _ = F (2*x+1) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row17 h remn (by linear_combination -hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row18 (h : Outside x y) (q : 31*x^3-50*x^2+x+30 = 0) (hv : y-2*x+1 = 0) : Isolated x y 34 := by
  have he : 1*y = (2*x - 1) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (2*x - 1) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((1*x) + (2*x - 1) + 3*1)*(2*(2*x - 1) - (1*x) - 3*1)*(4*(1*x) + 9*1 - (2*x - 1)) ≠ 0 := by
    have nc : (34986000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 34986000 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-2979472*x^2 + 6541135*x - 4458537) * hz + (1730016*x^2 + 5912334*x - 13695590) * q
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n40⟩ := mul_ne_zero_iff.mp cross
  have n36 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 34 maskA = [5,12,15,18,36,43] by decide +kernel]
    rw [show diag 34 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 5 (by decide),small 12 (by decide),small 15 (by decide),small 18 (by decide),n36,n43, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * (((2*x - 1)) * (((1*x) - 2*1) * (((2*x - 1) + 2*1) * (((1*x) + (2*x - 1) - 1) * (((1*x) + (2*x - 1) + 3*1) * ((4*(1*x) + 9*1 - (2*x - 1)) * (1)))))))) = w^2
      have nc : (31 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 31 (by decide +kernel)
      refine divideSquare 31 _ (855*x^2 - 665*x - 730) nc ?_
      linear_combination (-2232*x^3 - 10296*x^2 + 30917*x + 20326) * q
  · rw [show adj 34 maskB = [0,3,4,5,6,13,20,40] by decide +kernel]
    rw [show diag 34 maskB = true by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 3 (by decide),small 4 (by decide),small 5 (by decide),small 6 (by decide),small 13 (by decide),small 20 (by decide),n40, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((-1) * ((2*1) * ((7*1) * (((1*x)) * (((2*x - 1)) * (((1*x) - 1) * (((1*x) + 2*1) * (((1*x) - 3*1) * ((2*(2*x - 1) - (1*x) - 3*1) * (1)))))))))) = w^2
      have nc : (31 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 31 (by decide +kernel)
      refine divideSquare 31 _ (98*x^2 + 406*x - 840) nc ?_
      linear_combination (2604*x^3 - 6650*x^2 - 10066*x + 23520) * q

set_option maxHeartbeats 1100000 in
lemma line34 (h : Outside x y) (hl : 2*x-y-1 = 0) : Isolated x y 34 := by
  have e : y = 2*x-1 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+1)*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus1) h.X.center) h.X.minus1) h.X.minus2)
  have fac : 2*2*(x+1)*x*(x-1)*(x-2) * ((31*x^3-50*x^2+x+30)) = 0 := by
    calc
      _ = F (2*x-1) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row18 h remn (by linear_combination -hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row19 (h : Outside x y) (q : 5*x^3+9*x^2+118*x-96 = 0) (hv : y+x-3 = 0) : Isolated x y 35 := by
  have he : 1*y = (-x + 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x + 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-x + 3) - (1*x) - 2*1)*(2*(1*x) + (-x + 3) + 3*1) ≠ 0 := by
    have nc : (141960 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 141960 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1565*x^2 - 3827*x - 37892) * hz + (-626*x - 3847) * q
  obtain ⟨cross,n39⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 35 maskA = [0,1,3,6,7,8,13,23,39] by decide +kernel]
    rw [show diag 35 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 3 (by decide),small 6 (by decide),small 7 (by decide),small 8 (by decide),small 13 (by decide),n23,n39, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((2*1) * ((3*1) * ((7*1) * (((1*x) - 1) * (((1*x) + 1) * (((-x + 3) - 1) * (((1*x) + 2*1) * (((-x + 3) - (1*x) - 2*1) * ((2*(1*x) + (-x + 3) + 3*1) * (1))))))))))) = w^2
      have nc : (5 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5 (by decide +kernel)
      refine divideSquare 5 _ (42*x^2 - 1386*x + 1092) nc ?_
      linear_combination (-420*x^3 - 1554*x^2 + 16422*x - 12684) * q
  · rw [show adj 35 maskB = [1,2,3,4,6,7,8,9,10,21,23,39] by decide +kernel]
    rw [show diag 35 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 2 (by decide),small 3 (by decide),small 4 (by decide),small 6 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide),small 10 (by decide),small 21 (by decide),n23,n39, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * ((5*1) * ((7*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + 1) * (((-x + 3) - 1) * (((-x + 3) + 1) * (((-x + 3) - (1*x)) * (((1*x) + 3*1) * (((-x + 3) - (1*x) - 2*1) * ((2*(1*x) + (-x + 3) + 3*1) * (1)))))))))))))) = w^2
      have nc : (25 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 25 (by decide +kernel)
      refine divideSquare 25 _ (10332*x^2 - 222516*x + 160272) nc ?_
      linear_combination (-52500*x^6 + 42000*x^5 + 2961525*x^4 - 8445570*x^3 - 65866689*x^2 + 413792442*x - 267574104) * q

set_option maxHeartbeats 1100000 in
lemma line35 (h : Outside x y) (hl : x+y-3 = 0) : Isolated x y 35 := by
  have e : y = -x+3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.center h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : x*(x-1)*(x-2)*(x-3) * ((5*x^3+9*x^2+118*x-96)) = 0 := by
    calc
      _ = 4 * F x - F (-x+3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row19 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row20 (h : Outside x y) (q : 5*x^3-9*x^2+118*x+96 = 0) (hv : y+x+3 = 0) : Isolated x y 36 := by
  have he : 1*y = (-x - 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-x - 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-x - 3) + 2*1 - (1*x))*(2*(1*x) - (-x - 3) - 1)*(2*(1*x) + (-x - 3) - 3*1) ≠ 0 := by
    have nc : (4542720 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 4542720 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (185125*x^2 - 473335*x + 4725328) * hz + (222150*x^2 - 1241857*x - 543346) * q
  obtain ⟨cross,n38⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n34⟩ := mul_ne_zero_iff.mp cross
  have n24 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 36 maskA = [0,2,7,8,9,12,14,20,34] by decide +kernel]
    rw [show diag 36 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide),small 12 (by decide),small 14 (by decide),small 20 (by decide),n34, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((2*1) * ((5*1) * (((1*x) + 1) * (((-x - 3) - 1) * (((-x - 3) + 1) * (((1*x) - 2*1) * (((-x - 3) - 2*1) * (((1*x) - 3*1) * ((2*(1*x) - (-x - 3) - 1) * (1))))))))))) = w^2
      have nc : (5 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5 (by decide +kernel)
      refine divideSquare 5 _ (516*x^2 + 108*x - 264) nc ?_
      linear_combination (150*x^4 + 1420*x^3 - 1034*x^2 + 248*x + 1976) * q
  · rw [show adj 36 maskB = [2,3,4,6,7,8,9,10,11,20,24,38] by decide +kernel]
    rw [show diag 36 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 2 (by decide),small 3 (by decide),small 4 (by decide),small 6 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide),small 10 (by decide),small 11 (by decide),small 20 (by decide),n24,n38, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((5*1) * ((7*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + 1) * (((-x - 3) - 1) * (((-x - 3) + 1) * (((-x - 3) - (1*x)) * (((1*x) + (-x - 3)) * (((1*x) - 3*1) * (((-x - 3) + 2*1 - (1*x)) * ((2*(1*x) + (-x - 3) - 3*1) * (1)))))))))))))) = w^2
      have nc : (25 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 25 (by decide +kernel)
      refine divideSquare 25 _ (10332*x^2 + 222516*x + 160272) nc ?_
      linear_combination (52500*x^6 + 42000*x^5 - 2961525*x^4 - 8445570*x^3 + 65866689*x^2 + 413792442*x + 267574104) * q

set_option maxHeartbeats 1100000 in
lemma line36 (h : Outside x y) (hl : x+y+3 = 0) : Isolated x y 36 := by
  have e : y = -x-3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : (x+3)*(x+2)*(x+1)*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h.X.plus3 h.X.plus2) h.X.plus1) h.X.center)
  have fac : (x+3)*(x+2)*(x+1)*x * ((5*x^3-9*x^2+118*x+96)) = 0 := by
    calc
      _ = 4 * F x - F (-x-3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row20 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row21 (h : Outside x y) (q : x^3-13*x^2-10*x-48 = 0) (hv : y-x-3 = 0) : Isolated x y 37 := by
  have he : 1*y = (x + 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (x + 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : (2*(1*x) + (x + 3) - 1) ≠ 0 := by
    have nc : (1280 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 1280 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (9*x^2 - 123*x - 8) * hz + (-27) * q
  have n29 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 37 maskA = [3,4,6,15,20,29] by decide +kernel]
    rw [show diag 37 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 3 (by decide),small 4 (by decide),small 6 (by decide),small 15 (by decide),small 20 (by decide),n29, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((7*1) * (((1*x)) * (((1*x) - 1) * (((x + 3) + 2*1) * (((1*x) - 3*1) * ((2*(1*x) + (x + 3) - 1) * (1)))))))) = w^2
      have nc : (1 : K) ≠ 0 := one_ne_zero
      refine divideSquare 1 _ (14*x^2 + 42*x + 84) nc ?_
      linear_combination (-21*x^2 - 112*x - 147) * q
  · rw [show adj 37 maskB = [] by decide +kernel]
    rw [show diag 37 maskB = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩

set_option maxHeartbeats 1100000 in
lemma line37 (h : Outside x y) (hl : y-x-3 = 0) : Isolated x y 37 := by
  have e : y = x+3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 3*(x+3)*(x+2)*(x+1)*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n3 h.X.plus3) h.X.plus2) h.X.plus1) h.X.center)
  have fac : 3*(x+3)*(x+2)*(x+1)*x * ((x^3-13*x^2-10*x-48)) = 0 := by
    calc
      _ = 4 * F x - F (x+3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row21 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row22 (h : Outside x y) (q : 11*x^3-46*x^2+65*x-18 = 0) (hv : y+2*x-3 = 0) : Isolated x y 38 := by
  have he : 1*y = (-2*x + 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x + 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x + 3) - (1*x) - 2*1)*((-2*x + 3) + 2*1 - (1*x))*((1*x) + (-2*x + 3) + 2*1)*((1*x) + (-2*x + 3) + 3*1)*(2*(-2*x + 3) + 3*1 - (1*x))*(2*(-2*x + 3) - (1*x))*(2*(1*x) + 2*1 - (-2*x + 3)) ≠ 0 := by
    have nc : (2576419831440 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 2576419831440 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-6764272141*x^2 + 25895576477*x - 30759918997) * hz + (553440447900*x^6 - 8797748935275*x^5 + 50964891100489*x^4 - 134266030059702*x^3 + 168815305183553*x^2 - 91684274370795*x + 13698829113570) * q
  obtain ⟨cross,n46⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n45⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n41⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n36⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n26⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n24⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 38 maskA = [1,2,5,6,8,11,13,14,15,16,17,23,26,45] by decide +kernel]
    rw [show diag 38 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 2 (by decide),small 5 (by decide),small 6 (by decide),small 8 (by decide),small 11 (by decide),small 13 (by decide),small 14 (by decide),small 15 (by decide),small 16 (by decide),small 17 (by decide),n23,n26,n45, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * ((5*1) * (((-2*x + 3)) * (((1*x) - 1) * (((-2*x + 3) - 1) * (((1*x) + (-2*x + 3)) * (((1*x) + 2*1) * (((-2*x + 3) - 2*1) * (((-2*x + 3) + 2*1) * (((-2*x + 3) - (1*x) - 1) * (((-2*x + 3) + 1 - (1*x)) * (((-2*x + 3) - (1*x) - 2*1) * (((1*x) + (-2*x + 3) + 2*1) * ((2*(-2*x + 3) - (1*x)) * (1)))))))))))))))) = w^2
      have nc : (14641 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 14641 (by decide +kernel)
      refine divideSquare 14641 _ (5470500*x^2 + 8701980*x - 3419640) nc ?_
      linear_combination (-631384340400*x^9 + 7482861076680*x^8 - 29550207600540*x^7 + 34734050571990*x^6 + 57082933463490*x^5 - 212168304994470*x^4 + 275201359475130*x^3 - 173544056645280*x^2 + 59394629255400*x - 8366582923200) * q
  · rw [show adj 38 maskB = [0,2,4,6,7,11,15,16,17,19,23,24,26,36,41,46] by decide +kernel]
    rw [show diag 38 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 6 (by decide),small 7 (by decide),small 11 (by decide),small 15 (by decide),small 16 (by decide),small 17 (by decide),small 19 (by decide),n23,n24,n26,n36,n41,n46, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((5*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + 1) * (((1*x) + (-2*x + 3)) * (((-2*x + 3) + 2*1) * (((-2*x + 3) - (1*x) - 1) * (((-2*x + 3) + 1 - (1*x)) * (((1*x) + (-2*x + 3) + 1) * (((-2*x + 3) - (1*x) - 2*1) * (((-2*x + 3) + 2*1 - (1*x)) * (((1*x) + (-2*x + 3) + 2*1) * (((1*x) + (-2*x + 3) + 3*1) * ((2*(-2*x + 3) + 3*1 - (1*x)) * ((2*(1*x) + 2*1 - (-2*x + 3)) * (1)))))))))))))))))) = w^2
      have nc : (161051 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 161051 (by decide +kernel)
      refine divideSquare 161051 _ (71424360*x^2 + 596926680*x - 209321280) nc ?_
      linear_combination (-76397505188400*x^11 + 1708873286509620*x^10 - 15407137135937250*x^9 + 71261606051793630*x^8 - 175573030481373800*x^7 + 203127476249562480*x^6 - 19341447934623650*x^5 - 197242342433050530*x^4 + 206675355793795900*x^3 - 69570360016776000*x^2 + 14430619631361600*x - 2434188792268800) * q

set_option maxHeartbeats 1100000 in
lemma line38 (h : Outside x y) (hl : 2*x+y-3 = 0) : Isolated x y 38 := by
  have e : y = -2*x+3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*x*(x-1)*(x-2)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.X.center) h.X.minus1) h.X.minus2) h.X.minus3)
  have fac : 2*2*3*x*(x-1)*(x-2)*(x-3) * ((11*x^3-46*x^2+65*x-18)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x+3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row22 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row23 (h : Outside x y) (q : 11*x^3+46*x^2+65*x+18 = 0) (hv : y+2*x+3 = 0) : Isolated x y 39 := by
  have he : 1*y = (-2*x - 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (-2*x - 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((-2*x - 3) - (1*x) - 2*1)*((-2*x - 3) + 2*1 - (1*x))*((1*x) + (-2*x - 3) - 2*1)*((1*x) + (-2*x - 3) - 3*1)*(2*(-2*x - 3) - (1*x) - 3*1)*(2*(-2*x - 3) - (1*x))*(2*(1*x) - (-2*x - 3) - 2*1) ≠ 0 := by
    have nc : (2576419831440 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 2576419831440 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (6764272141*x^2 + 25895576477*x + 30759918997) * hz + (-553440447900*x^6 - 8797748935275*x^5 - 50964891100489*x^4 - 134266030059702*x^3 - 168815305183553*x^2 - 91684274370795*x - 13698829113570) * q
  obtain ⟨cross,n47⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n45⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n40⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n35⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n25⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n24⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 39 maskA = [1,3,4,5,6,7,8,9,14,17,18,23,24,25,35,45] by decide +kernel]
    rw [show diag 39 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 3 (by decide),small 4 (by decide),small 5 (by decide),small 6 (by decide),small 7 (by decide),small 8 (by decide),small 9 (by decide),small 14 (by decide),small 17 (by decide),small 18 (by decide),n23,n24,n25,n35,n45, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * ((7*1) * (((1*x)) * (((-2*x - 3)) * (((1*x) - 1) * (((1*x) + 1) * (((-2*x - 3) - 1) * (((-2*x - 3) + 1) * (((-2*x - 3) - 2*1) * (((-2*x - 3) + 1 - (1*x)) * (((1*x) + (-2*x - 3) - 1) * (((-2*x - 3) - (1*x) - 2*1) * (((-2*x - 3) + 2*1 - (1*x)) * (((1*x) + (-2*x - 3) - 2*1) * (((1*x) + (-2*x - 3) - 3*1) * ((2*(-2*x - 3) - (1*x)) * (1)))))))))))))))))) = w^2
      have nc : (161051 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 161051 (by decide +kernel)
      refine divideSquare 161051 _ (647630256*x^2 + 1229940768*x + 330898176) nc ?_
      linear_combination (106956507263760*x^11 + 2319335654483232*x^10 + 20248403895129564*x^9 + 91077766576575240*x^8 + 222283730648513688*x^7 + 271260769632028176*x^6 + 71991984173145036*x^5 - 220346995176718872*x^4 - 291687683646341136*x^3 - 135608470186305312*x^2 - 2890660248782208*x + 6082977937784832) * q
  · rw [show adj 39 maskB = [0,2,4,6,7,11,14,16,17,18,23,24,25,35,40,47] by decide +kernel]
    rw [show diag 39 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 6 (by decide),small 7 (by decide),small 11 (by decide),small 14 (by decide),small 16 (by decide),small 17 (by decide),small 18 (by decide),n23,n24,n25,n35,n40,n47, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((5*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + 1) * (((1*x) + (-2*x - 3)) * (((-2*x - 3) - 2*1) * (((-2*x - 3) - (1*x) - 1) * (((-2*x - 3) + 1 - (1*x)) * (((1*x) + (-2*x - 3) - 1) * (((-2*x - 3) - (1*x) - 2*1) * (((-2*x - 3) + 2*1 - (1*x)) * (((1*x) + (-2*x - 3) - 2*1) * (((1*x) + (-2*x - 3) - 3*1) * ((2*(-2*x - 3) - (1*x) - 3*1) * ((2*(1*x) - (-2*x - 3) - 2*1) * (1)))))))))))))))))) = w^2
      have nc : (161051 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 161051 (by decide +kernel)
      refine divideSquare 161051 _ (71424360*x^2 - 596926680*x - 209321280) nc ?_
      linear_combination (-76397505188400*x^11 - 1708873286509620*x^10 - 15407137135937250*x^9 - 71261606051793630*x^8 - 175573030481373800*x^7 - 203127476249562480*x^6 - 19341447934623650*x^5 + 197242342433050530*x^4 + 206675355793795900*x^3 + 69570360016776000*x^2 + 14430619631361600*x + 2434188792268800) * q

set_option maxHeartbeats 1100000 in
lemma line39 (h : Outside x y) (hl : 2*x+y+3 = 0) : Isolated x y 39 := by
  have e : y = -2*x-3 := by linear_combination hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*(x+3)*(x+2)*(x+1)*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.X.plus3) h.X.plus2) h.X.plus1) h.X.center)
  have fac : 2*2*3*(x+3)*(x+2)*(x+1)*x * ((11*x^3+46*x^2+65*x+18)) = 0 := by
    calc
      _ = 4 * F x - F (-2*x-3) := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row23 h remn (by linear_combination hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row24 (h : Outside x y) (q : 73*x^3-3*x^2-313*x-45 = 0) (hv : 2*y-x-3 = 0) : Isolated x y 40 := by
  have he : 2*y = (x + 3) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x + 3) j ≠ 0 := by
    have q0 := early h 2 hd j hj
    rw [he] at q0
    exact q0
  have cross : (2*(2*x) + (x + 3) - 2)*(2*(2*x) - (x + 3) - 2)*(2*(2*x) + (x + 3) + 3*2)*(4*(2*x) + 9*2 - (x + 3)) ≠ 0 := by
    have nc : (416047104000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 416047104000 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (18854513*x^2 + 1017190812*x - 2244112733) * hz + (-135597525*x^3 - 7656751175*x^2 - 2564927359*x + 24416199795) * q
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n39⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n34⟩ := mul_ne_zero_iff.mp cross
  have n29 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 40 maskA = [0,4,10,12,13,15,18,29,43] by decide +kernel]
    rw [show diag 40 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 4 (by decide),small 10 (by decide),small 12 (by decide),small 13 (by decide),small 15 (by decide),small 18 (by decide),n29,n43, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((1) * ((2*2) * (((2*x)) * (((x + 3) - (2*x)) * (((2*x) - 2*2) * (((2*x) + 2*2) * (((x + 3) + 2*2) * (((2*x) + (x + 3) - 2) * ((2*(2*x) + (x + 3) - 2) * ((4*(2*x) + 9*2 - (x + 3)) * (1))))))))))) = w^2
      have nc : (5329 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 5329 (by decide +kernel)
      refine divideSquare 5329 _ (620160*x^2 + 1818240*x + 472320) nc ?_
      linear_combination (2614194240*x^5 + 17560291328*x^4 - 22278137664*x^3 - 127719268352*x^2 - 54576178944*x - 4957470720) * q
  · rw [show adj 40 maskB = [12,13,15,29,34,39] by decide +kernel]
    rw [show diag 40 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 12 (by decide),small 13 (by decide),small 15 (by decide),n29,n34,n39, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^0 * ((1) * (((2*x) - 2*2) * (((2*x) + 2*2) * (((x + 3) + 2*2) * ((2*(2*x) + (x + 3) - 2) * ((2*(2*x) - (x + 3) - 2) * ((2*(2*x) + (x + 3) + 3*2) * (1)))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (192*x^2 + 1344*x + 2880) nc ?_
      linear_combination (-21900*x^3 - 161500*x^2 + 1584*x + 412528) * q

set_option maxHeartbeats 1100000 in
lemma line40 (h : Outside x y) (hl : 2*y-x-3 = 0) : Isolated x y 40 := by
  have e : 2*y = x+3 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3-3*x^2-313*x-45)) = 0 := by
    calc
      _ = 512 * F x - G (x+3) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row24 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row25 (h : Outside x y) (q : 73*x^3+3*x^2-313*x+45 = 0) (hv : 2*y-x+3 = 0) : Isolated x y 41 := by
  have he : 2*y = (x - 3) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x - 3) j ≠ 0 := by
    have q0 := early h 2 hd j hj
    rw [he] at q0
    exact q0
  have cross : (2*(2*x) + (x - 3) + 2)*(2*(2*x) + 2 - (x - 3))*(2*(2*x) + (x - 3) - 3*2) ≠ 0 := by
    have nc : (22809600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 22809600 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-406172*x^2 + 6303*x + 1841027) * hz + (417300*x^2 - 162725*x - 1334147) * q
  obtain ⟨cross,n38⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n33⟩ := mul_ne_zero_iff.mp cross
  have n30 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 41 maskA = [] by decide +kernel]
    rw [show diag 41 maskA = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩
  · rw [show adj 41 maskB = [12,13,14,30,33,38] by decide +kernel]
    rw [show diag 41 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 12 (by decide),small 13 (by decide),small 14 (by decide),n30,n33,n38, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^0 * ((1) * (((2*x) - 2*2) * (((2*x) + 2*2) * (((x - 3) - 2*2) * ((2*(2*x) + (x - 3) + 2) * ((2*(2*x) + 2 - (x - 3)) * ((2*(2*x) + (x - 3) - 3*2) * (1)))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (192*x^2 - 1344*x + 2880) nc ?_
      linear_combination (-21900*x^3 + 161500*x^2 + 1584*x - 412528) * q

set_option maxHeartbeats 1100000 in
lemma line41 (h : Outside x y) (hl : 2*y-x+3 = 0) : Isolated x y 41 := by
  have e : 2*y = x-3 := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+3)*(x+1)*(x-1)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus3) h.X.plus1) h.X.minus1) h.X.minus3)
  have fac : 7*(x+3)*(x+1)*(x-1)*(x-3) * ((73*x^3+3*x^2-313*x+45)) = 0 := by
    calc
      _ = 512 * F x - G (x-3) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row25 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row26 (h : Outside x y) (q : 31*x^3+150*x^2+173*x+66 = 0) (hv : y-2*x-3 = 0) : Isolated x y 42 := by
  have he : 1*y = (2*x + 3) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (2*x + 3) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 42 maskA = [1,3,5,7,10,14,15,18] by decide +kernel]
    rw [show diag 42 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 3 (by decide),small 5 (by decide),small 7 (by decide),small 10 (by decide),small 14 (by decide),small 15 (by decide),small 18 (by decide), fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * ((7*1) * (((2*x + 3)) * (((1*x) + 1) * (((2*x + 3) - (1*x)) * (((2*x + 3) - 2*1) * (((2*x + 3) + 2*1) * (((1*x) + (2*x + 3) - 1) * (1)))))))))) = w^2
      have nc : (31 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 31 (by decide +kernel)
      refine divideSquare 31 _ (168*x^2 - 84*x + 126) nc ?_
      linear_combination (-15624*x^3 - 67620*x^2 - 91182*x - 27279) * q
  · rw [show adj 42 maskB = [] by decide +kernel]
    rw [show diag 42 maskB = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩

set_option maxHeartbeats 1100000 in
lemma line42 (h : Outside x y) (hl : 2*x-y+3 = 0) : Isolated x y 42 := by
  have e : y = 2*x+3 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+3)*(x+2)*(x+1)*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus3) h.X.plus2) h.X.plus1) h.X.center)
  have fac : 2*2*(x+3)*(x+2)*(x+1)*x * ((31*x^3+150*x^2+173*x+66)) = 0 := by
    calc
      _ = F (2*x+3) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row26 h remn (by linear_combination -hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row27 (h : Outside x y) (q : 39*x^3+240*x^2+491*x+330 = 0) (hv : y-4*x-9 = 0) : Isolated x y 43 := by
  have he : 1*y = (4*x + 9) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x + 9) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((4*x + 9) - (1*x) - 2*1)*((4*x + 9) + 2*1 - (1*x))*((1*x) + (4*x + 9) - 2*1)*((1*x) + (4*x + 9) + 2*1)*(2*(1*x) + (4*x + 9) + 1)*(2*(1*x) - (4*x + 9) - 1)*(2*(4*x + 9) - (1*x) - 3*1)*(2*(4*x + 9) - (1*x)) ≠ 0 := by
    have nc : (44312716800000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 44312716800000 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (25294114833*x^2 + 109864907985*x + 119311370722) * hz + (85805420318100*x^7 + 1644941654390160*x^6 + 13132501033293948*x^5 + 56719766978801720*x^4 + 143400129418465996*x^3 + 212555247199657696*x^2 + 171239329483257380*x + 57878080218202200) * q
  obtain ⟨cross,n45⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n40⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n34⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n30⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n26⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n25⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n24⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 43 maskA = [0,1,2,5,6,7,8,10,12,14,15,16,20,23,24,25,26,30,34,40,45] by decide +kernel]
    rw [show diag 43 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 5 (by decide),small 6 (by decide),small 7 (by decide),small 8 (by decide),small 10 (by decide),small 12 (by decide),small 14 (by decide),small 15 (by decide),small 16 (by decide),small 20 (by decide),n23,n24,n25,n26,n30,n34,n40,n45, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((2*1) * ((3*1) * ((5*1) * (((4*x + 9)) * (((1*x) - 1) * (((1*x) + 1) * (((4*x + 9) - 1) * (((4*x + 9) - (1*x)) * (((1*x) - 2*1) * (((4*x + 9) - 2*1) * (((4*x + 9) + 2*1) * (((4*x + 9) - (1*x) - 1) * (((1*x) - 3*1) * (((4*x + 9) - (1*x) - 2*1) * (((4*x + 9) + 2*1 - (1*x)) * (((1*x) + (4*x + 9) - 2*1) * (((1*x) + (4*x + 9) + 2*1) * ((2*(1*x) + (4*x + 9) + 1) * ((2*(1*x) - (4*x + 9) - 1) * ((2*(4*x + 9) - (1*x) - 3*1) * ((2*(4*x + 9) - (1*x)) * (1))))))))))))))))))))))) = w^2
      have nc : (564736653 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 564736653 (by decide +kernel)
      refine divideSquare 564736653 _ (73383663830400*x^2 + 272730913945600*x + 263070589584000) nc ?_
      linear_combination (74780939630005881382656000*x^15 + 1812972117172803759066585600*x^14 + 18133686137337383998989002880*x^13 + 90971255980988165663286887520*x^12 + 181509926926958759480992037280*x^11 - 416259775538542130846886593280*x^10 - 3454213989623247819533809820160*x^9 - 8152474028598760297442278703040*x^8 - 3657327254075248100300987242560*x^7 + 23953868741668879798145302181760*x^6 + 58572208290519140936934397927680*x^5 + 50539765529583411585596533415520*x^4 - 9504722922774051170115822234720*x^3 - 54901600463079532796474191390080*x^2 - 42155544591546737090298301494400*x - 11115864789030007824257337216000) * q
  · rw [show adj 43 maskB = [0,2,6,7,8,14,17,23] by decide +kernel]
    rw [show diag 43 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 6 (by decide),small 7 (by decide),small 8 (by decide),small 14 (by decide),small 17 (by decide),n23, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((5*1) * (((1*x) - 1) * (((1*x) + 1) * (((4*x + 9) - 1) * (((4*x + 9) - 2*1) * (((4*x + 9) + 1 - (1*x)) * (((4*x + 9) - (1*x) - 2*1) * (1)))))))))) = w^2
      have nc : (13 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 13 (by decide +kernel)
      refine divideSquare 13 _ (220*x^2 + 1060*x + 920) nc ?_
      linear_combination (-6240*x^3 - 20360*x^2 + 8360*x + 22640) * q

set_option maxHeartbeats 1100000 in
lemma line43 (h : Outside x y) (hl : 4*x-y+9 = 0) : Isolated x y 43 := by
  have e : y = 4*x+9 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*7*(x+3)*(x+3)*(x+2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.unit.n7) h.X.plus3) h.X.plus3) h.X.plus2)
  have fac : 2*2*3*7*(x+3)*(x+3)*(x+2) * ((5*x+8)*(39*x^3+240*x^2+491*x+330)) = 0 := by
    calc
      _ = F (4*x+9) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  rcases mul_eq_zero.mp remn with z | z
  · exact row03 h z (by linear_combination 4 * z - 5 * hl)
  · exact row27 h z (by linear_combination -hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row28 (h : Outside x y) (q : 39*x^3-240*x^2+491*x-330 = 0) (hv : y-4*x+9 = 0) : Isolated x y 44 := by
  have he : 1*y = (4*x - 9) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (4*x - 9) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((4*x - 9) + 2*1 - (1*x))*((1*x) + (4*x - 9) - 2*1)*((1*x) + (4*x - 9) + 2*1)*(2*(1*x) + (4*x - 9) - 1)*(2*(4*x - 9) - (1*x)) ≠ 0 := by
    have nc : (493680000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 493680000 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (23901267*x^2 - 108591837*x + 129850010) * hz + (-1930486950*x^4 + 16526769570*x^3 - 52672314886*x^2 + 73856670774*x - 38177398940) * q
  obtain ⟨cross,n45⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n29⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n26⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n25⟩ := mul_ne_zero_iff.mp cross
  have n24 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 44 maskA = [1,2,4,5,8,9,10,11,14,24,25,26,29,45] by decide +kernel]
    rw [show diag 44 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 1 (by decide),small 2 (by decide),small 4 (by decide),small 5 (by decide),small 8 (by decide),small 9 (by decide),small 10 (by decide),small 11 (by decide),small 14 (by decide),n24,n25,n26,n29,n45, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((3*1) * ((5*1) * (((1*x)) * (((4*x - 9)) * (((4*x - 9) - 1) * (((4*x - 9) + 1) * (((4*x - 9) - (1*x)) * (((1*x) + (4*x - 9)) * (((4*x - 9) - 2*1) * (((4*x - 9) + 2*1 - (1*x)) * (((1*x) + (4*x - 9) - 2*1) * (((1*x) + (4*x - 9) + 2*1) * ((2*(1*x) + (4*x - 9) - 1) * ((2*(4*x - 9) - (1*x)) * (1)))))))))))))))) = w^2
      have nc : (85683 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 85683 (by decide +kernel)
      refine divideSquare 85683 _ (259884720*x^2 - 1043290480*x + 1040476800) nc ?_
      linear_combination (-34155272773440000*x^9 + 625642024022496000*x^8 - 4977698836825634400*x^7 + 22461283753103248560*x^6 - 62856723321037133280*x^5 + 111679941611027106720*x^4 - 122998856390054842080*x^3 + 76753353719861882160*x^2 - 20768379739740968800*x - 3280581731328000) * q
  · rw [show adj 44 maskB = [0,2,6,7,9,15,16,24] by decide +kernel]
    rw [show diag 44 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 6 (by decide),small 7 (by decide),small 9 (by decide),small 15 (by decide),small 16 (by decide),n24, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((5*1) * (((1*x) - 1) * (((1*x) + 1) * (((4*x - 9) + 1) * (((4*x - 9) + 2*1) * (((4*x - 9) - (1*x) - 1) * (((4*x - 9) + 2*1 - (1*x)) * (1)))))))))) = w^2
      have nc : (13 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 13 (by decide +kernel)
      refine divideSquare 13 _ (220*x^2 - 1060*x + 920) nc ?_
      linear_combination (-6240*x^3 + 20360*x^2 + 8360*x - 22640) * q

set_option maxHeartbeats 1100000 in
lemma line44 (h : Outside x y) (hl : 4*x-y-9 = 0) : Isolated x y 44 := by
  have e : y = 4*x-9 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*3*7*(x-2)*(x-3)*(x-3) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.unit.n3) h.unit.n7) h.X.minus2) h.X.minus3) h.X.minus3)
  have fac : 2*2*3*7*(x-2)*(x-3)*(x-3) * ((5*x-8)*(39*x^3-240*x^2+491*x-330)) = 0 := by
    calc
      _ = F (4*x-9) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  rcases mul_eq_zero.mp remn with z | z
  · exact row04 h z (by linear_combination 4 * z - 5 * hl)
  · exact row28 h z (by linear_combination -hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row29 (h : Outside x y) (q : 73*x^4-724*x^2+576 = 0) (hv : 2*y-x = 0) : Isolated x y 45 := by
  have he : 2*y = (x) := by linear_combination hv
  have hd : (2 : K) ≠ 0 := h.unit.n2
  refine ⟨2,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 2 x (x) j ≠ 0 := by
    have q0 := early h 2 hd j hj
    rw [he] at q0
    exact q0
  have cross : ((2*x) + (x) - 2*2)*((2*x) + (x) + 2*2)*(2*(2*x) + (x) - 3*2)*(2*(2*x) + (x) + 3*2)*(4*(2*x) + 9*2 - (x))*(4*(2*x) - (x) - 9*2) ≠ 0 := by
    have nc : (964472832000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 964472832000 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (3707159*x^2 - 32882708) * hz + (-559882575*x^4 + 4917040208*x^2 - 8979565392) * q
  obtain ⟨cross,n44⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n43⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n39⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n38⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n26⟩ := mul_ne_zero_iff.mp cross
  have n25 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 45 maskA = [0,8,9,18,19,25,26,38,39,43,44] by decide +kernel]
    rw [show diag 45 maskA = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 8 (by decide),small 9 (by decide),small 18 (by decide),small 19 (by decide),n25,n26,n38,n39,n43,n44, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (2 : K)^1 * ((1) * ((2*2) * (((x) - 2) * (((x) + 2) * (((2*x) + (x) - 2) * (((2*x) + (x) + 2) * (((2*x) + (x) - 2*2) * (((2*x) + (x) + 2*2) * ((2*(2*x) + (x) - 3*2) * ((2*(2*x) + (x) + 3*2) * ((4*(2*x) + 9*2 - (x)) * ((4*(2*x) - (x) - 9*2) * (1))))))))))))) = w^2
      have nc : (73 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 73 (by decide +kernel)
      refine divideSquare 73 _ (219072*x^3 - 329472*x) nc ?_
      linear_combination (-57947400*x^6 + 252457056*x^4 - 397476224*x^2 + 221004288) * q
  · rw [show adj 45 maskB = [] by decide +kernel]
    rw [show diag 45 maskB = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩

set_option maxHeartbeats 1100000 in
lemma line45 (h : Outside x y) (hl : 2*y-x = 0) : Isolated x y 45 := by
  have e : 2*y = x := by linear_combination hl
  have r := double h.curve
  rw [e] at r
  have nz : 7*(x+2)*x*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n7 h.X.plus2) h.X.center) h.X.minus2)
  have fac : 7*(x+2)*x*(x-2) * ((73*x^4-724*x^2+576)) = 0 := by
    calc
      _ = 512 * F x - G (x) := by unfold G F; ring
      _ = 0 := sub_eq_zero.mpr r.symm
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row29 h remn hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row30 (h : Outside x y) (q : 31*x^4+131*x^3+119*x^2-59*x-12 = 0) (hv : y-2*x-2 = 0) : Isolated x y 46 := by
  have he : 1*y = (2*x + 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (2*x + 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((2*x + 2) + 2*1 - (1*x))*((1*x) + (2*x + 2) + 2*1)*(2*(1*x) + (2*x + 2) - 3*1) ≠ 0 := by
    have nc : (53370240 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 53370240 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1685005*x^3 + 6785333*x^2 + 5894577*x - 1628853) * hz + (-652260*x^2 - 3185911*x - 2275716) * q
  obtain ⟨cross,n38⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n26⟩ := mul_ne_zero_iff.mp cross
  have n24 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 46 maskA = [] by decide +kernel]
    rw [show diag 46 maskA = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩
  · rw [show adj 46 maskB = [0,2,4,6,8,9,10,11,22,24,26,38] by decide +kernel]
    rw [show diag 46 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 0 (by decide),small 2 (by decide),small 4 (by decide),small 6 (by decide),small 8 (by decide),small 9 (by decide),small 10 (by decide),small 11 (by decide),small 22 (by decide),n24,n26,n38, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^0 * ((1) * ((2*1) * ((5*1) * (((1*x)) * (((1*x) - 1) * (((2*x + 2) - 1) * (((2*x + 2) + 1) * (((2*x + 2) - (1*x)) * (((1*x) + (2*x + 2)) * (((2*x + 2) - 3*1) * (((2*x + 2) + 2*1 - (1*x)) * (((1*x) + (2*x + 2) + 2*1) * ((2*(1*x) + (2*x + 2) - 3*1) * (1)))))))))))))) = w^2
      have nc : (961 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 961 (by decide +kernel)
      refine divideSquare 961 _ (130305*x^3 + 330540*x^2 - 120855*x - 11340) nc ?_
      linear_combination (-85798080*x^6 - 345268080*x^5 - 14561320*x^4 + 205367740*x^3 + 1088804125*x^2 - 323490835*x - 10716300) * q

set_option maxHeartbeats 1100000 in
lemma line46 (h : Outside x y) (hl : 2*x-y+2 = 0) : Isolated x y 46 := by
  have e : y = 2*x+2 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*(x+2)*(x+1)*x ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.plus2) h.X.plus1) h.X.center)
  have fac : 2*2*(x+2)*(x+1)*x * ((31*x^4+131*x^3+119*x^2-59*x-12)) = 0 := by
    calc
      _ = F (2*x+2) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row30 h remn (by linear_combination -hl)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma row31 (h : Outside x y) (q : 31*x^4-131*x^3+119*x^2+59*x-12 = 0) (hv : y-2*x+2 = 0) : Isolated x y 47 := by
  have he : 1*y = (2*x - 2) := by linear_combination hv
  have hd : (1 : K) ≠ 0 := one_ne_zero
  refine ⟨1,hd,?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have small (j : ℕ) (hj : j < 23) : testAt 1 x (2*x - 2) j ≠ 0 := by
    rw [← he]
    exact early h 1 hd j hj
  have cross : ((2*x - 2) - (1*x) - 2*1)*((1*x) + (2*x - 2) - 2*1)*(2*(1*x) + (2*x - 2) + 3*1) ≠ 0 := by
    have nc : (53370240 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar h.ok 53370240 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1685005*x^3 - 6785333*x^2 + 5894577*x + 1628853) * hz + (-652260*x^2 + 3185911*x - 2275716) * q
  obtain ⟨cross,n39⟩ := mul_ne_zero_iff.mp cross
  obtain ⟨cross,n25⟩ := mul_ne_zero_iff.mp cross
  have n23 := cross
  rw [he]
  rcases ht with rfl|rfl
  · rw [show adj 47 maskA = [] by decide +kernel]
    rw [show diag 47 maskA = false by decide +kernel]
    exact ⟨by simp, 1, by simp⟩
  · rw [show adj 47 maskB = [2,4,10,11,13,16,21,22,23,25,39] by decide +kernel]
    rw [show diag 47 maskB = false by decide +kernel]
    constructor
    · simp only [List.forall_mem_cons]
      exact ⟨small 2 (by decide),small 4 (by decide),small 10 (by decide),small 11 (by decide),small 13 (by decide),small 16 (by decide),small 21 (by decide),small 22 (by decide),n23,n25,n39, fun _ h => nomatch h⟩
    · unfold sqTest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      change ∃ w : K, (1 : K)^1 * ((1) * ((5*1) * (((1*x)) * (((2*x - 2) - (1*x)) * (((1*x) + (2*x - 2)) * (((1*x) + 2*1) * (((2*x - 2) - (1*x) - 1) * (((1*x) + 3*1) * (((2*x - 2) - 3*1) * (((2*x - 2) - (1*x) - 2*1) * (((1*x) + (2*x - 2) - 2*1) * ((2*(1*x) + (2*x - 2) + 3*1) * (1))))))))))))) = w^2
      have nc : (961 : K) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using scalar h.ok 961 (by decide +kernel)
      refine divideSquare 961 _ (78995*x^3 - 201495*x^2 + 94150*x - 74760) nc ?_
      linear_combination (-10724760*x^6 + 43158510*x^5 + 129558145*x^4 - 535594385*x^3 - 23594260*x^2 + 1099598300*x - 465754800) * q

set_option maxHeartbeats 1100000 in
lemma line47 (h : Outside x y) (hl : 2*x-y-2 = 0) : Isolated x y 47 := by
  have e : y = 2*x-2 := by linear_combination -hl
  have r := h.curve
  rw [e] at r
  have nz : 2*2*x*(x-1)*(x-2) ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.unit.n2 h.unit.n2) h.X.center) h.X.minus1) h.X.minus2)
  have fac : 2*2*x*(x-1)*(x-2) * ((31*x^4-131*x^3+119*x^2+59*x-12)) = 0 := by
    calc
      _ = F (2*x-2) - 4 * F x := by unfold F; ring
      _ = 0 := sub_eq_zero.mpr r
  have remn := (mul_eq_zero.mp fac).resolve_left nz
  exact row31 h remn (by linear_combination -hl)

set_option maxHeartbeats 3500000 in
lemma isolate (h : Outside x y) (i : ℕ) (hi : i < 48)
    (he : testAt 1 x y i = 0) : Isolated x y i := by
  by_cases low : i < 23
  · exact (early h 1 one_ne_zero i low (by rw [one_mul]; exact he)).elim
  interval_cases i
  · apply line23 h
    change y - (1*x) - 2*1 = 0 at he
    linear_combination he
  · apply line24 h
    change y + 2*1 - (1*x) = 0 at he
    linear_combination he
  · apply line25 h
    change (1*x) + y - 2*1 = 0 at he
    linear_combination he
  · apply line26 h
    change (1*x) + y + 2*1 = 0 at he
    linear_combination he
  · apply line27 h
    change 2*(1*x) + y = 0 at he
    linear_combination he
  · apply line28 h
    change 4*(1*x) - y = 0 at he
    linear_combination he
  · apply line29 h
    change 2*(1*x) + y - 1 = 0 at he
    linear_combination he
  · apply line30 h
    change 2*(1*x) + y + 1 = 0 at he
    linear_combination he
  · apply line31 h
    change 2*y - (1*x) - 1 = 0 at he
    linear_combination he
  · apply line32 h
    change 2*y + 1 - (1*x) = 0 at he
    linear_combination he
  · apply line33 h
    change 2*(1*x) + 1 - y = 0 at he
    linear_combination he
  · apply line34 h
    change 2*(1*x) - y - 1 = 0 at he
    linear_combination he
  · apply line35 h
    change (1*x) + y - 3*1 = 0 at he
    linear_combination he
  · apply line36 h
    change (1*x) + y + 3*1 = 0 at he
    linear_combination he
  · apply line37 h
    change y - (1*x) - 3*1 = 0 at he
    linear_combination he
  · apply line38 h
    change 2*(1*x) + y - 3*1 = 0 at he
    linear_combination he
  · apply line39 h
    change 2*(1*x) + y + 3*1 = 0 at he
    linear_combination he
  · apply line40 h
    change 2*y - (1*x) - 3*1 = 0 at he
    linear_combination he
  · apply line41 h
    change 2*y + 3*1 - (1*x) = 0 at he
    linear_combination he
  · apply line42 h
    change 2*(1*x) + 3*1 - y = 0 at he
    linear_combination he
  · apply line43 h
    change 4*(1*x) + 9*1 - y = 0 at he
    linear_combination he
  · apply line44 h
    change 4*(1*x) - y - 9*1 = 0 at he
    linear_combination he
  · apply line45 h
    change 2*y - (1*x) = 0 at he
    linear_combination he
  · apply line46 h
    change 2*(1*x) + 2*1 - y = 0 at he
    linear_combination he
  · apply line47 h
    change 2*(1*x) - y - 2*1 = 0 at he
    linear_combination he

lemma units {p : ℕ} [Fact p.Prime] (large : 7 < p) : UnitsOK (ZMod p) := by
  have nz (k : ℕ) (hk : 0 < k) (small : k ≤ 7) : (k : ZMod p) ≠ 0 := by
    intro h
    exact (small.trans_lt large).not_ge
      (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h))
  exact ⟨by simpa using nz 2 (by decide) (by decide),
    by simpa using nz 3 (by decide) (by decide),
    by simpa using nz 5 (by decide) (by decide),
    by simpa using nz 7 (by decide) (by decide)⟩

end OMA.Exc.Sections

namespace OMA.Exc

lemma gridCases {p : ℕ} [Fact p.Prime] (z : ZMod p) (h : Sections.F z = 0) :
    z= -3 ∨ z= -2 ∨ z= -1 ∨ z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by
  rw [show Sections.F z = (z+3)*(z+2)*(z+1)*z*(z-1)*(z-2)*(z-3) by
    unfold Sections.F; ring] at h
  simpa only [mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, or_assoc] using h

lemma outsideChar {p : ℕ} [Fact p.Prime] (hp : 5<p)
    (sm : ¬(p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73)) :
    (21950398470 : ZMod p) ≠ 0 := by
  have pp : p.Prime := Fact.out
  have h : ¬ p ∣ 21950398470 := by
    intro hd
    rw [show 21950398470 = 2*3*5*7*11*13*17*19*31*73 from rfl] at hd
    simp only [pp.dvd_mul, Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 73)] at hd
    omega
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 21950398470 p).mp h

lemma castCurve {p : ℕ} [Fact p.Prime] (x : ℕ) :
    ((F x : ℤ) : ZMod p) = Sections.F (x : ZMod p) := by
  simp only [F, Sections.F, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    Int.cast_one, Int.cast_ofNat]

set_option maxHeartbeats 2600000 in
lemma solve {p X Y : ℕ} [Fact p.Prime] (hp : 5 < p)
    (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9))) : Out X Y p := by
  have e := intCurve gap le eq
  have c : Sections.F (Y:ZMod p) = 4 * Sections.F (X:ZMod p) := by
    rw [← castCurve, ← castCurve, e, Int.cast_mul, Int.cast_ofNat]
  by_cases z : Sections.F (X:ZMod p) = 0
  · have z' : Sections.F (Y:ZMod p) = 0 := by rw [c,z,mul_zero]
    rcases gridCases _ z with a|a|a|a|a|a|a <;> rcases gridCases _ z' with b|b|b|b|b|b|b
    · exact atPt0 hp gap le eq a b
    · exact atPt1 hp gap le eq a b
    · exact atPt2 hp gap le eq a b
    · exact atPt3 hp gap le eq a b
    · exact atPt4 hp gap le eq a b
    · exact atPt5 hp gap le eq a b
    · exact atPt6 hp gap le eq a b
    · exact atPt7 hp gap le eq a b
    · exact atPt8 hp gap le eq a b
    · exact atPt9 hp gap le eq a b
    · exact atPt10 hp gap le eq a b
    · exact atPt11 hp gap le eq a b
    · exact atPt12 hp gap le eq a b
    · exact atPt13 hp gap le eq a b
    · exact atPt14 hp gap le eq a b
    · exact atPt15 hp gap le eq a b
    · exact atPt16 hp gap le eq a b
    · exact atPt17 hp gap le eq a b
    · exact atPt18 hp gap le eq a b
    · exact atPt19 hp gap le eq a b
    · exact atPt20 hp gap le eq a b
    · exact atPt21 hp gap le eq a b
    · exact atPt22 hp gap le eq a b
    · exact atPt23 hp gap le eq a b
    · exact atPt24 hp gap le eq a b
    · exact atPt25 hp gap le eq a b
    · exact atPt26 hp gap le eq a b
    · exact atPt27 hp gap le eq a b
    · exact atPt28 hp gap le eq a b
    · exact atPt29 hp gap le eq a b
    · exact atPt30 hp gap le eq a b
    · exact atPt31 hp gap le eq a b
    · exact atPt32 hp gap le eq a b
    · exact atPt33 hp gap le eq a b
    · exact atPt34 hp gap le eq a b
    · exact atPt35 hp gap le eq a b
    · exact atPt36 hp gap le eq a b
    · exact atPt37 hp gap le eq a b
    · exact atPt38 hp gap le eq a b
    · exact atPt39 hp gap le eq a b
    · exact atPt40 hp gap le eq a b
    · exact atPt41 hp gap le eq a b
    · exact atPt42 hp gap le eq a b
    · exact atPt43 hp gap le eq a b
    · exact atPt44 hp gap le eq a b
    · exact atPt45 hp gap le eq a b
    · exact atPt46 hp gap le eq a b
    · exact atPt47 hp gap le eq a b
    · exact atPt48 hp gap le eq a b
  by_cases rat : Rat (X:ZMod p) Y
  · rcases rat with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact atPt49 hp gap le eq a b
    · exact atPt50 hp gap le eq a b
    · exact atPt51 hp gap le eq a b
    · exact atPt52 hp gap le eq a b
  by_cases sm : p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=73
  · apply smallAway hp gap le e _ rat sm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, castCurve]
    exact z
  have h6 : p ≠ 6 := by
    intro h
    have pp : p.Prime := Fact.out
    rw [h] at pp
    exact (by decide : ¬Nat.Prime 6) pp
  have u := Sections.units (p:=p) (by omega)
  have nz : Sections.F (Y:ZMod p) ≠ 0 := by
    rw [c, show (4 : ZMod p) = 2*2 by ring]
    exact mul_ne_zero (mul_ne_zero u.n2 u.n2) z
  exact connect gap le (Sections.isolate ⟨u,c,Sections.away z,Sections.away nz,rat,outsideChar hp sm⟩)

end OMA.Exc

/-
Dyadic contribution for the second pair of sign products.

The dyadic classification and profile computations below are adapted from
@KoukiHama's proof of the first pair, PR #420107, and the passage from bits
to Jacobi products from @KoukiHama's reduction in PR #420205. The tables
and both current masks are checked by the Lean kernel.
* The equality of 2-adic orders of the two interval lcms gives X = 0 mod 8
  and Y odd. No bound on either input is used.
* If X is nonzero mod 128, a Taylor expansion reduces the curve equation
  mod 32768 to a test on the two centers mod 2048. On four branches an
  inverse table recovers the second center. For X = 0 mod 128 the expansion
  at 0 and one of the four odd roots controls the scaled centers mod 32.
* A zero in a raw table means that the 2-adic order and odd part are not
  fully known. The only simultaneous holes need the unit relation at
  (-8/5,13/5) and its negative. Remaining choices are enumerated.
* Bit columns evaluate 180 complete local profiles in parallel. The
  inverse table, the case split, all completions, the transpose and the
  mask checks are verified in the kernel. No external oracle is used.
-/

/- At two, equality of just the two valuations of the lcms suffices
to put the two centers on the desired branches.
The interval argument starts from the lcm recurrence in
lefttosolve2/open-math-agents, Erdos677.erdos_677.R3, lines 31-38. -/
namespace OMA.SecondDyad
open Finset
def F (x : ℕ) := x*(x^2-1)*(x^2-4)*(x^2-9)
private theorem interval_succ (n k : ℕ) :
    lcmInterval n (k + 1) = Nat.lcm (n + k + 1) (lcmInterval n k) := by
  have h : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  simp only [lcmInterval, h, lcm_insert, id_eq]
  rfl

private theorem gd {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Nat.gcd x (Nat.lcm y z) = Nat.lcm (Nat.gcd x y) (Nat.gcd x z) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos hx (Nat.lcm_pos hy hz))
    rw [Nat.gcd_mul_lcm, ← Nat.lcm_mul_left]
    apply Nat.lcm_dvd
    · rw [← Nat.gcd_mul_lcm x y]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_left _ _))
    · rw [← Nat.gcd_mul_lcm x z]
      exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _)
        (Nat.lcm_dvd_lcm_of_dvd_right x (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_left _ _))
      (Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_lcm_right _ _))

def interval (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => Nat.lcm z (u+i+1)) j
def prod7 (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z*(u+i+1)) j
def excess (u j : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 1 (fun i z => z * Nat.gcd (u+i+1) (interval 0 i)) j

private theorem interval_step (r j : Nat) : interval r (j+1) = Nat.lcm (interval r j) (r+j+1) := rfl
private theorem prod_step (r j : Nat) : prod7 r (j+1) = prod7 r j * (r+j+1) := rfl
private theorem excess_step (r j : Nat) : excess r (j+1) = excess r j * Nat.gcd (r+j+1) (interval 0 j) := rfl
private theorem align (r j : Nat) : lcmInterval r j = interval r j := by
  induction j with
  | zero => change lcmInterval r 0 = 1; simp [lcmInterval]
  | succ j ih => rw [interval_succ, ih, interval_step, Nat.lcm_comm]
private theorem posI (n k : Nat) : 0 < interval n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem mirror (n t k : Nat) :
    Nat.gcd (n+t+k+1) (interval n k) = Nat.gcd (n+t+k+1) (interval t k) := by
  have head (u j : Nat) : interval u (j+1) = Nat.lcm (interval (u+1) j) (u+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [interval_step u (j+1), ih, interval_step (u+1) j, show u+(j+1)+1 = u+1+j+1 by omega,
        Nat.lcm_assoc, Nat.lcm_comm (u+1), ← Nat.lcm_assoc]
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    rw [interval_step, head t k, gd (by omega) (posI _ _) (by omega),
      gd (by omega) (posI _ _) (by omega)]
    have h := ih n (t+1)
    rw [show n+(t+1)+k+1 = n+t+(k+1)+1 by omega] at h
    rw [h, ← Nat.gcd_self_sub_right (m:=n+t+(k+1)+1) (n:=n+k+1) (by omega),
      show n+t+(k+1)+1-(n+k+1) = t+1 by omega]

private theorem product_excess (n k : Nat) : prod7 n k = excess n k * interval n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : Nat.gcd (n+k+1) (interval n k) = Nat.gcd (n+k+1) (interval 0 k) := mirror n 0 k
    rw [prod_step, ih, excess_step, interval_step, ← h,
      Nat.lcm_comm (interval n k), Nat.mul_assoc (excess n k) (Nat.gcd _ _),
      Nat.gcd_mul_lcm]
    ac_rfl

private theorem per60 (n k : Nat) (hk : k ≤ 7) : excess n k = excess (n%60) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : ∀ j : Fin 7, interval 0 j.val ∣ 60 := by decide
    have h : interval 0 k ∣ 60 := hd ⟨k,by omega⟩
    have e : Nat.gcd (n+k+1) (interval 0 k) = Nat.gcd (n%60+k+1) (interval 0 k) := by
      rw [Nat.gcd_comm, Nat.gcd_comm (n%60+k+1), Nat.gcd_rec (interval 0 k) (n+k+1),
        Nat.gcd_rec (interval 0 k) (n%60+k+1), Nat.add_assoc n, Nat.add_assoc (n%60),
        Nat.add_mod n, Nat.add_mod (n%60), Nat.mod_mod_of_dvd n h]
    rw [excess_step,excess_step, ih (by omega),e]

private theorem prod_eq (n : Nat) : ((fun x : Nat => x * (x^2-1) * (x^2-4) * (x^2-9)) (n+4)) = prod7 n 7 := by
  have h1 : (n+4)^2-1 = (n+3)*(n+5) := by
    have : (n+4)^2 = (n+3)*(n+5)+1 := by grind
    omega
  have h2 : (n+4)^2-4 = (n+2)*(n+6) := by
    have : (n+4)^2 = (n+2)*(n+6)+4 := by grind
    omega
  have h3 : (n+4)^2-9 = (n+1)*(n+7) := by
    have : (n+4)^2 = (n+1)*(n+7)+9 := by grind
    omega
  dsimp only
  rw [h1,h2,h3]
  change _ = 1*(n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7)
  rw [Nat.one_mul]
  ac_rfl

private theorem local_gcd (p n j : ℕ) (hp : 0 < p) :
    Nat.gcd p (interval n j) = Nat.gcd p (interval (n%p) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have pair : Nat.gcd p (n+j+1) = Nat.gcd p (n%p+j+1) := by
      rw [Nat.gcd_rec p (n+j+1),Nat.gcd_rec p (n%p+j+1),
        Nat.add_assoc n,Nat.add_assoc (n%p),Nat.mod_add_mod]
    rw [interval_step,interval_step,gd hp (posI _ _) (by omega),
      gd hp (posI _ _) (by omega), ih, pair]

def order (n : ℕ) := n.factorization 2
def side (n : ℕ) : ℕ := if n%2=1 then 4 else if n%4=2 then 3 else 2

theorem excess_order (n : ℕ) : 0 < excess n 7 ∧ order (excess n 7)=side n := by
  have tab : ∀ j : Fin 60, 0 < excess j.val 7 ∧
      2^(side j.val) ∣ excess j.val 7 ∧ ¬ 2^(side j.val+1) ∣ excess j.val 7 := by
    decide +kernel
  obtain ⟨pos,lo,hi⟩ := tab ⟨n%60,by omega⟩
  rw [per60 n 7 le_rfl]
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp lo
  have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr hi
  have u : side (n%60)=side n := by simp only [side];split_ifs <;> omega
  refine ⟨pos,?_⟩
  rw [←u,order]
  change side (n%60) ≤ (excess (n%60) 7).factorization 2 at a
  change ¬side (n%60)+1 ≤ (excess (n%60) 7).factorization 2 at b
  omega

theorem cap8 (n : ℕ) : 3 ≤ order (lcmInterval n 7) ↔ n%8≠0 := by
  rw [align,order,←Nat.prime_two.pow_dvd_iff_le_factorization (posI n 7).ne']
  change 8 ∣ interval n 7 ↔ _
  rw [←Nat.gcd_eq_left_iff_dvd, local_gcd 8 n 7 (by decide)]
  exact (by decide +kernel : ∀ j : Fin 8, Nat.gcd 8 (interval j.val 7)=8 ↔ j.val ≠ 0)
    ⟨n%8,by omega⟩

theorem times {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    order (x*y)=order x+order y := by
  unfold order;rw [Nat.factorization_mul hx.ne' hy.ne'];rfl

theorem readF (n : ℕ) : 0<F (n+4) ∧ order (F (n+4))=side n+order (lcmInterval n 7) := by
  have e : F (n+4)=prod7 n 7 := prod_eq n
  obtain ⟨t,d⟩ := excess_order n
  rw [e,product_excess,align,times t (posI n 7),d]
  exact ⟨Nat.mul_pos t (posI n 7),rfl⟩

theorem branches {n m : ℕ} (e : F (m+4)=4*F (n+4))
    (M : order (lcmInterval n 7)=order (lcmInterval m 7)) :
    (n+4)%8=0 ∧ (m+4)%2=1 := by
  have four : order 4=2 := Nat.factorization_pow_self Nat.prime_two (n:=2)
  have t := (readF m).2
  rw [e,times (by decide) (readF n).1,four,(readF n).2,M] at t
  have u : n%4=0 ∧ m%2=1 := by
    unfold side at t
    split_ifs at t <;> omega
  have w := (cap8 n).mp (M.symm ▸ (cap8 m).mpr (by omega))
  omega

theorem limit {n m : ℕ}
    (eq : (m+4)*((m+4)^2-1)*((m+4)^2-4)*((m+4)^2-9) =
      4*((n+4)*((n+4)^2-1)*((n+4)^2-4)*((n+4)^2-9))) : m ≤ 2*n := by
  by_contra bad
  have k : 2*n+5 ≤ m+4 := by omega
  have sq := Nat.pow_le_pow_left k 2
  have le := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul k (Nat.sub_le_sub_right sq 1))
    (Nat.sub_le_sub_right sq 4)) (Nat.sub_le_sub_right sq 9)
  rw [eq] at le
  have u : (2*n+5)^2 = 4*n^2+20*n+25 := by ring
  have w : (n+4)^2 = n^2+8*n+16 := by ring
  have s1 : (2*n+5)^2-1=4*n^2+20*n+24 := by omega
  have s4 : (2*n+5)^2-4=4*n^2+20*n+21 := by omega
  have s9 : (2*n+5)^2-9=4*n^2+20*n+16 := by omega
  have t1 : (n+4)^2-1=n^2+8*n+15 := by omega
  have t4 : (n+4)^2-4=n^2+8*n+12 := by omega
  have t9 : (n+4)^2-9=n^2+8*n+7 := by omega
  rw [s1,s4,s9,t1,t4,t9] at le
  ring_nf at le
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem lines {X Y : ℕ} (lo : X+7 ≤ Y) (hi : Y+4 ≤ 2*X) :
    ∀ x ∈ ([2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2] : List ℕ), 0 < x := by
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true]
  repeat' first | apply And.intro | omega

end OMA.SecondDyad

/- Two affine forms can have arbitrarily large dyadic orders together.
The normal coordinates at (-8/5,13/5) give a relation between their
unit parts, without truncating either order. -/
namespace OMA.SecondDyad
def f (x : ℤ) := x^7-14*x^5+49*x^3-36*x
def G (x : ℤ) := x^7-350*x^5+30625*x^3-562500*x
def D (x : ℤ) := 7*x^6-1750*x^4+91875*x^2-562500

theorem scaled (x : ℤ) : G (5*x) = 5^7*f x := by unfold f G;ring

theorem expanded (y w : ℤ) : ∃ t : ℤ, G (y+w)=G y+w*(D y+w*t) := by
  refine ⟨21*y^5+35*y^4*w+35*y^3*w^2+21*y^2*w^3+7*y*w^4+w^5
    -350*(10*y^3+10*y^2*w+5*y*w^2+w^3)+30625*(3*y+w),?_⟩
  unfold G D
  ring

theorem linear {A B : ℤ} (ha : 256∣A) (hb : 256∣B)
    (eq : G (13+(4*A-B))=4*G (-8+(A+B))) :
    ∃ P R : ℤ, A*P+2*B*R=0 ∧ P%8=5 ∧ R%8=5 := by
  obtain ⟨U,a⟩ := expanded 13 (4*A-B)
  obtain ⟨V,b⟩ := expanded (-8) (A+B)
  rw [a,b] at eq
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  let s := (4*x-y)*U
  let t := (x+y)*V
  refine ⟨-303555+64*(s-t),40365-8*(s+4*t),?_,by omega,by omega⟩
  apply mul_left_cancel₀ (show (16:ℤ)≠0 by decide)
  rw [mul_zero]
  have i : G 13=4*G (-8) := by decide
  rw [i, show D 13= -1229712 by decide,show D (-8)= -15492 by decide] at eq
  unfold s t
  linear_combination eq

theorem sameOrder {a b : ℕ} {x y : ℤ} (ox : x%2=1) (oy : y%2=1)
    (h : 2^a*x=2^b*y) : a=b ∧ x=y := by
  have le (i j : ℕ) (w z : ℤ) (ow : w%2=1) (e : 2^i*w=2^j*z) : j ≤ i := by
    by_contra bad
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : i+1≤j)
    rw [hk,pow_add,pow_succ,mul_assoc,mul_assoc] at e
    have t := mul_left_cancel₀ (show (2:ℤ)^i ≠ 0 by positivity) e
    omega
  have u := Nat.le_antisymm (le b a y x oy h.symm) (le a b x y ox h)
  subst b
  exact ⟨rfl,mul_left_cancel₀ (by positivity) h⟩

theorem coupled {A B U V : ℤ} {i j : ℕ}
    (ha : 256∣A) (hb : 256∣B)
    (eq : G (13+(4*A-B))=4*G (-8+(A+B)))
    (a : A=2^i*U) (b : B=2^j*V) (ou : U%2=1) (ov : V%2=1) :
    i=j+1 ∧ (U+V)%8=0 := by
  obtain ⟨P,R,h,hp,hr⟩ := linear ha hb eq
  have t : 2^i*(U*P)=2^(j+1)*(-(V*R)) := by
    rw [a,b] at h
    rw [pow_succ]
    linear_combination h
  have e : U*P%2=1 := by rw [Int.mul_emod,ou,show P%2=1 by omega];decide
  have v : -(V*R)%2=1 := by
    have z : V*R%2=1 := by rw [Int.mul_emod,ov,show R%2=1 by omega];decide
    omega
  obtain ⟨a1,a2⟩ := sameOrder e v t
  have r : (U*P+V*R)%8=0 := by rw [a2,neg_add_cancel];rfl
  rw [Int.add_emod,Int.mul_emod U,Int.mul_emod V,hp,hr] at r
  exact ⟨a1,by omega⟩

theorem onCurve {X Y : ℤ} (eq : f Y=4*f X) :
    let A := X+Y-1
    let B := 4*X-Y+9
    G (13+(4*A-B))=4*G (-8+(A+B)) := by
  dsimp only
  rw [show 13+(4*(X+Y-1)-(4*X-Y+9))=5*Y by ring,
    show -8+(X+Y-1+(4*X-Y+9))=5*X by ring,scaled,scaled,eq]
  ring

end OMA.SecondDyad

namespace OMA.SecondDyad

def lin (t : ℤ) := 7*t^6-70*t^4+147*t^2-36
def quad (t : ℤ) := 21*t^5-140*t^3+147*t

theorem taylor (x h : ℤ) :
    ∃ U : ℤ, f (x+h)=f x+h*(lin x+h*(quad x+h*U)) := by
  refine ⟨35*x^4+35*x^3*h+21*x^2*h^2+7*x*h^3+h^4-14*(10*x^2+5*x*h+h^2)+49,?_⟩
  unfold f lin quad
  ring

theorem castF (x : ℕ) : (F x:ℤ)=f x := by
  by_cases h : 3≤x
  · have a : 9≤x^2 := Nat.pow_le_pow_left h 2
    unfold F f
    push_cast [Nat.cast_sub (show 9≤x^2 by omega), Nat.cast_sub (show 4≤x^2 by omega),
      Nat.cast_sub (show 1≤x^2 by omega)]
    ring
  · have t : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases t with rfl|rfl|rfl <;> decide

theorem curve {X Y : ℕ} (eq : F Y=4*F X) : f Y=4*f X := by
  rw [←castF,←castF,eq];push_cast;rfl

theorem modExpansion (t : ℕ) (r : ℤ) (dvd : 16∣r*lin t) :
    r*f (t%2048:ℕ)%32768=r*f t%32768 := by
  let w : ℤ := -((t/2048:ℕ):ℤ)
  have e : ((t%2048:ℕ):ℤ)=(t:ℤ)+2048*w := by unfold w;omega
  obtain ⟨u,hu⟩ := taylor t (2048*w)
  obtain ⟨z,hz⟩ := dvd
  rw [e,hu]
  have a : r*(f t+2048*w*(lin t+2048*w*(quad t+2048*w*u)))=
      r*f t+32768*(w*z+128*r*w^2*(quad t+2048*w*u)) := by
    linear_combination 2048*w*hz
  rw [a,Int.add_mul_emod_self_left]

theorem lowCurve {X Y : ℕ} (eq : F Y=4*F X) (x : X%8=0) (y : Y%2=1) :
    F (Y%2048)%32768=4*F (X%2048)%32768 := by
  have dx : 16 ∣ 4*lin X := by
    obtain ⟨a,h⟩ := Nat.dvd_of_mod_eq_zero (show X%2=0 by omega)
    let v := (a:ℤ)
    refine ⟨112*v^6-280*v^4+147*v^2-9,?_⟩
    rw [h];unfold lin v;push_cast;ring
  have dy : 16 ∣ 1*lin Y := by
    obtain ⟨a,h⟩ := Nat.odd_iff.mpr y
    let v := (a:ℤ)
    refine ⟨28*v^6+84*v^5+35*v^4-70*v^3-42*v^2+7*v+3,?_⟩
    rw [h];unfold lin v;push_cast;ring
  have h := modExpansion Y 1 dy
  rw [one_mul,one_mul,curve eq,←modExpansion X 4 dx] at h
  apply Int.ofNat_inj.mp
  push_cast
  rw [castF,castF]
  exact h

theorem negative {X Y : ℤ} (eq : f Y=4*f X) :
    let A := X+Y+1
    let B := 4*X-Y-9
    G (13+(4*(-A)-(-B)))=4*G (-8+((-A)+(-B))) := by
  have e : f (-Y)=4*f (-X) := by
    rw [show f (-Y) = -f Y by unfold f;ring,show f (-X) = -f X by unfold f;ring,eq]
    ring
  have t := onCurve e
  dsimp only at t ⊢
  rw [show -(X+Y+1)= -X + -Y-1 by ring,
    show -(4*X-Y-9)=4*(-X)- -Y+9 by ring]
  exact t

end OMA.SecondDyad

namespace OMA.SecondDyad
open Finset

/- Raw nibbles are zero when the local unit cannot be read. Nonzero
nibbles encode the odd residue modulo 8 plus eight times the parity
of the order. The second coordinate chooses the one free index, or
zero if no choice is needed. The third packs the indices into fullTable.
The three 48-entry lists give columns of the same table as bit sets.
Every bit used below is checked against the row data. -/
def rawTable : List (ℕ × ℕ × ℕ) := [
  (0x15991f57b9d7dd331b5357373935f3f773db55b1175d7539,0,0x0),
  (0x15991f57f9d7dd331b5357373935f3f773db55b117597539,0,0x101010101010101),
  (0x15995f5799d3dd731b1357373935f3f773db55b5175b7539,0,0x202020202020202),
  (0x15995f57d9d3dd731b1357373935f3f773db55b5175f7539,0,0x303030303030303),
  (0x15dd3b571dd1d9131f7357373d35f7f7739f55f717557539,0,0x404040404040404),
  (0x15dd3b571dd5d9131f7357373d35f7f7739f55f717557539,0,0x505050505050505),
  (0x15dd3b573dd3d9131f7357373d35f7f7739f55f717577539,0,0x606060606060606),
  (0x15dd3b573dd7d9131f7357373d35f7f7739f55f717577539,0,0x707070707070707),
  (0x15dd3b575dd1d9131f7357373d35f7f7739f55f717517539,0,0x808080808080808),
  (0x15dd3b575dd5d9131f7357373d35f7f7739f55f717517539,0,0x909090909090909),
  (0x15dd3b577dd3d9131f7357373d35f7f7739f55f717537539,0,0xa0a0a0a0a0a0a0a),
  (0x15dd3b577dd7d9131f7357373d35f7f7739f55f717537539,0,0xb0b0b0b0b0b0b0b),
  (0x15dd3b579dd9d9131f7357373d35f7f7739f55f7175d7539,0,0xc0c0c0c0c0c0c0c),
  (0x15dd3b579ddbd9131f7357373d35f7f7739f55f7175d7539,0,0xd0d0d0d0d0d0d0d),
  (0x15dd3b57bddbd9131f7357373d35f7f7739f55f7175f7539,0,0xe0e0e0e0e0e0e0e),
  (0x15dd3b57bdddd9131f7357373d35f7f7739f55f7175f7539,0,0xf0f0f0f0f0f0f0f),
  (0x15dd3b57ddddd9131f7357373d35f7f7739f55f717597539,0,0x1010101010101010),
  (0x15dd3b57dddfd9131f7357373d35f7f7739f55f717597539,0,0x1111111111111111),
  (0x15dd3b57fdd9d9131f7357373d35f7f7739f55f7175b7539,0,0x1212121212121212),
  (0x15dd3b57fddfd9131f7357373d35f7f7739f55f7175b7539,0,0x1313131313131313),
  (0x15dd7b571dd9d9531f3357373d35f7f7739f55f317517539,0,0x1414141414141414),
  (0x15dd7b571dddd9531f3357373d35f7f7739f55f317517539,0,0x1515151515151515),
  (0x15dd7b573dd1d9531f3357373d35f7f7739f55f317537539,0,0x1616161616161616),
  (0x15dd7b573dd3d9531f3357373d35f7f7739f55f317537539,0,0x1717171717171717),
  (0x15dd7b573dd5d9531f3357373d35f7f7739f55f317537539,0,0x1818181818181818),
  (0x15dd7b573dd7d9531f3357373d35f7f7739f55f317537539,0,0x1919191919191919),
  (0x15dd7b575ddbd9531f3357373d35f7f7739f55f317557539,0,0x1a1a1a1a1a1a1a1a),
  (0x15dd7b575ddfd9531f3357373d35f7f7739f55f317557539,0,0x1b1b1b1b1b1b1b1b),
  (0x15dd7b577dd0d9531f3357373d35f7f7739f55f317577539,36,0x232221201f1e1d1c),
  (0x37b1b113b39b93f75595351515351919519f335917337539,0,0x2424242424242424),
  (0x37b1b113b39bd3f75595351515351919519f335917337539,0,0x2525252525252525),
  (0x37b1b313b1fb03f75595351517351919519f335917317539,35,0x2d2c2b2a29282726),
  (0x37b1b513b7dbb3f75595351511351919519f335917377539,0,0x2e2e2e2e2e2e2e2e),
  (0x37b1b513b7dbf3f75595351511351919519f335917377539,0,0x2f2f2f2f2f2f2f2f),
  (0x37b1b713b5bb13f75595351513351919519f335917357539,0,0x3030303030303030),
  (0x37b1b713b5bb33f75595351513351919519f335917357539,0,0x3131313131313131),
  (0x37b1b713b5bb53f75595351513351919519f335917357539,0,0x3232323232323232),
  (0x37b1b713b5bb73f75595351513351919519f335917357539,0,0x3333333333333333),
  (0x37b5b113b3fb37f75195351515351919519f331917377539,0,0x3434343434343434),
  (0x37b5b113b3fb77f75195351515351919519f331917377539,0,0x3535353535353535),
  (0x37b5b313b1db17f75195351517351919519f331917357539,0,0x3636363636363636),
  (0x37b5b313b1db57f75195351517351919519f331917357539,0,0x3737373737373737),
  (0x37b5b513b7bb37f75195351511351919519f331917337539,0,0x3838383838383838),
  (0x37b5b513b7bb77f75195351511351919519f331917337539,0,0x3939393939393939),
  (0x37b5b713b59b17f75195351513351919519f331917317539,0,0x3a3a3a3a3a3a3a3a),
  (0x37b5b713b59b57f75195351513351919519f331917317539,0,0x3b3b3b3b3b3b3b3b),
  (0x37b5b913bb3b97f7519535151d351919519f3319173f7539,0,0x3c3c3c3c3c3c3c3c),
  (0x37b5b913bb7bb7f7519535151d351919519f3319173f7539,0,0x3d3d3d3d3d3d3d3d),
  (0x37b5bb13b91bf7f7519535151f351919519f3319173d7539,0,0x3e3e3e3e3e3e3e3e),
  (0x37b5bb13b95b97f7519535151f351919519f3319173d7539,0,0x3f3f3f3f3f3f3f3f),
  (0x37b5bd13bf3bf7f75195351519351919519f3319173b7539,0,0x4040404040404040),
  (0x37b5bd13bf7bd7f75195351519351919519f3319173b7539,0,0x4141414141414141),
  (0x37b5bf13bd1bd7f7519535151b351919519f331917397539,0,0x4242424242424242),
  (0x37b5bf13bd5bb7f7519535151b351919519f331917397539,0,0x4343434343434343),
  (0x37f3f913fb1b51b757d535151935591951db333d17397539,0,0x4444444444444444),
  (0x37f3f913fb3b51b757d535151935591951db333d17397539,0,0x4545454545454545),
  (0x37f3f913fb5b51b757d535151935591951db333d17397539,0,0x4646464646464646),
  (0x37f3f913fb7b51b757d535151935591951db333d17397539,0,0x4747474747474747),
  (0x37f3fd13ff0b51b757d535151d35591951db333d173d7539,37,0x4f4e4d4c4b4a4948),
  (0x37f3fd13ff1b51b757d535151d35591951db333d173d7539,0,0x4848484848484848),
  (0x37f3fd13ff3b51b757d535151d35591951db333d173d7539,0,0x4949494949494949),
  (0x37f3fd13ff5b51b757d535151d35591951db333d173d7539,0,0x4a4a4a4a4a4a4a4a),
  (0x37f3fd13ff7b51b757d535151d35591951db333d173d7539,0,0x4b4b4b4b4b4b4b4b),
  (0x37f3fd13ff9b51b757d535151d35591951db333d173d7539,0,0x4c4c4c4c4c4c4c4c),
  (0x37f3fd13ffbb51b757d535151d35591951db333d173d7539,0,0x4d4d4d4d4d4d4d4d),
  (0x37f3fd13ffdb51b757d535151d35591951db333d173d7539,0,0x4e4e4e4e4e4e4e4e),
  (0x37f3fd13fffb51b757d535151d35591951db333d173d7539,0,0x4f4f4f4f4f4f4f4f),
  (0x37f7fb13f99b15b753d535151b35591951db337d173f7539,0,0x5050505050505050),
  (0x37f7fb13f9db15b753d535151b35591951db337d173f7539,0,0x5151515151515151),
  (0x37f7ff13fdbb15b753d535151f35591951db337d173b7539,0,0x5252525252525252),
  (0x37f7ff13fdfb15b753d535151f35591951db337d173b7539,0,0x5353535353535353),
  (0x519b99571ff1ff13193713737f359b93379f119117157539,0,0x5454545454545454),
  (0x519b99571ff1ff13193713737f359b97379f119117157539,0,0x5555555555555555),
  (0x519b99571ff1ff33191713737f359991379f119317177539,0,0x5656565656565656),
  (0x519b99571ff1ff33191713737f359995379f119317177539,0,0x5757575757575757),
  (0x519b99571ff1ff53197713737f359f93379f119517117539,0,0x5858585858585858),
  (0x519b99571ff1ff53197713737f359f97379f119517117539,0,0x5959595959595959),
  (0x519b99571ff1ff73195713737f359d91379f119717137539,0,0x5a5a5a5a5a5a5a5a),
  (0x519b99571ff1ff73195713737f359d95379f119717137539,0,0x5b5b5b5b5b5b5b5b),
  (0x519b99571ff1ff9319b713737f35939b379f1199171d7539,0,0x5c5c5c5c5c5c5c5c),
  (0x519b99571ff1ffb3199713737f359199379f119b171f7539,0,0x5d5d5d5d5d5d5d5d),
  (0x519b99571ff1ffd319f713737f35979f379f119d17197539,0,0x5e5e5e5e5e5e5e5e),
  (0x519b99571ff1fff319d713737f35959d379f119f171b7539,0,0x5f5f5f5f5f5f5f5f),
  (0x519bb9575ff1ff33191713737f359b90379f119317137539,16,0x6766656463626160),
  (0x519bb9575ff1ff73195713737f359f91379f119717177539,0,0x6868686868686868),
  (0x519bb9575ff1ff73195713737f359f93379f119717177539,0,0x6969696969696969),
  (0x519bb9575ff1ff73195713737f359f95379f119717177539,0,0x6a6a6a6a6a6a6a6a),
  (0x519bb9575ff1ff73195713737f359f97379f119717177539,0,0x6b6b6b6b6b6b6b6b),
  (0x519bd9571ff1ff9319b713737f359799379f1199171d7539,0,0x6c6c6c6c6c6c6c6c),
  (0x519bd9571ff1ffb3199713737f35959f379f119b171f7539,0,0x6d6d6d6d6d6d6d6d),
  (0x519bd9571ff1ffd319f713737f35939d379f119d17197539,0,0x6e6e6e6e6e6e6e6e),
  (0x519bd9571ff1fff319d713737f35919b379f119f171b7539,0,0x6f6f6f6f6f6f6f6f),
  (0x519bf9575ff1ff13193713737f359d99379f119117117539,0,0x7070707070707070),
  (0x519bf9575ff1ff13193713737f359d9d379f119117117539,0,0x7171717171717171),
  (0x519bf9575ff1ff53197713737f35999b379f119517157539,0,0x7272727272727272),
  (0x519bf9575ff1ff53197713737f35999f379f119517157539,0,0x7373737373737373),
  (0x51df0d577bf1fb931db713737b35909537db11dd171b7539,43,0x82807e7c7b797775),
  (0x51df1d573bf1fbf31dd713737b35999137db11db17197539,0,0x7474747474747474),
  (0x51df1d577bf1fb931db713737b35909537db11dd171b7539,0,0x7575757575757575),
  (0x51df1d577bf1fb931db713737b359f9537db11dd171b7539,0,0x7575757575757575),
  (0x51df3d573bf1fbb31d9713737b359f9137db11df171d7539,0,0x7676767676767676),
  (0x51df3d577bf1fb931db713737b35909537db11dd171b7539,0,0x7777777777777777),
  (0x51df3d577bf1fb931db713737b359d9537db11dd171b7539,0,0x7777777777777777),
  (0x51df5d573bf1fbf31dd713737b359d9137db11db17197539,0,0x7878787878787878),
  (0x51df5d577bf1fb931db713737b35909537db11dd171b7539,0,0x7979797979797979),
  (0x51df5d577bf1fb931db713737b359b9537db11dd171b7539,0,0x7979797979797979),
  (0x51df7d573bf1fbb31d9713737b359b9137db11df171d7539,0,0x7a7a7a7a7a7a7a7a),
  (0x51df7d577bf1fb931db713737b35909537db11dd171b7539,0,0x7b7b7b7b7b7b7b7b),
  (0x51df7d577bf1fb931db713737b35999537db11dd171b7539,0,0x7b7b7b7b7b7b7b7b),
  (0x51df9d577bf1fb931db713737b35979537db11dd171b7539,0,0x7c7c7c7c7c7c7c7c),
  (0x51df9d577bf1fbd31df713737b35939537db11d9171f7539,0,0x7d7d7d7d7d7d7d7d),
  (0x51dfbd577bf1fb931db713737b35959537db11dd171b7539,0,0x7e7e7e7e7e7e7e7e),
  (0x51dfbd577bf1fbd31df713737b35919537db11d9171f7539,0,0x7f7f7f7f7f7f7f7f),
  (0x51dfdd577bf1fb931db713737b35939537db11dd171b7539,0,0x8080808080808080),
  (0x51dfdd577bf1fbd31df713737b35979537db11d9171f7539,0,0x8181818181818181),
  (0x51dffd577bf1fb931db713737b35919537db11dd171b7539,0,0x8282828282828282),
  (0x51dffd577bf1fbd31df713737b35959537db11d9171f7539,0,0x8383838383838383),
  (0x73b09713d1397fd75db1715155350f3f15db77bb177d7539,44,0x93918f8d8b898785),
  (0x73b19313d5397dd75fb171515135df7f15db779b177b7539,0,0x8484848484848484),
  (0x73b19713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8585858585858585),
  (0x73b19713d1397fd75db171515535ff3f15db77bb177d7539,0,0x8585858585858585),
  (0x73b39313d53979d75bb171515135bf7f15db77db177f7539,0,0x8686868686868686),
  (0x73b39713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8787878787878787),
  (0x73b39713d1397fd75db171515535df3f15db77bb177d7539,0,0x8787878787878787),
  (0x73b59313d5397dd75fb1715151359f7f15db779b177b7539,0,0x8888888888888888),
  (0x73b59713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8989898989898989),
  (0x73b59713d1397fd75db171515535bf3f15db77bb177d7539,0,0x8989898989898989),
  (0x73b79313d53979d75bb171515135ff7f15db77db177f7539,0,0x8a8a8a8a8a8a8a8a),
  (0x73b79713d1397fd75db1715155350f3f15db77bb177d7539,0,0x8b8b8b8b8b8b8b8b),
  (0x73b79713d1397fd75db1715155359f3f15db77bb177d7539,0,0x8b8b8b8b8b8b8b8b),
  (0x73b99713d1397bd759b1715155353f3f15db77fb17797539,0,0x8c8c8c8c8c8c8c8c),
  (0x73b99713d1397fd75db1715155357f3f15db77bb177d7539,0,0x8d8d8d8d8d8d8d8d),
  (0x73bb9713d1397bd759b1715155351f3f15db77fb17797539,0,0x8e8e8e8e8e8e8e8e),
  (0x73bb9713d1397fd75db1715155355f3f15db77bb177d7539,0,0x8f8f8f8f8f8f8f8f),
  (0x73bd9713d1397bd759b1715155357f3f15db77fb17797539,0,0x9090909090909090),
  (0x73bd9713d1397fd75db1715155353f3f15db77bb177d7539,0,0x9191919191919191),
  (0x73bf9713d1397bd759b1715155355f3f15db77fb17797539,0,0x9292929292929292),
  (0x73bf9713d1397fd75db1715155351f3f15db77bb177d7539,0,0x9393939393939393),
  (0x73f9d5139379739751f171515335ff9f159f773f17737539,0,0x9494949494949494),
  (0x73f9d5139379739751f171515335ffdf159f773f17737539,0,0x9595959595959595),
  (0x73f9d5139379779755f171515335bfbf159f777f17777539,0,0x9696969696969696),
  (0x73f9d5139379779755f171515335bfff159f777f17777539,0,0x9797979797979797),
  (0x73fbd113977979975bf1715157357fdf159f779f177d7539,0,0x9898989898989898),
  (0x73fbd11397797b9759f1715157355fbf159f77bf177f7539,0,0x9999999999999999),
  (0x73fbd11397797d975ff1715157353f9f159f77df17797539,0,0x9a9a9a9a9a9a9a9a),
  (0x73fbd11397797f975df1715157351fff159f77ff177b7539,0,0x9b9b9b9b9b9b9b9b),
  (0x73fdd5139379719753f1715153359f1f159f771f17717539,0,0x9c9c9c9c9c9c9c9c),
  (0x73fdd5139379719753f1715153359f3f159f771f17717539,0,0x9d9d9d9d9d9d9d9d),
  (0x73fdd5139379719753f1715153359f5f159f771f17717539,0,0x9e9e9e9e9e9e9e9e),
  (0x73fdd5139379719753f1715153359f7f159f771f17717539,0,0x9f9f9f9f9f9f9f9f),
  (0x73fdd5139379759757f171515335df0f159f775f17757539,17,0xa7a6a5a4a3a2a1a0),
  (0x73ffd1139779719753f171515735bf3f159f771f17757539,0,0xa8a8a8a8a8a8a8a8),
  (0x73ffd1139779719753f171515735bf7f159f771f17757539,0,0xa9a9a9a9a9a9a9a9),
  (0x73ffd1139779739751f1715157359f1f159f773f17777539,0,0xaaaaaaaaaaaaaaaa),
  (0x73ffd1139779739751f1715157359f5f159f773f17777539,0,0xabababababababab),
  (0x73ffd1139779759757f171515735ff3f159f775f17717539,0,0xacacacacacacacac),
  (0x73ffd1139779759757f171515735ff7f159f775f17717539,0,0xadadadadadadadad),
  (0x73ffd1139779779755f171515735df1f159f777f17737539,0,0xaeaeaeaeaeaeaeae),
  (0x73ffd1139779779755f171515735df5f159f777f17737539,0,0xafafafafafafafaf),
  (0x73ffd113977979975bf1715157353fbf159f779f177d7539,0,0xb0b0b0b0b0b0b0b0),
  (0x73ffd11397797b9759f1715157351f9f159f77bf177f7539,0,0xb1b1b1b1b1b1b1b1),
  (0x73ffd11397797d975ff1715157357fff159f77df17797539,0,0xb2b2b2b2b2b2b2b2),
  (0x73ffd11397797f975df1715157355fdf159f77ff177b7539,0,0xb3b3b3b3b3b3b3b3)]

def fullTable : List ℕ := [
  0x15991f57b9d7dd331b5357373935f3f773db55b1175d7539,
  0x15991f57f9d7dd331b5357373935f3f773db55b117597539,
  0x15995f5799d3dd731b1357373935f3f773db55b5175b7539,
  0x15995f57d9d3dd731b1357373935f3f773db55b5175f7539,
  0x15dd3b571dd1d9131f7357373d35f7f7739f55f717557539,
  0x15dd3b571dd5d9131f7357373d35f7f7739f55f717557539,
  0x15dd3b573dd3d9131f7357373d35f7f7739f55f717577539,
  0x15dd3b573dd7d9131f7357373d35f7f7739f55f717577539,
  0x15dd3b575dd1d9131f7357373d35f7f7739f55f717517539,
  0x15dd3b575dd5d9131f7357373d35f7f7739f55f717517539,
  0x15dd3b577dd3d9131f7357373d35f7f7739f55f717537539,
  0x15dd3b577dd7d9131f7357373d35f7f7739f55f717537539,
  0x15dd3b579dd9d9131f7357373d35f7f7739f55f7175d7539,
  0x15dd3b579ddbd9131f7357373d35f7f7739f55f7175d7539,
  0x15dd3b57bddbd9131f7357373d35f7f7739f55f7175f7539,
  0x15dd3b57bdddd9131f7357373d35f7f7739f55f7175f7539,
  0x15dd3b57ddddd9131f7357373d35f7f7739f55f717597539,
  0x15dd3b57dddfd9131f7357373d35f7f7739f55f717597539,
  0x15dd3b57fdd9d9131f7357373d35f7f7739f55f7175b7539,
  0x15dd3b57fddfd9131f7357373d35f7f7739f55f7175b7539,
  0x15dd7b571dd9d9531f3357373d35f7f7739f55f317517539,
  0x15dd7b571dddd9531f3357373d35f7f7739f55f317517539,
  0x15dd7b573dd1d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b573dd3d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b573dd5d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b573dd7d9531f3357373d35f7f7739f55f317537539,
  0x15dd7b575ddbd9531f3357373d35f7f7739f55f317557539,
  0x15dd7b575ddfd9531f3357373d35f7f7739f55f317557539,
  0x15dd7b577dd1d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd3d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd5d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd7d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dd9d9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577ddbd9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577dddd9531f3357373d35f7f7739f55f317577539,
  0x15dd7b577ddfd9531f3357373d35f7f7739f55f317577539,
  0x37b1b113b39b93f75595351515351919519f335917337539,
  0x37b1b113b39bd3f75595351515351919519f335917337539,
  0x37b1b313b1fb13f75595351517351919519f335917317539,
  0x37b1b313b1fb33f75595351517351919519f335917317539,
  0x37b1b313b1fb53f75595351517351919519f335917317539,
  0x37b1b313b1fb73f75595351517351919519f335917317539,
  0x37b1b313b1fb93f75595351517351919519f335917317539,
  0x37b1b313b1fbb3f75595351517351919519f335917317539,
  0x37b1b313b1fbd3f75595351517351919519f335917317539,
  0x37b1b313b1fbf3f75595351517351919519f335917317539,
  0x37b1b513b7dbb3f75595351511351919519f335917377539,
  0x37b1b513b7dbf3f75595351511351919519f335917377539,
  0x37b1b713b5bb13f75595351513351919519f335917357539,
  0x37b1b713b5bb33f75595351513351919519f335917357539,
  0x37b1b713b5bb53f75595351513351919519f335917357539,
  0x37b1b713b5bb73f75595351513351919519f335917357539,
  0x37b5b113b3fb37f75195351515351919519f331917377539,
  0x37b5b113b3fb77f75195351515351919519f331917377539,
  0x37b5b313b1db17f75195351517351919519f331917357539,
  0x37b5b313b1db57f75195351517351919519f331917357539,
  0x37b5b513b7bb37f75195351511351919519f331917337539,
  0x37b5b513b7bb77f75195351511351919519f331917337539,
  0x37b5b713b59b17f75195351513351919519f331917317539,
  0x37b5b713b59b57f75195351513351919519f331917317539,
  0x37b5b913bb3b97f7519535151d351919519f3319173f7539,
  0x37b5b913bb7bb7f7519535151d351919519f3319173f7539,
  0x37b5bb13b91bf7f7519535151f351919519f3319173d7539,
  0x37b5bb13b95b97f7519535151f351919519f3319173d7539,
  0x37b5bd13bf3bf7f75195351519351919519f3319173b7539,
  0x37b5bd13bf7bd7f75195351519351919519f3319173b7539,
  0x37b5bf13bd1bd7f7519535151b351919519f331917397539,
  0x37b5bf13bd5bb7f7519535151b351919519f331917397539,
  0x37f3f913fb1b51b757d535151935591951db333d17397539,
  0x37f3f913fb3b51b757d535151935591951db333d17397539,
  0x37f3f913fb5b51b757d535151935591951db333d17397539,
  0x37f3f913fb7b51b757d535151935591951db333d17397539,
  0x37f3fd13ff1b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff3b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff5b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff7b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ff9b51b757d535151d35591951db333d173d7539,
  0x37f3fd13ffbb51b757d535151d35591951db333d173d7539,
  0x37f3fd13ffdb51b757d535151d35591951db333d173d7539,
  0x37f3fd13fffb51b757d535151d35591951db333d173d7539,
  0x37f7fb13f99b15b753d535151b35591951db337d173f7539,
  0x37f7fb13f9db15b753d535151b35591951db337d173f7539,
  0x37f7ff13fdbb15b753d535151f35591951db337d173b7539,
  0x37f7ff13fdfb15b753d535151f35591951db337d173b7539,
  0x519b99571ff1ff13193713737f359b93379f119117157539,
  0x519b99571ff1ff13193713737f359b97379f119117157539,
  0x519b99571ff1ff33191713737f359991379f119317177539,
  0x519b99571ff1ff33191713737f359995379f119317177539,
  0x519b99571ff1ff53197713737f359f93379f119517117539,
  0x519b99571ff1ff53197713737f359f97379f119517117539,
  0x519b99571ff1ff73195713737f359d91379f119717137539,
  0x519b99571ff1ff73195713737f359d95379f119717137539,
  0x519b99571ff1ff9319b713737f35939b379f1199171d7539,
  0x519b99571ff1ffb3199713737f359199379f119b171f7539,
  0x519b99571ff1ffd319f713737f35979f379f119d17197539,
  0x519b99571ff1fff319d713737f35959d379f119f171b7539,
  0x519bb9575ff1ff33191713737f359b91379f119317137539,
  0x519bb9575ff1ff33191713737f359b93379f119317137539,
  0x519bb9575ff1ff33191713737f359b95379f119317137539,
  0x519bb9575ff1ff33191713737f359b97379f119317137539,
  0x519bb9575ff1ff33191713737f359b99379f119317137539,
  0x519bb9575ff1ff33191713737f359b9b379f119317137539,
  0x519bb9575ff1ff33191713737f359b9d379f119317137539,
  0x519bb9575ff1ff33191713737f359b9f379f119317137539,
  0x519bb9575ff1ff73195713737f359f91379f119717177539,
  0x519bb9575ff1ff73195713737f359f93379f119717177539,
  0x519bb9575ff1ff73195713737f359f95379f119717177539,
  0x519bb9575ff1ff73195713737f359f97379f119717177539,
  0x519bd9571ff1ff9319b713737f359799379f1199171d7539,
  0x519bd9571ff1ffb3199713737f35959f379f119b171f7539,
  0x519bd9571ff1ffd319f713737f35939d379f119d17197539,
  0x519bd9571ff1fff319d713737f35919b379f119f171b7539,
  0x519bf9575ff1ff13193713737f359d99379f119117117539,
  0x519bf9575ff1ff13193713737f359d9d379f119117117539,
  0x519bf9575ff1ff53197713737f35999b379f119517157539,
  0x519bf9575ff1ff53197713737f35999f379f119517157539,
  0x51df1d573bf1fbf31dd713737b35999137db11db17197539,
  0x51df1d577bf1fb931db713737b359f9537db11dd171b7539,
  0x51df3d573bf1fbb31d9713737b359f9137db11df171d7539,
  0x51df3d577bf1fb931db713737b359d9537db11dd171b7539,
  0x51df5d573bf1fbf31dd713737b359d9137db11db17197539,
  0x51df5d577bf1fb931db713737b359b9537db11dd171b7539,
  0x51df7d573bf1fbb31d9713737b359b9137db11df171d7539,
  0x51df7d577bf1fb931db713737b35999537db11dd171b7539,
  0x51df9d577bf1fb931db713737b35979537db11dd171b7539,
  0x51df9d577bf1fbd31df713737b35939537db11d9171f7539,
  0x51dfbd577bf1fb931db713737b35959537db11dd171b7539,
  0x51dfbd577bf1fbd31df713737b35919537db11d9171f7539,
  0x51dfdd577bf1fb931db713737b35939537db11dd171b7539,
  0x51dfdd577bf1fbd31df713737b35979537db11d9171f7539,
  0x51dffd577bf1fb931db713737b35919537db11dd171b7539,
  0x51dffd577bf1fbd31df713737b35959537db11d9171f7539,
  0x73b19313d5397dd75fb171515135df7f15db779b177b7539,
  0x73b19713d1397fd75db171515535ff3f15db77bb177d7539,
  0x73b39313d53979d75bb171515135bf7f15db77db177f7539,
  0x73b39713d1397fd75db171515535df3f15db77bb177d7539,
  0x73b59313d5397dd75fb1715151359f7f15db779b177b7539,
  0x73b59713d1397fd75db171515535bf3f15db77bb177d7539,
  0x73b79313d53979d75bb171515135ff7f15db77db177f7539,
  0x73b79713d1397fd75db1715155359f3f15db77bb177d7539,
  0x73b99713d1397bd759b1715155353f3f15db77fb17797539,
  0x73b99713d1397fd75db1715155357f3f15db77bb177d7539,
  0x73bb9713d1397bd759b1715155351f3f15db77fb17797539,
  0x73bb9713d1397fd75db1715155355f3f15db77bb177d7539,
  0x73bd9713d1397bd759b1715155357f3f15db77fb17797539,
  0x73bd9713d1397fd75db1715155353f3f15db77bb177d7539,
  0x73bf9713d1397bd759b1715155355f3f15db77fb17797539,
  0x73bf9713d1397fd75db1715155351f3f15db77bb177d7539,
  0x73f9d5139379739751f171515335ff9f159f773f17737539,
  0x73f9d5139379739751f171515335ffdf159f773f17737539,
  0x73f9d5139379779755f171515335bfbf159f777f17777539,
  0x73f9d5139379779755f171515335bfff159f777f17777539,
  0x73fbd113977979975bf1715157357fdf159f779f177d7539,
  0x73fbd11397797b9759f1715157355fbf159f77bf177f7539,
  0x73fbd11397797d975ff1715157353f9f159f77df17797539,
  0x73fbd11397797f975df1715157351fff159f77ff177b7539,
  0x73fdd5139379719753f1715153359f1f159f771f17717539,
  0x73fdd5139379719753f1715153359f3f159f771f17717539,
  0x73fdd5139379719753f1715153359f5f159f771f17717539,
  0x73fdd5139379719753f1715153359f7f159f771f17717539,
  0x73fdd5139379759757f171515335df1f159f775f17757539,
  0x73fdd5139379759757f171515335df3f159f775f17757539,
  0x73fdd5139379759757f171515335df5f159f775f17757539,
  0x73fdd5139379759757f171515335df7f159f775f17757539,
  0x73fdd5139379759757f171515335df9f159f775f17757539,
  0x73fdd5139379759757f171515335dfbf159f775f17757539,
  0x73fdd5139379759757f171515335dfdf159f775f17757539,
  0x73fdd5139379759757f171515335dfff159f775f17757539,
  0x73ffd1139779719753f171515735bf3f159f771f17757539,
  0x73ffd1139779719753f171515735bf7f159f771f17757539,
  0x73ffd1139779739751f1715157359f1f159f773f17777539,
  0x73ffd1139779739751f1715157359f5f159f773f17777539,
  0x73ffd1139779759757f171515735ff3f159f775f17717539,
  0x73ffd1139779759757f171515735ff7f159f775f17717539,
  0x73ffd1139779779755f171515735df1f159f777f17737539,
  0x73ffd1139779779755f171515735df5f159f777f17737539,
  0x73ffd113977979975bf1715157353fbf159f779f177d7539,
  0x73ffd11397797b9759f1715157351f9f159f77bf177f7539,
  0x73ffd11397797d975ff1715157357fff159f77df17797539,
  0x73ffd11397797f975df1715157355fdf159f77ff177b7539]

def ep : List ℕ := [
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xacc000af0055ffaa0afffaccf00033330c03ff3cccccc,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xffffffffffff00550afffacc000000000000ffffffff0,
  0xacc000afffaa000000000000ffff00000000fffffffff,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff0000caaaa533000000000000fffffffff,
  0x533aaaacffff000000000000000000000000fffffffff,
  0xffffffffffff336605fff533000000000000fffffffff,
  0x5330005f3366000000000000000000000000fffffffff,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff0000fffffffffffff000ccccf3fc000000000,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000fffffffff,
  0xffffffffffffffaaf5000533000000000000ffffffff0,
  0x533fff500055000000000000ffff00000000fffffffff,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x550afffaccffffffffffff00000000f,
  0xacc000afffaaffffffffffff0000ffffffff000000000,
  0xffffffffffffffffffffffff00009633aea8000000000,
  0xffffffffffffaae8a6ccf,
  0xffffffffffffffffffffffffcaaa3333f3fc000000000,
  0xffffffff0000ffffffffffff0fff33330c03000000000,
  0xffff00000000ffffffffffffff3ccccc3,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0xffff000000000000f000ccccf3fcfffffffff,
  0xccccf0fff000ffffffffffffffffffff0,
  0xfff000f0ccccffffffffffffffff00000000000000000,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000ffffffffffff000000000]

def om : List ℕ := [
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x9c3ff093aabb55eec90ff9c3cff03c3cf00300fcc3c35,
  0xfffffffffffffffffffff,
  0x0,
  0x0,
  0xffff55bbc60ff63cffff00000000ffff0000c,
  0x63cff063aaeeffff000000000fff0000ffff00000000f,
  0xfffffffffffffffffffff,
  0xfffffffffffffffffffff,
  0xffffffff00000000ffff0000000000000000f,
  0xffffffff00000000ffff0000000000000000f,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000,
  0xffaa6c666999000000000000000000000,
  0x99966636ffaa000000000000000000000000000000000,
  0x9678360ff9c300000000000000000000f,
  0x9c3ff06c692d000000000000ffff00000000000000000,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfff0fffaaffff000000003ff0c3c3f003ffffffff0,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000,
  0xfffffffffffffffffffff,
  0xfffffffffffffffffffff,
  0xffff55bb39f009c3ffff00000000ffff00003,
  0x9c300f9caaeeffff00000000f0000000ffff00000000f,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000fffffffff,
  0xffffaa44c60ff63cffff00000000ffff00003,
  0x63cff0635511ffff00000000f0000000ffff00000000f,
  0xfffe299659afffffffff,
  0xffffffffffff665a1e66c,
  0xffff0000000000006666993cfc00fffffffff,
  0xfff0f0055ffff00000000c00fc3c3f003ffffffff0,
  0xffff0055f0fff0000000ffffffff00fc3c3c9,
  0xffffffffffff000000000000ffffffffffff000000000,
  0xffffffffffff000000000000fffffffff,
  0xfff0f0055ffff000000003ff03c3c0ffcffffffff0,
  0xffffffff00003c3c0ffff0000000ffffffff0000ffffc,
  0xffff03c3c0000ffffffff0fffffff0000ffffffff0,
  0xffffffff000000000000ffffffffffffffff0,
  0xffffffffffff000000000000000000000000fffffffff,
  0xffffffffffffffffffffffff000000000]

def va : List ℕ := [
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x0,
  0x0,
  0xf00000f0ffffffff0f000f00ffffff0000000000ff00f,
  0x0,
  0x0,
  0x0,
  0xffffffffffffffff0f000f00ffffffffffff000000000,
  0xf00000f0ffffffffffffffff000000000000fffffffff,
  0x0,
  0x0,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x0,
  0xffffffffffff0000ff0f0f00ffffffffffff000000000,
  0xf00f00ff0000ffffffffffff000000000000fffffffff,
  0xffffffffffff00fff0fff0ffffffffffffff000000000,
  0xfffff0f00ffffffffffffff000000000000fffffffff,
  0x0,
  0x0,
  0xffffffffffffffffff000000fffffffff,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xffffffffffffffff0f000f00ffffffffffff000000000,
  0xf00000f0ffffffffffffffff000000000000fffffffff,
  0x0,
  0x0,
  0xffffffffffffffff0f000f00ffffffffffff000000000,
  0xf00000f0ffffffffffffffff000000000000fffffffff,
  0xffffffffffff0000ff000fc3fffffffff,
  0xffffffffffff000000000000fffffffffffff0c3ff000,
  0xffffffffffffff0000fffffffffffffff,
  0xffffffffffffffffff000000fffffffff,
  0xffffffffffff000000000000ffffffffffff0000ff00f,
  0x0,
  0x0,
  0xffffffffffffffffff000000fffffffff,
  0xffffffffffffff00ffffffffffffffffffff000000000,
  0xffffffffff00ffffffffffff000000000000fffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffff,
  0x0,
  0x0]

def reverseIndex : List ℕ := [
  0xcb42b5b40fd65928132abd5cd73ee1505b12c5049fa66978a3facdac670ef1a0ebe2d5542f7679c833caddfcf7de01f07bb2e5a4bf468918c39aed4c87ae11400b82f5f44f169968536afd9c177e21909b520544dfe6a9b8e33a0deca74e31e02b2215946fb6b908730a1d3c371e4130bbf225e4ff86c95803da2d8cc7ee51804bc235348f56d9a893aa3ddc57be61d0db9245841f26e9f8237a4d2ce78e71206b6255d4aff6f948b34a5d7c775e8170fb3265243fc60998431a6dcc072e91c08b027574cf9619e8d3ea7d1c97fea1101bd285c45f66293863ba8d6c27ceb160aba29514ef363988f38a9dbcb79ec1b03b72a5647f0649d8835aad0c476ed100,
  0x214ef7ccbdfaf3581966afa435922bb0117e677cad2a630809961f5425c29b6001aed72c9d5ad3b8f9c68f0415f20b10f1de47dc8d8a4368e9f6ffb405227bc0e10eb78c7dbab318d9266f64f552eb70d13e273c6dea23c8c956df14e5825b20c16e97ec5d1a9378b9864fc4d5b2cbd0b19e079c4d4a0328a9b6bf74c5e23b80a1ce774c3d7a73d899e62f24b512ab3091fee7fc2daae38889169fd4a5421be0812e57ac1dda533879460f8495728b90715ec75c0d0ac3e869767f3485a2fb40618e370cfd3a339859a6efe475d26bf051bea7bced6aa34849d65f946502dba041ee176cdd9a13f83906cf4455324b50311e871ccdca83a829363ff44562bb00,
  0x449dba0bc0c9d6577c3532e378e1ceafb4cdaabb30f9c607ec652293e811be5f24fd9a6ba029b6b75c9512435841ae0f942d8a1b1059a667ccc502f3c8719ebf045d7acb808996173cf5f2a338a18e6f748d6a7bf0b986c7ac25e253a8d17e1fe4bd5a2b60e976771c55d20318016ecf54ed4adbd01966278c85c2b388315e7fc41d3a8b404956d7fcb5b263f8614e2f344d2a3bb07946876ce5a21368913edfa47d1aeb20a93637dc1592c3d8c12e8f14ad0a9b90d926e74c45827348f11e3f84ddfa4b00091697bc757223b8210eeff40deafb703906472ca562d32851fe9f643ddaabe069f6f79cd552839881ee4fd46dca5b5099e6a70c05423308b1deff,
  0x2e91b8f352a57c27b6f9809b5a8dc44f3e61484362750c77c6c910eb6a5d549f4e31d89372459cc7d699a03b7a2de4ef5e0168e382152c17e669308b8afd743f6ed1f83392e5bc67f639c0db9acd048f7ea18883a2b54cb70609502baa9d94df8e7118d3b285dc0716d9e07bba6d242f9e41a823c2556c5726a970cbca3db47fae113873d225fca73679001bda0d44cfbee1c8c3e2f58cf74649906beaddd41fceb15813f2c51c47561920bbfaad646fde81e8630295ac9766e9b00b0a7df4bfee5178b312653ce776b9405b1a4d840ffe2108032235cc378689d0ab2a1d145f0ef1985332055c87965960fb3aeda4af1ec128a342d5ecd7a629f04b4abd34ff]
def digit (R i : ℕ) := R/2^(4*i)%16
def fill (R z i : ℕ) := if digit R i = 0 then z else digit R i
def resolved (R z i : ℕ) :=
  if (i=18 ∨ i=19) ∧ digit R i=0 then 16-fill R z (i+25) else fill R z i
def options (k : ℕ) : List ℕ := if k=0 then [1] else [1,3,5,7,9,11,13,15]
def slot (W z : ℕ) := W/2^(8*(z/2))%256

def fine (r : ℕ × ℕ × ℕ) : Prop :=
  r.2.1 < 48 ∧
  (∀ i ∈ List.range 48, digit r.1 i=0 → i=18 ∨ i=19 ∨ (i=r.2.1 ∧ i≠0)) ∧
  (∀ z ∈ options r.2.1, slot r.2.2 z<180 ∧
    ∀ i ∈ List.range 48,
    digit (fullTable.getD (slot r.2.2 z) 0) i = resolved r.1 z i)

instance (r : ℕ × ℕ × ℕ) : Decidable (fine r) := by unfold fine;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem complete : ∀ r ∈ rawTable, fine r := by decide +kernel

def bit (w k : ℕ) := if w.testBit k then 1 else 0
def coherent (k i : ℕ) : Prop :=
  let d := digit (fullTable.getD k 0) i
  bit (ep.getD i 0) k = d%8/2%2 ∧
  bit (om.getD i 0) k = (d%8+1)/4%2 ∧
  bit (va.getD i 0) k = d/8
instance (k i : ℕ) : Decidable (coherent k i) := by unfold coherent;dsimp only;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem transpose : ∀ k ∈ List.range 180, ∀ i ∈ List.range 48, coherent k i := by
  decide +kernel

def foldX (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a ^^^ g i) n

def bitsOf (mask : ℕ) := foldX 48 fun i => foldX (i+1) fun j =>
  if mask.testBit (i*(i+1)/2+j) then
    (ep.getD i 0 &&& ep.getD j 0) ^^^ (om.getD i 0 &&& va.getD j 0) ^^^
      (om.getD j 0 &&& va.getD i 0) else 0

end OMA.SecondDyad

namespace OMA.SecondDyad

def unit (x : ℕ) := x / 2^(order x)
def atom (x : ℕ) := 8*(order x%2)+unit x%8
theorem splitAt {x : ℕ} (hx : 0 < x) :
    2^(order x)*unit x = x ∧ unit x % 2=1 := by
  have div : 2^order x ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl
  have e : 2^(order x)*unit x=x := Nat.mul_div_cancel' div
  refine ⟨e,?_⟩
  have k : ¬2∣unit x := by
    intro h
    have d : 2^(order x+1) ∣ x := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq e)
    have z : order x+1 ≤ order x := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp d
    omega
  omega

theorem decomp {x u r : ℕ} (hu : u%2=1) (e : x=2^r*u) :
    order x=r ∧ unit x=u := by
  have t : order x=r := by
    rw [order,e,Nat.factorization_mul (by positivity) (by omega)]
    change (2^r).factorization 2 + u.factorization 2=r
    rw [Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬2∣u by omega),add_zero]
  exact ⟨t,by rw [unit,t,e,Nat.mul_div_cancel_left _ (by positivity)]⟩

def cap (k : ℕ) (x : ℤ) :=
  let m := 2^k
  let a := (x%(m:ℕ)).toNat
  let d := Nat.gcd a m
  if 8*d ≤ m then 8*(d%3-1)+a/d%8 else 0

theorem capEq {x y : ℤ} {k : ℕ} (h : x ≡ y [ZMOD (2:ℤ)^k]) : cap k x=cap k y := by
  unfold Int.ModEq at h
  unfold cap
  dsimp only
  push_cast
  rw [h]

theorem gcdpow {x : ℕ} (hx : 0<x) (k : ℕ) :
    Nat.gcd x (2^k)=2^(min (order x) k) := by
  obtain ⟨a,b⟩ := splitAt hx
  by_cases u : k ≤ order x
  · rw [min_eq_right u,Nat.gcd_eq_right
      ((Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr u)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge u)
  have c : (unit x).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣unit x)).symm
  rw [min_eq_left (by omega),pow_add]
  calc
    _ = Nat.gcd (2^order x*unit x) (2^order x*2^d) := by rw [a]
    _ = _ := by rw [Nat.gcd_mul_left,(c.pow_right d).gcd_eq_one,mul_one]

theorem readCap {x k : ℕ} (hx : 0<x) (hk : k≤11) :
    cap k x = if order x+3≤k then atom x else 0 := by
  have eq : ((x:ℤ) % ((2^k:ℕ):ℤ)).toNat=x%(2^k) := by
    rw [←Int.natCast_emod,Int.toNat_natCast]
  have g : Nat.gcd (x%(2^k)) (2^k)=2^(min (order x) k) :=
    (Nat.mod_modEq x (2^k)).gcd_eq.trans (gcdpow hx k)
  unfold cap
  dsimp only
  rw [eq,g]
  have b : 8*2^(min (order x) k) ≤ (2:ℕ)^k ↔ order x+3 ≤ k := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,Nat.pow_le_pow_iff_right (by decide : 1<2)]
    omega
  rw [if_congr b rfl rfl]
  split
  next le =>
    rw [min_eq_left (by omega)]
    have t : (2^order x)%3-1=order x%2 :=
      (by decide +kernel : ∀ i : Fin 12, (2^i.val)%3-1=i.val%2) ⟨order x,by omega⟩
    have a : x%2^k/2^order x%8=unit x%8 := by
      have e : 2^k = 2^(order x)*2^(k-order x) := by
        rw [←pow_add,Nat.add_sub_of_le (by omega)]
      have d : 8 ∣ 2^(k-order x) := pow_dvd_pow 2 (by omega : 3≤k-order x)
      rw [e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d]
      rfl
    rw [t,a,atom]
  · rfl

theorem capZeros {x : ℕ} (hx : 0<x) (eq : cap 11 x=0) : 256∣x := by
  rw [readCap hx le_rfl] at eq
  have u := (splitAt hx).2
  have k : 8≤order x := by unfold atom at eq;split at eq <;> omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr k

theorem capSound {k n : ℕ} (hn : 0<n) (hk : k≤11) (h : cap k n≠0) :
    cap k n = atom n := by
  rw [readCap hn hk] at h ⊢
  split at h <;> simp_all

theorem atomMul {n : ℕ} (hn : 0<n) (r : ℕ) :
    atom (2^r*n)=8*((r%2+atom n/8)%2)+atom n%8 := by
  obtain ⟨a,b⟩ := splitAt hn
  have e : 2^r*n=2^(r+order n)*unit n := by rw [pow_add,mul_assoc,a]
  obtain ⟨u,v⟩ := decomp b e
  unfold atom
  rw [u,v]
  omega

end OMA.SecondDyad

namespace OMA.SecondDyad

def roots : List ℤ := [-3,-1,1,3]
def multiplier (d : ℤ) : ℕ := if d=1 ∨ d= -1 then 29 else 19

theorem rootData {d : ℤ} (hd : d ∈ roots) :
    f d=0 ∧ ∃ h j : ℤ, lin d=16*h ∧ quad d=4*j ∧ h%2=1 ∧
      ((h=3 ∧ multiplier d=29) ∨ (h=45 ∧ multiplier d=19)) := by
  simp [roots] at hd
  rcases hd with hd|hd|hd|hd <;> subst d <;>
    first
    | exact ⟨by decide,3,7,by decide⟩
    | exact ⟨by decide,3,-7,by decide⟩
    | exact ⟨by decide,45,441,by decide⟩
    | exact ⟨by decide,45,-441,by decide⟩

theorem spread {Y : ℕ} (oy : Y%2=1) :
    ∃ d ∈ roots, ∃ w : ℕ, (Y:ℤ)=d+8*w := by
  let d : ℤ := ((Y+3)%8:ℕ)- (3:ℤ)
  refine ⟨d,?_,(Y+3)/8,by unfold d;omega⟩
  simp [roots,d];omega

theorem divisible {r w : ℕ} {T R : ℤ} (odd : R%2=1)
    (e : (8*w:ℕ)*R=(2:ℤ)^r*T) : 2^r ∣ 8*w := by
  have t := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at t
  have c := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣R.natAbs)
  exact (c.pow_left r).dvd_of_dvd_mul_right ⟨T.natAbs,t⟩

theorem large {X Y : ℕ} (eq : F Y=4*F X) (px : 0<X) (dx : X%128=0)
    (oy : Y%2=1) :
    ∃ (r a b : ℕ) (d : ℤ), 7 ≤ r ∧ a%2=1 ∧ d ∈ roots ∧ X=2^r*a ∧
      (Y:ℤ)=d+(2:ℤ)^r*b ∧ b%32=multiplier d*a%32 := by
  obtain ⟨d,hd,w,wy⟩ := spread oy
  obtain ⟨fd,h,j,lh,qj,oh,code⟩ := rootData hd
  obtain ⟨sx,oa⟩ := splitAt px
  let r := order X
  let a := unit X
  have high : 7≤r := (Nat.prime_two.pow_dvd_iff_le_factorization px.ne').mp
    (Nat.dvd_of_mod_eq_zero dx : 128 ∣ X)
  have x : X=2^r*a := sx.symm
  have xx : (X:ℤ)=(2:ℤ)^r*a := by exact_mod_cast x
  let c := (2:ℤ)^(r-7)
  have pr : (2:ℤ)^r=128*c := by
    unfold c
    rw [show (128:ℤ)=(2:ℤ)^7 by rfl,←pow_add,Nat.add_sub_of_le high]
  have nz : (16:ℤ)*2^r≠0 := by positivity
  obtain ⟨u,e⟩ := taylor 0 X
  rw [zero_add,show f 0=0 by decide,show lin 0= -36 by decide,show quad 0=0 by decide,xx] at e
  let T := -9*(a:ℤ)+32*(c*2^r*(a:ℤ)^3*u)
  have scale : f Y=16*(2:ℤ)^r*T := by
    rw [curve eq,xx,e]
    unfold T;rw [pr];ring
  obtain ⟨s,fy⟩ := taylor d (8*(w:ℤ))
  rw [←wy,fd,lh,qj] at fy
  let R := h+2*w*j+4*(w:ℤ)^2*s
  have orr : R%2=1 := by
    rw [show R=h+2*((w:ℤ)*j+2*(w:ℤ)^2*s) by unfold R;ring]
    omega
  have mul : ((8*w:ℕ):ℤ)*R=(2:ℤ)^r*T := by
    apply mul_left_cancel₀ (show (16:ℤ) ≠ 0 by decide)
    rw [←mul_assoc 16 (2^r),←scale,fy]
    unfold R;push_cast;ring
  obtain ⟨b,hb⟩ := divisible orr mul
  have y : (Y:ℤ)=d+(2:ℤ)^r*b := by rw [wy];congr 1;exact_mod_cast hb
  refine ⟨r,a,b,d,high,oa,hd,x,y,?_⟩
  obtain ⟨v,q⟩ := taylor d ((2:ℤ)^r*b)
  rw [←y,fd,lh,qj] at q
  have step : h*b+32*(c*(b:ℤ)^2*(j+32*c*b*v))=T := by
    apply mul_left_cancel₀ nz
    rw [←scale,q,pr]
    ring
  unfold T at step
  rcases code with ⟨rfl,z⟩|⟨rfl,z⟩ <;> rw [z] <;> omega

end OMA.SecondDyad

namespace OMA.SecondDyad

abbrev Form := ℤ × ℤ × ℤ
def forms : List Form := [
    (0,0,2),(0,0,3),(0,0,5),(0,0,7),(1,0,0),(0,1,0),
    (1,0,-1),(1,0,1),(0,1,-1),(0,1,1),(-1,1,0),(1,1,0),
    (1,0,-2),(1,0,2),(0,1,-2),(0,1,2),(-1,1,-1),(-1,1,1),
    (1,1,-1),(1,1,1),(1,0,-3),(1,0,3),(0,1,-3),(-1,1,-2),
    (-1,1,2),(1,1,-2),(1,1,2),(2,1,0),(4,-1,0),(2,1,-1),
    (2,1,1),(-1,2,-1),(-1,2,1),(2,-1,1),(2,-1,-1),(1,1,-3),
    (1,1,3),(-1,1,-3),(2,1,-3),(2,1,3),(-1,2,-3),(-1,2,3),
    (2,-1,3),(4,-1,9),(4,-1,-9),(-1,2,0),(2,-1,2),(2,-1,-2)]

def expr (x y : ℤ) (w : Form) : ℤ := w.1*x+w.2.1*y+w.2.2
def row (X Y : ℕ) : List ℕ :=
  [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]

theorem agreement {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) :
    (row X Y).map (fun t : ℕ => (t:ℤ)) = forms.map (expr X Y) := by
  simp only [row,forms,List.map_cons,List.map_nil,List.cons.injEq,expr]
  norm_num
  repeat' first | apply And.intro | rfl | trivial | omega

private theorem grab {α : Type} (l : List α) (a : α) {n : ℕ}
    (t : n<l.length) : l.getD n a = l[n] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem t];rfl
private theorem miss {α : Type} (l : List α) (a : α) {n : ℕ}
    (t : l.length≤n) : l.getD n a = a := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none t];rfl

theorem rowPos {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) (i : ℕ) :
    0 < (row X Y).getD i 1 := by
  by_cases t : i < (row X Y).length
  · rw [grab _ _ t]
    exact lines gap le _ (List.getElem_mem t)
  · rw [miss _ _ (Nat.le_of_not_gt t)]
    decide

def axis (i : ℕ) : Form := forms.getD i (0,0,1)
theorem evaluate {X Y i : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) (hi : i<48) :
    ((row X Y).getD i 1 : ℤ) = expr X Y (axis i) := by
  have a : i < (row X Y).length := hi
  have b : i < forms.length := hi
  have c := agreement gap le
  have e : i < ((row X Y).map (fun t : ℕ => (t:ℤ))).length := by rw [List.length_map];exact a
  have r := congrArg (fun v : List ℤ => v.getD i 1) c
  rw [grab _ _ e,grab (forms.map (expr X Y)) 1 (n:=i) (by rw [List.length_map];exact b),
    List.getElem_map,List.getElem_map] at r
  rw [axis,grab _ _ a,grab _ _ b]
  exact r

def pack : List ℕ → ℕ
  | [] => 0
  | a :: xs => a+16*pack xs

theorem packed {L : List ℕ} (bd : ∀ x∈L, x<16) (i : ℕ) (hi : i<L.length) :
    digit (pack L) i = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have ha := bd a (by simp)
    cases i with
    | zero => simp [pack,digit,Nat.mod_eq_of_lt ha]
    | succ i =>
      have t : i < xs.length := by simpa using hi
      have u : (a+16*pack xs)/16=pack xs := by
        rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
      rw [List.getElem_cons_succ,←ih (fun x hx => bd _ (by simp [hx])) i t]
      unfold digit
      rw [pack,show 4*(i+1)=4+4*i by omega,pow_add,←Nat.div_div_eq_div_mul,
        show (2:ℕ)^4=16 by rfl,u]

theorem packedForms (g : Form → ℕ) (bound : ∀ t∈forms, g t<16)
    {i : ℕ} (hi : i<48) : digit (pack (forms.map g)) i=g (axis i) := by
  have h : i<forms.length := hi
  have e : i<(forms.map g).length := by rw [List.length_map];exact h
  rw [packed (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact bound y hy) _ e,List.getElem_map,axis,grab _ _ h]

theorem capBound (k : ℕ) (x : ℤ) : cap k x<16 := by
  unfold cap
  dsimp only
  split <;> omega

def rawList : List ℕ := rawTable.map Prod.fst
def low (x y : ℕ) := pack (forms.map (fun w => cap 11 (expr x y w)))

theorem lowDigit (x y : ℕ) {i : ℕ} (hi : i<48) :
    digit (low x y) i = cap 11 (expr x y (axis i)) :=
  packedForms _ (fun _ _ => capBound _ _) hi

def shift (s w : ℕ) := if w=0 then 0 else 8*((s+w/8)%2)+w%8
def observed (a b s : ℕ) (d : ℤ) (w : Form) : ℕ :=
  let t := w.2.1*d + w.2.2
  if t=0 then shift s (cap 5 (w.1*a+w.2.1*b)) else cap 7 t
def high (a b s : ℕ) (d : ℤ) := pack (forms.map (observed a b s d))

theorem highDigit (a b s : ℕ) (d : ℤ) {i : ℕ} (hi : i<48) :
    digit (high a b s d) i = observed a b s d (axis i) := by
  apply packedForms _ _ hi
  intro w hw
  unfold observed
  dsimp only
  split
  · unfold shift;split <;> omega
  · exact capBound _ _

end OMA.SecondDyad

namespace OMA.SecondDyad
open Finset

theorem xorBit (a b i : ℕ) : bit (a ^^^ b) i ≡ bit a i+bit b i [MOD 2] := by
  unfold bit
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem andBit (a b i : ℕ) : bit (a &&& b) i = bit a i*bit b i := by
  unfold bit
  rw [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem bitSum (k n : ℕ) (f g : ℕ → ℕ)
    (h : ∀ i<n, bit (f i) k ≡ g i [MOD 2]) :
    bit (foldX n f) k ≡ ∑ i ∈ range n, g i [MOD 2] := by
  induction n with
  | zero => simp [foldX,bit,Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ]
    change bit (foldX n f ^^^ f n) k ≡ _ [MOD 2]
    exact (xorBit _ _ _).trans ((ih (fun i hi => h i (by omega))).add (h n (by omega)))

theorem column {k i : ℕ} (hk : k<180) (hi : i<48) (I U : ℕ → ℕ)
    (e : digit (fullTable.getD k 0) i = 8*(I i%2)+U i) (lo : U i<8) :
    bit (ep.getD i 0) k ≡ U i/2 [MOD 2] ∧
    bit (om.getD i 0) k ≡ (U i+1)/4 [MOD 2] ∧
    bit (va.getD i 0) k ≡ I i [MOD 2] := by
  obtain ⟨a,b,c⟩ := transpose k (List.mem_range.mpr hk) i (List.mem_range.mpr hi)
  rw [e] at a b c
  refine ⟨?_,?_,?_⟩ <;> unfold Nat.ModEq <;> omega

end OMA.SecondDyad

namespace OMA.SecondDyad

def decode (d r : ℕ) := reverseIndex.getD (d/2) 0 / 2^(8*r) % 256
def atX (a : ℕ) := 4*F (8*a)%32768/128
def atY (b d : ℕ) := F (8*b+d)%32768/128
def ends := [1,3,5,7]
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem graph : ∀ d ∈ ends, ∀ b ∈ List.range 256, decode d (atY b d)=b := by
  decide +kernel

def ready (x y : ℕ) : Prop :=
  low x y ∈ rawList ∧
  (digit (low x y) 18=0 → (4*(x:ℤ)-y+9)%256=0) ∧
  (digit (low x y) 19=0 → (4*(x:ℤ)-y-9)%256=0)

instance (x y : ℕ) : Decidable (ready x y) := by unfold ready;infer_instance

def audit (d : ℕ) : Prop := ∀ a ∈ List.range 256, a%16 ≠ 0 →
    ready (8*a) (8*decode d (atX a)+d)
instance (d : ℕ) : Decidable (audit d) := by unfold audit;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem first : audit 1 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem third : audit 3 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem fifth : audit 5 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem seventh : audit 7 := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem allLow : ∀ d ∈ ends, audit d := by
  intro d hd
  simp [ends] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact first
  · exact third
  · exact fifth
  · exact seventh

def centers : List ℤ := [-3,-1,1,3]
def coeff (d : ℤ) : ℕ := if d=1 ∨ d= -1 then 29 else 19
def hiGood (a b s : ℕ) (d : ℤ) : Prop :=
  high a b s d ∈ rawList ∧ ∀ i ∈ List.range 48, digit (high a b s d) i≠0
instance (a b s : ℕ) (d : ℤ) : Decidable (hiGood a b s d) := by unfold hiGood;infer_instance

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem allHigh : ∀ d ∈ centers, ∀ a ∈ List.range 32, a%2=1 →
    ∀ s ∈ List.range 2, hiGood a (coeff d*a%32) s d := by decide +kernel

end OMA.SecondDyad

namespace OMA.SecondDyad

def Valid (X Y R : ℕ) : Prop :=
  R ∈ rawList ∧
  (∀ i<48, digit R i≠0 → digit R i=atom ((row X Y).getD i 1)) ∧
  (∀ i, (i=18 ∨ i=19) → digit R i=0 →
     atom ((row X Y).getD i 1)=16-atom ((row X Y).getD (i+25) 1))

theorem small {X Y : ℕ} (eq : F Y=4*F X) (dx : X%8=0) (oy : Y%2=1)
    (lo : X%128≠0) : ready (X%2048) (Y%2048) := by
  let a := X%2048/8
  let b := Y%2048/8
  let d := Y%8
  have ha : a<256 := by unfold a;omega
  have hb : b<256 := by unfold b;omega
  have hd : d∈ends := by simp [d,ends];omega
  have nz : a%16≠0 := by unfold a;omega
  have x : X%2048=8*a := by unfold a;omega
  have y : Y%2048=8*b+d := by unfold b d;omega
  have xx := lowCurve eq dx oy
  rw [x,y] at xx
  have e : atY b d=atX a := congrArg (fun u : ℕ => u/128) xx
  have u := graph d hd b (List.mem_range.mpr hb)
  rw [e] at u
  have v := allLow d hd a (List.mem_range.mpr ha) nz
  rw [x,y,←u]
  exact v

theorem joinUnits {a b : ℕ} (x : 0<a) (y : 0<b)
    (da : 256∣(a:ℤ)) (db : 256∣(b:ℤ))
    (caseEq : G (13+(4*(a:ℤ)-b))=4*G (-8+((a:ℤ)+b)) ∨
       G (13+(4*(-(a:ℤ))-(-(b:ℤ))))=4*G (-8+((-(a:ℤ))+(-(b:ℤ))))) :
    atom a=16-atom b := by
  obtain ⟨ea,oa⟩ := splitAt x
  obtain ⟨eb,ob⟩ := splitAt y
  have hu : (a:ℤ)=2^order a*(unit a:ℤ) := by exact_mod_cast ea.symm
  have hv : (b:ℤ)=2^order b*(unit b:ℤ) := by exact_mod_cast eb.symm
  unfold atom
  rcases caseEq with c|c
  · obtain ⟨f,t⟩ := coupled da db c hu hv (by omega) (by omega)
    omega
  · have u : -(a:ℤ)=2^order a*(-(unit a:ℤ)) := by rw [hu,mul_neg]
    have v : -(b:ℤ)=2^order b*(-(unit b:ℤ)) := by rw [hv,mul_neg]
    obtain ⟨f,t⟩ := coupled (dvd_neg.mpr da) (dvd_neg.mpr db) c u v (by omega) (by omega)
    omega

theorem lowValid {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : F Y=4*F X) (dx : X%8=0) (oy : Y%2=1) (lo : X%128≠0) :
    Valid X Y (low (X%2048) (Y%2048)) := by
  obtain ⟨inside,up,dn⟩ := small eq dx oy lo
  have rem (i : ℕ) (hi : i<48) :
      digit (low (X%2048) (Y%2048)) i=cap 11 ((row X Y).getD i 1) := by
    rw [lowDigit _ _ hi,evaluate gap le hi]
    apply capEq
    have x : ((X%2048:ℕ):ℤ) ≡ X [ZMOD (2:ℤ)^11] := by unfold Int.ModEq;omega
    have y : ((Y%2048:ℕ):ℤ) ≡ Y [ZMOD (2:ℤ)^11] := by unfold Int.ModEq;omega
    exact ((x.mul_left _).add (y.mul_left _)).add_right _
  refine ⟨inside,?_,?_⟩
  · intro i hi h
    rw [rem i hi] at h ⊢
    exact capSound (rowPos gap le i) le_rfl h
  intro i chi hole
  have h := hole
  rw [rem i (by omega)] at h
  have d := capZeros (rowPos gap le i) h
  have a : 256∣(((row X Y).getD i 1):ℤ) := by exact_mod_cast d
  have b := evaluate (i:=i+25) gap le (by omega)
  have c := evaluate (i:=i) gap le (by omega)
  have u := curve eq
  apply joinUnits (rowPos gap le i) (rowPos gap le (i+25)) a
  · rw [b,Int.dvd_iff_emod_eq_zero]
    rcases chi with rfl|rfl
    · have v := up hole
      change (4*(X:ℤ) + (-1)*(Y:ℤ)+9)%256=0
      omega
    · have v := dn hole
      change (4*(X:ℤ) + (-1)*(Y:ℤ)+ -9)%256=0
      omega
  · rw [b,c]
    rcases chi with rfl|rfl
    · left
      change G (13+(4*(1*(X:ℤ)+1*(Y:ℤ)+ -1)-(4*(X:ℤ)+(-1)*(Y:ℤ)+9))) =
         4*G (-8+(1*(X:ℤ)+1*(Y:ℤ)+ -1+(4*(X:ℤ)+(-1)*(Y:ℤ)+9)))
      have t := onCurve u
      dsimp only at t
      simp only [one_mul,neg_one_mul,sub_eq_add_neg] at t ⊢
      exact t
    · right
      change G (13+(4*(-(1*(X:ℤ)+1*(Y:ℤ)+1))-(-(4*(X:ℤ)+(-1)*(Y:ℤ)+ -9)))) =
         4*G (-8+((-(1*(X:ℤ)+1*(Y:ℤ)+1))+(-(4*(X:ℤ)+(-1)*(Y:ℤ)+ -9))))
      have t := negative u
      dsimp only at t
      simp only [one_mul,neg_one_mul,sub_eq_add_neg] at t ⊢
      exact t

end OMA.SecondDyad

namespace OMA.SecondDyad
open Finset

theorem highForm {X Y a b r N : ℕ} {d : ℤ} (w : Form)
    (hr : 7≤r) (hx : X=2^r*a) (hy : (Y:ℤ)=d+2^r*b) (hn : 0<N)
    (form : (N:ℤ)=expr X Y w)
    (ok : observed (a%32) (b%32) (r%2) d w ≠ 0) :
    observed (a%32) (b%32) (r%2) d w=atom N := by
  let V : ℤ := w.1*a+w.2.1*b
  let C : ℤ := w.2.1*d+w.2.2
  have x : (X:ℤ)=(2:ℤ)^r*a := by exact_mod_cast hx
  have e : (N:ℤ)=2^r*V+C := by rw [form,expr,x,hy];unfold V C;ring
  unfold observed at ok ⊢
  dsimp only at ok ⊢
  by_cases z : C=0
  · rw [if_pos z] at ok ⊢
    rw [z,add_zero] at e
    have pv : 0<V := pos_of_mul_pos_right (e ▸ (by exact_mod_cast hn : (0:ℤ)<N))
      (by positivity : (0:ℤ)≤2^r)
    let v := V.toNat
    have vv : (v:ℤ)=V := Int.toNat_of_nonneg pv.le
    have vn : 0<v := by unfold v;omega
    have ev : N=2^r*v := by rw [←vv] at e;exact_mod_cast e
    have ca : ((a%32:ℕ):ℤ) ≡ a [ZMOD (2:ℤ)^5] := by unfold Int.ModEq;omega
    have cb : ((b%32:ℕ):ℤ) ≡ b [ZMOD (2:ℤ)^5] := by unfold Int.ModEq;omega
    have h : w.1*((a%32:ℕ):ℤ)+w.2.1*((b%32:ℕ):ℤ) ≡ v [ZMOD (2:ℤ)^5] := by
      rw [vv];exact (ca.mul_left _).add (cb.mul_left _)
    rw [capEq h] at ok ⊢
    have nv : cap 5 v≠0 := by intro bad;rw [shift,if_pos bad] at ok;exact ok rfl
    rw [shift,if_neg nv,capSound vn (by decide) nv,ev,atomMul vn]
  · rw [if_neg z] at ok ⊢
    have t : C ≡ (N:ℤ) [ZMOD (2:ℤ)^7] := by
      rw [e,Int.modEq_iff_dvd,add_sub_cancel_right]
      exact (pow_dvd_pow (2:ℤ) hr).trans (dvd_mul_right _ _)
    rw [capEq t] at ok ⊢
    exact capSound hn (by decide) ok

theorem highValid {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X) (eq : F Y=4*F X)
    (px : 0<X) (dx : X%128=0) (oy : Y%2=1) : ∃ R, Valid X Y R := by
  obtain ⟨r,a,b,d,hr,oa,hd,hx,hy,link⟩ := large eq px dx oy
  have e : b%32=coeff d*(a%32)%32 := by
    change b%32=multiplier d*(a%32)%32
    rw [Nat.mul_mod_mod,link]
  have g := allHigh d hd (a%32) (List.mem_range.mpr (by omega)) (by omega) (r%2)
    (List.mem_range.mpr (by omega))
  rw [←e] at g
  obtain ⟨mem,known⟩ := g
  refine ⟨_,mem,?_,?_⟩
  · intro i hi ok
    rw [highDigit _ _ _ _ hi] at ok ⊢
    exact highForm _ hr hx hy (rowPos gap le i) (evaluate gap le hi) ok
  · intro i h bad
    exact (known i (List.mem_range.mpr (by omega)) bad).elim

theorem dyadicCases {n m : ℕ} (gap : n+7≤ m) (eq : F (m+4)=4*F (n+4))
    (M : order (lcmInterval n 7)=order (lcmInterval m 7)) :
    ∃ R, Valid (n+4) (m+4) R := by
  obtain ⟨x,y⟩ := branches eq M
  have bound := limit (m:=m) (n:=n) eq
  by_cases dx : (n+4)%128=0
  · exact highValid (by omega) (by omega) eq (by omega) dx y
  · exact ⟨_,lowValid (by omega) (by omega) eq x y dx⟩

end OMA.SecondDyad

/- Extract the two masks used by the second pair. -/
namespace OMA.SecondDyad
open Finset
def masks : List (ℕ × ℕ) := [(0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800,1),
    (0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000,0)]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem maskValues : ∀ t ∈ masks, bitsOf t.1 = (2^180-1)*t.2 := by decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem maskBits : ∀ t ∈ masks, ∀ i ∈ List.range 180, bit ((2^180-1)*t.2) i = t.2 := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem coded {k : ℕ} (I U : ℕ → ℕ) (hk : k<180)
    (e : ∀ i<48, digit (fullTable.getD k 0) i = 8*(I i%2)+U i)
    (lo : ∀ i<48, U i<8) :
    ∀ t ∈ masks, (∑ i ∈ range 48, ∑ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=t.2 := by
  intro t ht
  have h : bit (bitsOf t.1) k ≡ (∑ i ∈ range 48, ∑ j ∈ range (i+1),
      if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0) [MOD 2] := by
    unfold bitsOf
    refine bitSum _ _ _ _ (fun i hi => bitSum _ _ _ _ (fun j hj => ?_))
    have hy : j<48 := by omega
    obtain ⟨x,v,r⟩ := column hk hi I U (e i hi) (lo i hi)
    obtain ⟨y,w,s⟩ := column hk hy I U (e j hy) (lo j hy)
    split
    · refine (xorBit _ _ _).trans (((xorBit _ _ _).trans ?_).add ?_)
      · rw [andBit,andBit]
        exact (x.mul y).add (v.mul s)
      · rw [andBit]
        exact w.mul r
    · simp [bit,Nat.ModEq]
  have small : t.2<2 := (by decide +kernel : ∀ t ∈ masks, t.2<2) t ht
  rw [maskValues t ht,maskBits t ht k (List.mem_range.mpr hk)] at h
  unfold Nat.ModEq at h
  exact h.symm.trans (Nat.mod_eq_of_lt small)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem interpreted (I U : ℕ → ℕ) (R j W : ℕ) (row : (R,j,W) ∈ rawTable)
    (lo : ∀ i<48, U i<8) (od : ∀ i<48, U i%2=1)
    (known : ∀ i<48, digit R i ≠ 0 → digit R i=8*(I i%2)+U i)
    (link : ∀ i, (i=18 ∨ i=19) → digit R i=0 →
      8*(I i%2)+U i = 16-(8*(I (i+25)%2)+U (i+25))) :
    ∀ t ∈ masks, (∑ i ∈ range 48, ∑ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=t.2 := by
  obtain ⟨bound,uniq,go⟩ := complete (R,j,W) row
  change j<48 at bound
  let z := if j=0 then 1 else 8*(I j%2)+U j
  have ok : z ∈ options j := by
    have a := lo j bound
    have b := od j bound
    simp [options,z]
    split_ifs <;> simp
    omega
  obtain ⟨hk,e⟩ := go z ok
  have fillEq (i : ℕ) (hi : i<48) (h : ¬(i=18 ∨ i=19)) : fill R z i=8*(I i%2)+U i := by
    unfold fill
    split
    next eq =>
      have q : i=18 ∨ i=19 ∨ (i=j ∧ i≠0) := uniq i (List.mem_range.mpr hi) eq
      have r : i=j := by omega
      have nz : j≠0 := by omega
      rw [r];simp [z,nz]
    next ne => exact known i hi ne
  refine coded (k:=slot W z) I U hk ?_ lo
  intro i hi
  have w : digit (fullTable.getD (slot W z) 0) i = resolved R z i := e i (List.mem_range.mpr hi)
  rw [w,resolved]
  split
  next f => rw [fillEq _ (by omega) (by omega)];exact (link _ f.1 f.2).symm
  next f =>
    by_cases v : i=18 ∨ i=19
    · have b : digit R i ≠ 0 := fun q => f ⟨v,q⟩
      rw [fill,if_neg b,known _ hi b]
    · exact fillEq _ hi v


def Profiles : Prop :=
  let data := masks
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  (lcmInterval n 7).factorization 2 = (lcmInterval m 7).factorization 2 →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  ∃ I U : ℕ → ℕ, (∀ i<48, U i<8 ∧ Odd (U i) ∧ ∃ a : ℕ,
      L.getD i 1=2^(I i)*(U i+8*a)) ∧
    ∀ t ∈ data, (∑ i ∈ range 48, ∑ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=t.2

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem dyadicProfiles : Profiles := by
  intro n m gap eq M
  let X := n+4
  let Y := m+4
  let L := row X Y
  have lim := limit (n:=n) (m:=m) eq
  have pos (i : ℕ) : 0<L.getD i 1 := rowPos (by unfold X Y;omega) (by unfold X Y;omega) i
  let I := fun i => order (L.getD i 1)
  let U := fun i => unit (L.getD i 1)%8
  have lo (i : ℕ) (_ : i<48) : U i<8 := Nat.mod_lt _ (by decide)
  have od (i : ℕ) (_ : i<48) : U i%2=1 := by
    have a := (splitAt (pos i)).2
    unfold U;omega
  obtain ⟨R,mem,known,link⟩ := dyadicCases gap eq M
  obtain ⟨⟨w,j,v⟩,a,rfl⟩ := List.mem_map.mp mem
  refine ⟨I,U,?_,interpreted I U w j v a lo od known link⟩
  intro i hi
  refine ⟨lo i hi,Nat.odd_iff.mpr (od i hi),unit (L.getD i 1)/8,?_⟩
  change L.getD i 1=2^(I i)*(U i+8*(unit (L.getD i 1)/8))
  unfold U
  rw [Nat.mod_add_div]
  exact (splitAt (pos i)).1.symm


end OMA.SecondDyad

namespace OMA.SecondDyad
open Finset

theorem parity (n : ℕ) : (-1:ℤ)^n=(-1:ℤ)^(n%2) := by
  calc
    _ = (-1:ℤ)^(n%2+2*(n/2)) := congrArg (fun i : ℕ => (-1:ℤ)^i) (Nat.mod_add_div n 2).symm
    _ = _ := by rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

theorem dyadUnit {a i u t : ℕ} (e : a=2^i*(u+8*t)) (lo : u<8) (od : Odd u) :
    a.factorization 2=i ∧ a / 2^(a.factorization 2)=u+8*t ∧ Odd (u+8*t) ∧
      jacobiSym 2 (u+8*t) = (-1) ^ ((u+1)/4) := by
  have m := Nat.odd_iff.mp od
  have o : Odd (u+8*t) := Nat.odd_iff.mpr (by omega)
  have k : a.factorization 2=i := by
    rw [e,Nat.factorization_mul (pow_ne_zero _ (by decide)) o.pos.ne']
    change (2^i).factorization 2 + (u+8*t).factorization 2 = i
    rw [Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬2∣u+8*t by omega),add_zero]
  refine ⟨k,by rw [k,e,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))],o,?_⟩
  rw [jacobiSym.at_two o,ZMod.χ₈_nat_eq_if_mod_eight,
    show (u+8*t)%2=1 by omega,show (u+8*t)%8=u by omega]
  have h : u=1 ∨ u=3 ∨ u=5 ∨ u=7 := by omega
  rcases h with h|h|h|h <;> subst u <;> decide

theorem dyadPair {a b i j u v t s : ℕ}
    (ea : a=2^i*(u+8*t)) (la : u<8) (oa : Odd u)
    (eb : b=2^j*(v+8*s)) (lb : v<8) (ob : Odd v) :
    let A := a / 2^(a.factorization 2)
    let B := b / 2^(b.factorization 2)
    qrSign A B * jacobiSym 2 A^(b.factorization 2) * jacobiSym 2 B^(a.factorization 2)
    = (-1)^(u/2*(v/2) + (u+1)/4*j + (v+1)/4*i) := by
  obtain ⟨ai,au,ao,ah⟩ := dyadUnit ea la oa
  obtain ⟨bj,bv,bo,bh⟩ := dyadUnit eb lb ob
  have m1 : (u+8*t)/2 ≡ u/2 [MOD 2] := by unfold Nat.ModEq;omega
  have m2 : (v+8*s)/2 ≡ v/2 [MOD 2] := by unfold Nat.ModEq;omega
  have mt : ((u+8*t)/2*((v+8*s)/2))%2=(u/2*(v/2))%2 := m1.mul m2
  dsimp only
  rw [au,bv,ai,bj,qrSign.neg_one_pow ao bo,ah,bh,←pow_mul,←pow_mul,
    ←pow_add,←pow_add]
  rw [parity,parity (u/2*(v/2) + (u+1)/4*j + (v+1)/4*i)]
  congr 1
  omega

theorem powers (s : Finset ℕ) (f : ℕ → ℕ) :
    ∏ i ∈ s, (-1:ℤ)^(f i) = (-1)^(∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha,sum_insert ha,ih,pow_add]

theorem dyadic (mask d : ℕ) (L I U : ℕ → ℕ) (b : ℕ)
    (dat : ∀ i<d, U i<8 ∧ Odd (U i) ∧ ∃ a : ℕ, L i=2^(I i)*(U i+8*a))
    (chk : (∑ i ∈ range d, ∑ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=b) :
    let v := fun x : ℕ => x.factorization 2
    let u := fun x : ℕ => x/2^(v x)
    (∏ i ∈ range d, ∏ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j) then
      qrSign (u (L i)) (u (L j)) * jacobiSym 2 (u (L i))^(v (L j)) *
        jacobiSym 2 (u (L j))^(v (L i)) else 1) = (-1)^b := by
  let a := fun i j : ℕ => if mask.testBit (i*(i+1)/2+j) then
    U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0
  dsimp only
  calc
    _ = ∏ i ∈ range d, ∏ j ∈ range (i+1), (-1:ℤ)^(a i j) := by
      refine prod_congr rfl (fun i hi => prod_congr rfl (fun j hj => ?_))
      obtain ⟨li,oi,t,ti⟩ := dat i (mem_range.mp hi)
      obtain ⟨lj,oj,s,sj⟩ := dat j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) (mem_range.mp hi))
      unfold a
      split
      · exact dyadPair ti li oi sj lj oj
      · rw [pow_zero]
    _ = (-1:ℤ)^(∑ i ∈ range d, ∑ j ∈ range (i+1), a i j) := by simp only [powers]
    _ = _ := by rw [parity,show (∑ i ∈ range d, ∑ j ∈ range (i+1), a i j)%2=b from chk]

theorem readMasks :
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800,
     1,0x4116830,0x848f800068800168001144001f13100007,1),
    (0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000,
     0,0x7fffe79,0x284038000a8810108081154001c0314100b,0)]
  ∀ t ∈ data, (t.1,t.2.1) ∈ masks := by decide +kernel

end OMA.SecondDyad

open Finset in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem OMA.dyad :
  let v := fun p a : ℕ => a.factorization p
  let u := fun p a : ℕ => a / p^(v p a)
  let h := fun p a b : ℕ =>
    if p=2 then qrSign (u p a) (u p b) * jacobiSym 2 (u p a)^(v p b) *
      jacobiSym 2 (u p b)^(v p a)
    else jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
      jacobiSym (u p b) p^(v p a)
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800,
     1,0x4116830,0x848f800068800168001144001f13100007,1),
    (0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000,
     0,0x7fffe79,0x284038000a8810108081154001c0314100b,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  let p : ℕ := 2;
    (p≤5 → v p (lcmInterval n 7) = v p (lcmInterval m 7)) →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  ∀ t ∈ data, (∏ i ∈ range 48, ∏ j ∈ range (i+1),
    if t.1.testBit (i*(i+1)/2+j) then h p (L.getD i 1) (L.getD j 1) else 1) =
      (-1)^(if p=2 then t.2.1 else if p=3 then
        t.2.2.1 / 2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1 / 2^((X%25*50+Y%25)%140)%2 else if p=7 then t.2.2.2.2 else 0) := by
  intro v u h data F n m gap eq p lc X Y L t ht
  obtain ⟨I,U,dat,checksum⟩ :=
    OMA.SecondDyad.dyadicProfiles n m gap eq (lc (show 2 ≤ 5 by decide))
  have check := checksum (t.1,t.2.1) (OMA.SecondDyad.readMasks t ht)
  have direct := OMA.SecondDyad.dyadic t.1 48 (fun i => L.getD i 1) I U t.2.1 dat check
  simp only [h,p,if_pos rfl]
  exact direct

section
/-
# The two residue signs at 3 and 5

Use the common valuation of the interval lcms to choose two centers among
the seven roots. A form's digit records its valuation modulo two and the
square class of its leading unit. The digit 4 denotes missing information.
The bit-column calculation adapts the XOR fold in KoukiHama's dyadic
proof for the parent branch, with the extra sign for 3.

For valuation below four we lift pairs of residues one digit at a time.
The intermediate lists only guide the search. Lean checks every extension
of every pair, including the transition to the empty list. A Taylor
expansion supplies up to two additional digits of the curve equation.
Usually at most one digit is missing. Near the two intersections
±(-8/5,13/5), the divided differences link the missing digits on the
two lines, so four completions suffice there as well.

For larger valuations, write X = a + p^r U and Y = b + p^r V.
On a line through (a,b), eliminate Y using its divided difference and
read the first nonzero Taylor coefficient at a. This treats both the
quadratic tangencies at ±3 and the cubic tangency at zero. At 3 one
extra digit comes from the second coefficient. At 5 we also use the
cubic identity in the low valuation search.
-/


namespace OMA.Small
open Finset
def nonsq (p : ℕ) (z : ℤ) : Bool := z % p == 2 || (p == 5 && z % p == 3)

-- The XOR fold is adapted from @KoukiHama's dyadic proof, PR #420107.
-- Here a machine word packs the 48 columns of one profile.
def colRow (p t ev un i : ℕ) : ℕ :=
  ((t >>> (i*(i+1)/2)) % 2^(i+1)) &&&
    ((if ev.testBit i then (if p = 3 then ev ^^^ un else un) else 0) ^^^
      (if un.testBit i then ev else 0))

def colFold (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r ^^^ f i) n

def colParity (n x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i r => r ^^ x.testBit i) n

def signBit (p t ev un : ℕ) : ℕ :=
  (colParity 48 (colFold 48 (colRow p t ev un))).toNat

def word (g : ℕ → Bool) : ℕ := colFold 48 (fun i => if g i then 2^i else 0)

lemma word_bit (g : ℕ → Bool) (i : ℕ) (hi : i < 48) : (word g).testBit i = g i := by
  let f := fun j : ℕ => if g j then 2^j else (0 : ℕ)
  have h (n : ℕ) : (colFold n f).testBit i = if i < n then g i else false := by
    induction n with
    | zero => simp [colFold]
    | succ n ih =>
      rw [show colFold (n+1) f = (colFold n f ^^^ f n) by rfl, Nat.testBit_xor, ih]
      by_cases e : n = i
      · subst n
        cases hb : g i <;> simp [f, hb]
      · have hz : (f n).testBit i = false := by
          cases hb : g n <;> simp [f, hb, e]
        rw [hz, Bool.xor_false]
        by_cases h' : i < n
        · rw [if_pos h', if_pos (show i < n+1 by omega)]
        · rw [if_neg h', if_neg (show ¬ i < n+1 by omega)]
  exact (h 48).trans (if_pos hi)

private lemma colParity_step (n x : ℕ) :
    colParity (n+1) x = (colParity n x ^^ x.testBit n) := rfl

private lemma colParity_zero (n : ℕ) : colParity n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [colParity_step, ih]

private lemma colParity_xor (n x y : ℕ) :
    colParity n (x ^^^ y) = (colParity n x ^^ colParity n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colParity_step, ih, Nat.testBit_xor, colParity_step, colParity_step]
    cases colParity n x <;> cases colParity n y <;>
      cases x.testBit n <;> cases y.testBit n <;> rfl

private lemma colParity_clip (p t ev un i m : ℕ) (h : i+1 ≤ m) :
    colParity m (colRow p t ev un i) = colParity (i+1) (colRow p t ev un i) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have e : (colRow p t ev un i).testBit m = false := by
      simp [colRow, Nat.not_lt_of_le h]
    rw [colParity_step, ih, e, Bool.xor_false]

private lemma colRow_bit (p t ev un i j : ℕ) (h : j < i+1) :
    (colRow p t ev un i).testBit j =
      (t.testBit (i*(i+1)/2+j) &&
        (((decide (p = 3) && (ev.testBit i && ev.testBit j)) ^^
          (un.testBit i && ev.testBit j)) ^^ (un.testBit j && ev.testBit i))) := by
  by_cases h3 : p = 3 <;> cases he : ev.testBit i <;> cases hu : un.testBit i <;>
    simp [colRow, h, he, hu, h3, Bool.xor_comm]

private def SQ (p : ℕ) (a : ℤ) (b : Bool) : Prop :=
  ∃ z : ZMod p, z ≠ 0 ∧ (a : ZMod p) = z^2 * 2^b.toNat

private lemma SQ.one {p : ℕ} [Fact p.Prime] : SQ p 1 false :=
  ⟨1, one_ne_zero, by simp⟩

private lemma SQ.neg {p : ℕ} (hp : p = 3 ∨ p = 5) :
    SQ p (-1) (decide (p = 3)) := by
  rcases hp with rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

private lemma SQ.unit {p : ℕ} (hp : p = 3 ∨ p = 5)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) : SQ p u (nonsq p u) := by
  let a := u % p
  have pa : 0 < (p : ℤ) := by omega
  have a0 : 0 ≤ a := Int.emod_nonneg _ pa.ne'
  have ap : a < (p : ℤ) := Int.emod_lt_of_pos _ pa
  have ha : a ≠ 0 := fun e => hu (Int.dvd_of_emod_eq_zero e)
  have he : (u : ZMod p) = (a : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff' _ _ p).mpr (Int.emod_emod _ _).symm
  have hb : nonsq p u = nonsq p a := by simp [a, nonsq]
  unfold SQ
  rw [he, hb]
  rcases hp with rfl | rfl
  · have : a = 1 ∨ a = 2 := by omega
    rcases this with h | h <;> rw [h] <;> exact ⟨1, by decide, by decide⟩
  · have : (a = 1 ∨ a = 2) ∨ (a = 3 ∨ a = 4) := by omega
    rcases this with h | h
    · rcases h with h | h <;> rw [h] <;> exact ⟨1, by decide, by decide⟩
    · rcases h with h | h <;> rw [h] <;> exact ⟨2, by decide, by decide⟩

private lemma sqTwo {p : ℕ} (hp : p = 3 ∨ p = 5) : (2 : ZMod p) ≠ 0 := by
  rcases hp with rfl | rfl <;> decide

private lemma SQ.mul {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    {x y : ℤ} {a b : Bool} (hx : SQ p x a) (hy : SQ p y b) :
    SQ p (x*y) (a ^^ b) := by
  obtain ⟨u, nu, eu⟩ := hx
  obtain ⟨v, nv, ev⟩ := hy
  have two : (2 : ZMod p) ≠ 0 := sqTwo hp
  have h2 : (2 : ZMod p)^a.toNat * 2^b.toNat =
      (2^(a && b).toNat)^2 * 2^(a ^^ b).toNat := by
    cases a <;> cases b <;> simp [sq]
  refine ⟨(u*v)*2^(a && b).toNat, mul_ne_zero (mul_ne_zero nu nv) (pow_ne_zero _ two), ?_⟩
  rw [Int.cast_mul, eu, ev, mul_mul_mul_comm, h2, mul_pow, mul_pow]
  exact (mul_assoc _ _ _).symm

private lemma SQ.pow {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    {x : ℤ} {a : Bool} (h : SQ p x a) (n : ℕ) :
    SQ p (x^n) (a && (n%2 == 1)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa using (SQ.one (p:=p))
  | succ n ih =>
    have parity : (a && ((n+1)%2 == 1)) = ((a && (n%2 == 1)) ^^ a) := by
      rw [Nat.add_mod]
      have h : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases h with h | h <;> rw [h] <;> cases a <;> rfl
    rw [pow_succ, parity]
    exact SQ.mul hp ih h

private lemma SQ.row {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    (n x : ℕ) (f : ℕ → ℤ) (h : ∀ j < n, SQ p (f j) (x.testBit j)) :
    SQ p (∏ j ∈ range n, f j) (colParity n x) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, colParity_step]
    exact SQ.mul hp (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

private lemma SQ.rows {p : ℕ} [Fact p.Prime] (hp : p = 3 ∨ p = 5)
    (n : ℕ) (g : ℕ → ℕ) (f : ℕ → ℤ) (h : ∀ i < n, SQ p (f i) (colParity 48 (g i))) :
    SQ p (∏ i ∈ range n, f i) (colParity 48 (colFold n g)) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty, show colFold 0 g = 0 by rfl, colParity_zero]
    exact SQ.one
  | succ n ih =>
    rw [prod_range_succ, show colFold (n+1) g = (colFold n g ^^^ g n) by rfl, colParity_xor]
    exact SQ.mul hp (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

private lemma SQ.render {p : ℕ} [Fact p.Prime] {a : ℤ} {b : Bool}
    (h : SQ p a b) : ∃ z : ℤ, z.gcd p = 1 ∧ a % p = (z^2 * 2^b.toNat) % p := by
  obtain ⟨r, rn, hr⟩ := h
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val,
      Int.cast_ofNat, hr]

private lemma oddProd (i j : ℕ) :
    (i*j%2 == 1) = ((i%2 == 1) && (j%2 == 1)) := by
  rw [Nat.mul_mod]
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  have hj : j%2 = 0 ∨ j%2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;> rfl

lemma signSound {p : ℕ} (hp : p=3 ∨ p=5) (I : ℕ → ℕ) (U : ℕ → ℤ) (t ev un e : ℕ)
    (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i) (hv : ∀ i < 48, ev.testBit i = (I i % 2 == 1))
    (hn : ∀ i < 48, un.testBit i = nonsq p (U i)) (hs : signBit p t ev un = e) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = (z^2 * 2^e) % p := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  rw [← hs, signBit]
  apply SQ.render
  refine SQ.rows hp 48 _ _ fun i hi => ?_
  rw [colParity_clip p t ev un i 48 hi]
  refine SQ.row hp (i+1) _ _ fun j hj => ?_
  have hj' : j < 48 := by omega
  rw [colRow_bit p t ev un i j hj, hv i hi, hv j hj', hn i hi, hn j hj', ← oddProd]
  split
  next h =>
    rw [h, Bool.true_and]
    exact SQ.mul hp (SQ.mul hp (SQ.pow hp (SQ.neg hp) _)
      (SQ.pow hp (SQ.unit hp _ (hu i hi)) _)) (SQ.pow hp (SQ.unit hp _ (hu j hj')) _)
  next h =>
    rw [Bool.eq_false_iff.mpr h, Bool.false_and]
    exact SQ.one

def tag (p r : ℕ) (a : ℤ) : ℕ := 2*(r%2)+(nonsq p a).toNat

def atom (p : ℕ) (x : ℤ) : ℕ :=
  tag p (x.natAbs.factorization p) (x / (p:ℤ)^(x.natAbs.factorization p))

private lemma tag_mul {p : ℕ} (hp : p=3 ∨ p=5) (r s : ℕ) {a b : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) :
    tag p (r+s) (a*b) = (tag p r a ^^^ tag p s b) := by
  have hu : nonsq p (a*b) = (nonsq p a ^^ nonsq p b) := by
    have ha' : a % (p:ℤ) ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
    have hb' : b % (p:ℤ) ≠ 0 := fun h => hb (Int.dvd_of_emod_eq_zero h)
    unfold nonsq
    rw [Int.mul_emod]
    rcases hp with rfl|rfl
    · have ea : a%((3:ℕ):ℤ) = 1 ∨ a%((3:ℕ):ℤ) = 2 := by omega
      have eb : b%((3:ℕ):ℤ) = 1 ∨ b%((3:ℕ):ℤ) = 2 := by omega
      rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea, eb] <;> decide
    · have ea : a%((5:ℕ):ℤ) = 1 ∨ a%((5:ℕ):ℤ) = 2 ∨ a%((5:ℕ):ℤ) = 3 ∨ a%((5:ℕ):ℤ) = 4 := by omega
      have eb : b%((5:ℕ):ℤ) = 1 ∨ b%((5:ℕ):ℤ) = 2 ∨ b%((5:ℕ):ℤ) = 3 ∨ b%((5:ℕ):ℤ) = 4 := by omega
      rcases ea with ea|ea|ea|ea <;> rcases eb with eb|eb|eb|eb <;>
        rw [ea, eb] <;> decide
  unfold tag
  rw [hu, Nat.add_mod r s]
  have er : r%2 = 0 ∨ r%2 = 1 := by omega
  have es : s%2 = 0 ∨ s%2 = 1 := by omega
  rcases er with er|er <;> rcases es with es|es <;>
    rw [er, es] <;> cases nonsq p a <;> cases nonsq p b <;> rfl

private lemma atom_form {p : ℕ} (hp : p.Prime) (r : ℕ) {a : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) : atom p ((p:ℤ)^r*a) = tag p r a := by
  have hpn : (p:ℤ) ≠ 0 := by have := hp.pos; omega
  have hna : a.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (fun h => ha (h.symm ▸ dvd_zero _))
  have hfac : ((p:ℤ)^r*a).natAbs.factorization p = r := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      Nat.factorization_mul ((Nat.pow_pos hp.pos).ne') hna,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h => ha (Int.natCast_dvd.mpr h)), add_zero]
  unfold atom
  rw [hfac, Int.mul_ediv_cancel_left _ (Int.pow_ne_zero hpn)]

lemma decomp {p : ℕ} (hp : p=3 ∨ p=5) {x : ℤ} (hx : x≠0) :
    ∃ (r : ℕ) (a : ℤ), x=(p:ℤ)^r*a ∧ ¬(p:ℤ)∣a ∧ atom p x=tag p r a := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  let r := x.natAbs.factorization p
  have hd : (p:ℤ)^r ∣ x := by
    rw [← Int.natCast_pow, Int.natCast_dvd]
    exact Nat.ordProj_dvd _ _
  let a := x / (p:ℤ)^r
  have he : (p:ℤ)^r*a = x := Int.mul_ediv_cancel' hd
  refine ⟨r,a,he.symm,?_,rfl⟩
  intro h
  have hd' : (p:ℤ)^(r+1) ∣ x := by
    rw [pow_succ, ← he]
    exact mul_dvd_mul_left _ h
  rw [← Int.natCast_pow, Int.natCast_dvd] at hd'
  exact Nat.not_succ_le_self _ ((pp.pow_dvd_iff_le_factorization
    (Int.natAbs_ne_zero.mpr hx)).mp hd')

lemma atom_mul {p : ℕ} (hp : p=3 ∨ p=5) {x y : ℤ} (hx : x≠0) (hy : y≠0) :
    atom p (x*y) = (atom p x ^^^ atom p y) := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  obtain ⟨r,a,ex,ha,tx⟩ := decomp hp hx
  obtain ⟨s,b,ey,hb,ty⟩ := decomp hp hy
  have hu : ¬ (p:ℤ) ∣ a*b := by
    rw [Int.natCast_dvd, Int.natAbs_mul, pp.dvd_mul]
    exact fun h => h.elim (fun h' => ha (Int.natCast_dvd.mpr h'))
      (fun h' => hb (Int.natCast_dvd.mpr h'))
  rw [tx, ty, ex, ey, mul_mul_mul_comm, ← pow_add, atom_form pp _ hu, tag_mul hp r s ha hb]

lemma atom_pow {p : ℕ} (hp : p=3 ∨ p=5) (r : ℕ) :
    atom p ((p:ℤ)^r) = 2*(r%2) := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have hu : ¬ (p:ℤ) ∣ 1 := by rcases hp with rfl|rfl <;> decide
  have he := atom_form pp r hu
  rw [mul_one] at he
  rw [he]
  rcases hp with rfl|rfl <;> rfl

lemma atom_unit {p : ℕ} (hp : p=3 ∨ p=5) {x : ℤ} (hx : ¬ (p:ℤ)∣x) :
    atom p x = (nonsq p x).toNat := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have he := atom_form pp 0 hx
  rw [pow_zero, one_mul] at he
  rw [he]
  exact zero_add _

def cap (p : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 4
  | k+1, z => if z % p = 0 then
      let t := cap p k (z / p)
      if t = 4 then 4 else t ^^^ 2
    else (nonsq p z).toNat

lemma atom_nsq_mod {p : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (p:ℤ)]) :
    nonsq p x = nonsq p y := by
  change x % (p:ℤ) = y % (p:ℤ) at h
  unfold nonsq
  rw [h]

lemma atom_bound (p : ℕ) (x : ℤ) : atom p x < 4 := by
  have aux (r : ℕ) (a : ℤ) : tag p r a < 4 := by
    unfold tag
    cases nonsq p a <;> simp <;> omega
  exact aux _ _

lemma cap_bound (p k : ℕ) (y : ℤ) : cap p k y ≤ 4 := by
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    rw [cap]
    split
    · specialize ih (y/p)
      have ht : cap p k (y/p) = 0 ∨ cap p k (y/p) = 1 ∨ cap p k (y/p) = 2 ∨
          cap p k (y/p) = 3 ∨ cap p k (y/p) = 4 := by omega
      rcases ht with ht|ht|ht|ht|ht <;> rw [ht] <;> decide
    · cases nonsq p y <;> decide

lemma cap_sound {p : ℕ} (hp : p=3 ∨ p=5) {k : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD (p:ℤ)^k]) (hu : cap p k y ≠ 4) :
    x≠0 ∧ atom p x=cap p k y := by
  induction k generalizing x y with
  | zero => exact False.elim (hu rfl)
  | succ k ih =>
    have pp : (p:ℤ) ≠ 0 := by omega
    rw [pow_succ'] at h
    have hm : x ≡ y [ZMOD (p:ℤ)] := h.of_dvd (Int.dvd_mul_right _ _)
    rw [cap] at hu ⊢
    by_cases hz : y % (p:ℤ) = 0
    · rw [if_pos hz] at hu ⊢
      have ht : cap p k (y/p) ≠ 4 := by
        intro ht
        exact hu (by simp only [ht, if_true])
      have ey := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)
      have ex := Int.mul_ediv_cancel' (hm.dvd_iff.mpr (Int.dvd_of_emod_eq_zero hz))
      have hq : x / p ≡ y / p [ZMOD (p:ℤ)^k] := by
        apply Int.ModEq.mul_left_cancel' pp
        rw [ex, ey]
        exact h
      obtain ⟨hx, ha⟩ := ih hq ht
      have he : atom p (p:ℤ) = 2 := by simpa using atom_pow hp 1
      refine ⟨by rw [← ex]; exact mul_ne_zero pp hx, ?_⟩
      calc
        atom p x = atom p ((p:ℤ)*(x/p)) := congrArg (atom p) ex.symm
        _ = _ := by rw [atom_mul hp pp hx, he, ha, Nat.xor_comm]; exact (if_neg ht).symm
    · rw [if_neg hz]
      have hx : ¬ (p:ℤ) ∣ x := fun hd => hz (Int.emod_eq_zero_of_dvd (hm.dvd_iff.mp hd))
      refine ⟨fun h0 => hx (h0.symm ▸ dvd_zero _), ?_⟩
      rw [atom_unit hp hx, atom_nsq_mod hm]

def F (x : ℤ) := x*(x^2-1)*(x^2-4)*(x^2-9)

def der (x : ℤ) := 7*x^6-70*x^4+147*x^2-36

/-- Divided difference of the homogeneous polynomial, including the diagonal. -/
def sec (j z t : ℤ) : ℤ :=
  (z^6+z^5*t+z^4*t^2+z^3*t^3+z^2*t^4+z*t^5+t^6) -
    14*j^2*(z^4+z^3*t+z^2*t^2+z*t^3+t^4) + 49*j^4*(z^2+z*t+t^2) - 36*j^6

def taylor (x : ℤ) : ℕ → ℤ
  | 0 => F x
  | 1 => der x
  | 2 => 21*x^5-140*x^3+147*x
  | 3 => 35*x^4-140*x^2+49
  | 4 => 35*x^3-70*x
  | 5 => 21*x^2-14
  | 6 => 7*x
  | 7 => 1
  | _ => 0

def coef (a b i j : ℤ) (k : ℕ) : ℤ :=
  4*j^7*taylor a k - (-i)^k*j^(7-k)*taylor b k

lemma sec_center (j b : ℤ) : sec j (j*b) (j*b) = j^6*der b := by
  unfold sec der
  ring

lemma sec_mod (j b z t N : ℤ) (hz : z ≡ j*b [ZMOD N]) (ht : t ≡ j*b [ZMOD N]) :
    sec j z t ≡ j^6*der b [ZMOD N] := by
  rw [← sec_center]
  unfold sec
  gcongr

private def homF (j z : ℤ) := z*(z^2-j^2)*(z^2-4*j^2)*(z^2-9*j^2)

private lemma homF_sec (j z t : ℤ) :
    (z-t)*sec j z t = homF j z - homF j t := by
  unfold sec homF
  ring

private lemma homF_scale (j y : ℤ) : homF j (j*y) = j^7*F y := by
  unfold homF F
  ring

set_option maxHeartbeats 900000 in
private lemma homF_expand (j x u : ℤ) :
    homF j (j*x+u) =
      j^7*taylor x 0 + j^6*taylor x 1*u + j^5*taylor x 2*u^2 +
      j^4*taylor x 3*u^3 + j^3*taylor x 4*u^4 + j^2*taylor x 5*u^5 +
      j*taylor x 6*u^6 + taylor x 7*u^7 := by
  simp only [homF, taylor, F, der]
  ring

set_option maxHeartbeats 900000 in
lemma residual (X Y a b i j w h : ℤ) (hx : X=a+h) (eq : F Y=4*F X)
    (hw : i*a+j*b+w=0) :
    (i*X+j*Y+w)*sec j (j*Y) (j*b-i*h) =
      coef a b i j 0 + coef a b i j 1*h + coef a b i j 2*h^2 +
      coef a b i j 3*h^3 + coef a b i j 4*h^4 + coef a b i j 5*h^5 +
      coef a b i j 6*h^6 + coef a b i j 7*h^7 := by
  have line : i*X+j*Y+w = j*Y-(j*b-i*h) := by
    rw [hx]
    linear_combination hw
  have left : F (a+h) = homF 1 (1*a+h) := by
    rw [one_mul, ← one_mul (a+h), homF_scale, one_pow, one_mul, one_mul]
  rw [line, homF_sec, homF_scale, eq, hx, left,
    show j*b-i*h = j*b+(-i)*h by ring, homF_expand, homF_expand]
  norm_num only [coef]
  ring

private lemma leadingTerm (A : ℕ → ℤ) (m : ℤ) (k : ℕ)
    (hk : k=1 ∨ k=2 ∨ k=3) (hc : ∀ n : ℕ, n<k → A n=0) :
    ∃ T : ℤ, A 0 + A 1*m + A 2*m^2 + A 3*m^3 + A 4*m^4 +
      A 5*m^5 + A 6*m^6 + A 7*m^7 = m^k * (A k + m*T) ∧
      (∀ d : ℤ, k=1 → d ∣ m → d ∣ A 2 → d ∣ T) := by
  rcases hk with rfl | rfl | rfl
  · refine ⟨A 2 + m*(A 3 + m*(A 4 + m*(A 5 + m*(A 6 + m*A 7)))), ?_, ?_⟩
    · rw [hc 0 (by decide)]
      ring
    · intro d _ h dm
      exact dvd_add dm (dvd_mul_of_dvd_left h _)
  · refine ⟨A 3 + m*(A 4 + m*(A 5 + m*(A 6 + m*A 7))), ?_, fun _ h => by contradiction⟩
    rw [hc 0 (by decide), hc 1 (by decide)]
    ring
  · refine ⟨A 4 + m*(A 5 + m*(A 6 + m*A 7)), ?_, fun _ h => by contradiction⟩
    rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)]
    ring

-- A vanishing second coefficient modulo p gives one further digit
-- when the leading term is linear. This matters at (0, ±3) for p = 3.
def precision (p : ℕ) (a b i j : ℤ) (k : ℕ) : ℕ :=
  if k = 1 ∧ (p:ℤ) ∣ coef a b i j 2 then 5 else 4

/- Simultaneous expansions along a line. -/
set_option maxHeartbeats 750000 in
lemma highResidual (X Y a b i j w u v : ℤ) (p r k : ℕ)
    (hr : 4 ≤ r) (hx : X = a+(p:ℤ)^r*u) (hy : Y = b+(p:ℤ)^r*v)
    (eq : F Y = 4*F X) (hw : i*a+j*b+w = 0)
    (hk : k=1 ∨ k=2 ∨ k=3) (hc : ∀ n : ℕ, n<k → coef a b i j n = 0) :
    ∃ C D : ℤ, C ≡ coef a b i j k*u^k [ZMOD (p:ℤ)^(precision p a b i j k)] ∧
      D ≡ j^6*der b [ZMOD (p:ℤ)^4] ∧
      (i*X+j*Y+w)*D = (p:ℤ)^(r*k)*C := by
  have zero (z : ℤ) : (p:ℤ)^r*z ≡ 0 [ZMOD (p:ℤ)^4] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) z)
  have zy : Y ≡ b [ZMOD (p:ℤ)^4] := by
    rw [hy]
    simpa only [add_zero] using (zero v).add_left b
  have zt : j*b-i*((p:ℤ)^r*u) ≡ j*b [ZMOD (p:ℤ)^4] := by
    simpa only [mul_zero, sub_zero] using ((zero u).mul_left i).sub_left (j*b)
  let A := fun n : ℕ => coef a b i j n * u^n
  have small (n : ℕ) (hn : n < k) : A n = 0 := by
    unfold A
    rw [hc n hn, zero_mul]
  obtain ⟨T, hT, divT⟩ := leadingTerm A ((p:ℤ)^r) k hk small
  have extra : (p:ℤ)^r*T ≡ 0 [ZMOD (p:ℤ)^(precision p a b i j k)] := by
    unfold precision
    split
    · rename_i h
      apply Int.modEq_zero_iff_dvd.mpr
      rw [pow_succ]
      exact mul_dvd_mul (pow_dvd_pow _ hr)
        (divT _ h.1 (dvd_pow_self _ (by omega)) (dvd_mul_of_dvd_left h.2 _))
    · exact zero T
  refine ⟨A k + (p:ℤ)^r*T, sec j (j*Y) (j*b-i*((p:ℤ)^r*u)), ?_,
    sec_mod _ _ _ _ _ (zy.mul_left j) zt, ?_⟩
  · simpa only [add_zero] using extra.add_left (A k)
  · rw [residual X Y a b i j w _ hx eq hw, pow_mul, ← hT]
    unfold A
    ring

private lemma secFive (x t : ℤ) :
    (5*x-t)*sec 5 (5*x) t = 5^7*F x - t*(t^2-25)*(t^2-100)*(t^2-225) := by
  unfold sec F
  ring

lemma special (X Y s : ℤ) (hs : s=1 ∨ s= -1) (eq : F Y=4*F X)
    (hx : 5*X ≡ -8*s [ZMOD (3:ℤ)^4]) (hy : 5*Y ≡ 13*s [ZMOD (3:ℤ)^4]) :
    ∃ C D : ℤ, C ≡ -1291680 [ZMOD (3:ℤ)^4] ∧ D ≡ -4856880 [ZMOD (3:ℤ)^4] ∧
      (X+Y-s)*D = (4*X-Y+9*s)*C := by
  have ax : sec 5 (5*X) (-8*s) ≡ -15492 [ZMOD (3:ℤ)^4] := by
    rw [← show sec 5 (-8*s) (-8*s) = -15492 by
      rcases hs with rfl | rfl <;> norm_num [sec]]
    unfold sec
    gcongr
  have ay : sec 5 (5*Y) (13*s) ≡ -1229712 [ZMOD (3:ℤ)^4] := by
    rw [← show sec 5 (13*s) (13*s) = -1229712 by
      rcases hs with rfl | rfl <;> norm_num [sec]]
    unfold sec
    gcongr
  refine ⟨4*sec 5 (5*X) (-8*s)+sec 5 (5*Y) (13*s),
    4*(sec 5 (5*Y) (13*s)-sec 5 (5*X) (-8*s)), ?_, ?_, ?_⟩
  · exact (ax.mul_left 4).add ay
  · exact (ay.sub ax).mul_left 4
  · have center : (13*s)*((13*s)^2-25)*((13*s)^2-100)*((13*s)^2-225) =
        4*((-8*s)*((-8*s)^2-25)*((-8*s)^2-100)*((-8*s)^2-225)) := by
      rcases hs with rfl | rfl <;> norm_num
    linear_combination secFive Y (13*s) - 4 * secFive X (-8*s) + 5^7 * eq - center

lemma small_link (X Y s : ℤ) (hs : s=1 ∨ s= -1) (eq : F Y=4*F X)
    (hx : 5*X ≡ -8*s [ZMOD (3:ℤ)^4]) (hy : 5*Y ≡ 13*s [ZMOD (3:ℤ)^4])
    (na : X+Y-s≠0) (nb : 4*X-Y+9*s≠0) :
    atom 3 (X+Y-s) = (atom 3 (4*X-Y+9*s) ^^^ 1) := by
  obtain ⟨C,D,hc,hd,he⟩ := special X Y s hs eq hx hy
  have hp : (3:ℕ)=3 ∨ (3:ℕ)=5 := Or.inl rfl
  obtain ⟨nc,ac⟩ := cap_sound hp (k:=4) (x:=C) (y:= -1291680) hc (by decide)
  obtain ⟨nd,ad⟩ := cap_sound hp (k:=4) (x:=D) (y:= -4856880) hd (by decide)
  change atom 3 C = 2 at ac
  change atom 3 D = 3 at ad
  have e := congrArg (atom 3) he
  rw [atom_mul hp na nd, atom_mul hp nb nc, ad, ac] at e
  calc
    _ = (atom 3 (X+Y-s) ^^^ 3) ^^^ 3 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = _ := by rw [e, Nat.xor_assoc]; rfl

abbrev Form := ℤ × ℤ × ℤ

def expr (X Y : ℤ) (w : Form) := w.1*X + w.2.1*Y + w.2.2

def forms : List Form :=
  [(0,0,2), (0,0,3), (0,0,5), (0,0,7), (1,0,0), (0,1,0),
   (1,0,-1), (1,0,1), (0,1,-1), (0,1,1), (-1,1,0), (1,1,0),
   (1,0,-2), (1,0,2), (0,1,-2), (0,1,2), (-1,1,-1), (-1,1,1),
   (1,1,-1), (1,1,1), (1,0,-3), (1,0,3), (0,1,-3), (-1,1,-2),
   (-1,1,2), (1,1,-2), (1,1,2), (2,1,0), (4,-1,0), (2,1,-1),
   (2,1,1), (-1,2,-1), (-1,2,1), (2,-1,1), (2,-1,-1), (1,1,-3),
   (1,1,3), (-1,1,-3), (2,1,-3), (2,1,3), (-1,2,-3), (-1,2,3),
   (2,-1,3), (4,-1,9), (4,-1,-9), (-1,2,0), (2,-1,2), (2,-1,-2)]
def axis (i : ℕ) := forms.getD i (0,0,1)
def maskA : ℕ := 0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800
def a3 : ℕ := 0x4116830
def a5 : ℕ := 0x848f800068800168001144001f13100007
def maskB : ℕ := 0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000
def b3 : ℕ := 0x7fffe79
def b5 : ℕ := 0x284038000a8810108081154001c0314100b

def highDigit (p : ℕ) (a b : ℤ) (s u : ℕ) (w : Form) : ℕ :=
  let i := w.1
  let j := w.2.1
  if expr a b w ≠ 0 then cap p 4 (expr a b w)
  else if j = 0 then
    let c := cap p 4 i
    if c = 4 then 4 else 2*s ^^^ c ^^^ (nonsq p u).toNat
  else
    let k := if coef a b i j 1 ≠ 0 then 1 else if coef a b i j 2 ≠ 0 then 2 else 3
    let c := cap p (precision p a b i j k) (coef a b i j k)
    let d := cap p 4 (j^6*der b)
    if c = 4 ∨ d = 4 then 4
    else 2*((s*k)%2) ^^^ c ^^^ (if k%2 = 1 then (nonsq p u).toNat else 0) ^^^ d

private lemma highCoprime {p : ℕ} (hp : p=3 ∨ p=5) {U : ℤ}
    (hu : ¬ (p:ℤ) ∣ U) (n k : ℕ) : Int.gcd ((p:ℤ)^n) (U^k) = 1 := by
  have hp' : Nat.Prime p := by rcases hp with rfl | rfl <;> decide
  have h : Nat.Coprime p U.natAbs := hp'.coprime_iff_not_dvd.mpr (by
    intro d
    exact hu (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using d)))
  simpa only [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast] using
    ((h.pow_left n).pow_right k).gcd_eq_one

private lemma highCapMul {p m : ℕ} (hm : 0 < m) (hp : p=3 ∨ p=5) {C T z : ℤ}
    (h : C ≡ T*z [ZMOD (p:ℤ)^m]) (hz : Int.gcd ((p:ℤ)^m) z = 1)
    (hc : cap p m T ≠ 4) : C ≠ 0 ∧ atom p C = cap p m T ^^^ atom p z := by
  let v := Int.gcdB ((p:ℤ)^m) z
  have hv : z*v ≡ 1 [ZMOD (p:ℤ)^m] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨Int.gcdA ((p:ℤ)^m) z, ?_⟩
    have g := Int.gcd_eq_gcd_ab ((p:ℤ)^m) z
    rw [hz, Int.natCast_one] at g
    exact sub_eq_of_eq_add g
  have he : C*v ≡ T [ZMOD (p:ℤ)^m] := by
    have e := h.mul_right v
    rw [mul_assoc] at e
    exact e.trans (by simpa only [mul_one] using hv.mul_left T)
  have h1 : cap p m 1 = 0 := by
    cases m with
    | zero => omega
    | succ m =>
      rcases hp with rfl | rfl <;> rw [cap, if_neg (by decide)] <;> decide
  obtain ⟨zv, azv⟩ := cap_sound hp hv (by omega)
  obtain ⟨cv, acv⟩ := cap_sound hp he hc
  have nC := left_ne_zero_of_mul cv
  have nv := right_ne_zero_of_mul zv
  rw [atom_mul hp (left_ne_zero_of_mul zv) nv, h1] at azv
  rw [atom_mul hp nC nv] at acv
  refine ⟨nC, ?_⟩
  rw [← acv, Nat.xor_assoc, Nat.xor_comm (atom p v), azv, Nat.xor_zero]

private lemma highUnit {p : ℕ} (hp : p=3 ∨ p=5) {U : ℤ} (hu : ¬ (p:ℤ) ∣ U)
    {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=3) :
    atom p (U^k) = if k%2 = 1 then (nonsq p (U%p).toNat).toNat else 0 := by
  have n : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
  have e : nonsq p (U%p).toNat = nonsq p U := by
    unfold nonsq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]
  rw [e, ← atom_unit hp hu]
  rcases hk with rfl | rfl | rfl
  · rw [pow_one]; rfl
  · rw [pow_two, atom_mul hp n n, Nat.xor_self]; rfl
  · rw [pow_succ, atom_mul hp (pow_ne_zero _ n) n, pow_two, atom_mul hp n n,
      Nat.xor_self, Nat.zero_xor]
    rfl

private lemma secOne (x a : ℤ) : (x-a) * sec 1 x a = F x - F a := by
  unfold sec F
  ring

private lemma highCenter {p r : ℕ} (hr : 4 ≤ r) {X a U : ℤ}
    (hx : X = a+(p:ℤ)^r*U) : X ≡ a [ZMOD (p:ℤ)^4] := by
  have zero : (p:ℤ)^r*U ≡ 0 [ZMOD (p:ℤ)^4] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) U)
  rw [hx]
  simpa only [add_zero] using zero.add_left a

lemma der_match {p r : ℕ} (hp : p=3 ∨ p=5) (hr : 4 ≤ r) {X Y a b U V : ℤ}
    (hx : X = a+(p:ℤ)^r*U) (hy : Y = b+(p:ℤ)^r*V)
    (hu : ¬ (p:ℤ) ∣ U) (hv : ¬ (p:ℤ) ∣ V)
    (eq : F Y = 4*F X) (ha : F a=0) (hb : F b=0) :
    (if p=3 then ((9:ℤ) ∣ der a ↔ (9:ℤ) ∣ der b)
     else ((5:ℤ) ∣ der a ↔ (5:ℤ) ∣ der b)) := by
  have scale {x c u : ℤ} (h : x = c+(p:ℤ)^r*u) (hc : F c=0) :
      F x = (p:ℤ)^r*u*sec 1 x c := by
    rw [← show x-c = (p:ℤ)^r*u by rw [h]; ring, secOne, hc, sub_zero]
  have e : V * sec 1 Y b = 4 * (U * sec 1 X a) := by
    apply mul_left_cancel₀ (pow_ne_zero r (show (p:ℤ) ≠ 0 by omega))
    rw [scale hx ha, scale hy hb] at eq
    linear_combination eq
  have lin {x c u : ℤ} (h : x = c+(p:ℤ)^r*u) :
      sec 1 x c ≡ der c [ZMOD (p:ℤ)^4] := by
    simpa only [one_pow, one_mul] using
      sec_mod 1 c x c ((p:ℤ)^4) (by rw [one_mul]; exact highCenter hr h) (by rw [one_mul])
  have balance : 4 * (U*der a) ≡ V*der b [ZMOD (p:ℤ)^4] := by
    have left := ((lin hx).mul_left U).mul_left 4
    rw [← e] at left
    exact left.symm.trans ((lin hy).mul_left V)
  have test (n : ℕ) (hn : n ≤ 4) :
      (p:ℤ)^n ∣ der a ↔ (p:ℤ)^n ∣ der b := by
    have cancel (u z : ℤ) (h : ¬ (p:ℤ) ∣ u) :
        (p:ℤ)^n ∣ u*z ↔ (p:ℤ)^n ∣ z := by
      have cop : Int.gcd ((p:ℤ)^n) u = 1 := by simpa using highCoprime hp h n 1
      exact ⟨fun d => Int.dvd_of_dvd_mul_right_of_gcd_one d cop,
        fun d => dvd_mul_of_dvd_right d u⟩
    have h := balance.of_dvd (pow_dvd_pow _ hn)
    rw [← cancel U _ hu, ← cancel 4 _ (by rcases hp with rfl | rfl <;> decide),
      ← cancel V (der b) hv, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
    exact ⟨h.symm.trans, h.trans⟩
  rcases hp with rfl | rfl
  · exact test 2 (by decide)
  · exact test 1 (by decide)

private lemma pickHigh {a b i j : ℤ} (ha : F a=0) (hb : F b=0) :
    let k := if coef a b i j 1 ≠ 0 then 1 else if coef a b i j 2 ≠ 0 then 2 else 3
    (k=1 ∨ k=2 ∨ k=3) ∧ ∀ n : ℕ, n<k → coef a b i j n = 0 := by
  have z : coef a b i j 0 = 0 := by simp [coef, taylor, ha, hb]
  dsimp only
  split
  · refine ⟨Or.inl rfl, fun n h => ?_⟩
    rwa [show n=0 by omega]
  · rename_i h1
    split
    · refine ⟨Or.inr (.inl rfl), fun n h => ?_⟩
      rcases show n=0 ∨ n=1 by omega with rfl | rfl
      · exact z
      · exact not_not.mp h1
    · rename_i h2
      refine ⟨Or.inr (.inr rfl), fun n h => ?_⟩
      rcases show n=0 ∨ n=1 ∨ n=2 by omega with rfl | rfl | rfl
      · exact z
      · exact not_not.mp h1
      · exact not_not.mp h2

set_option maxHeartbeats 800000 in
lemma high_sound {p r : ℕ} (hp : p=3 ∨ p=5) (hr : 4 ≤ r) {X Y a b U V : ℤ}
    (hx : X = a+(p:ℤ)^r*U) (hy : Y = b+(p:ℤ)^r*V)
    (hu : ¬ (p:ℤ) ∣ U) (hv : ¬ (p:ℤ) ∣ V)
    (eq : F Y = 4*F X) (ha : F a=0) (hb : F b=0) (w : Form)
    (npos : expr X Y w ≠ 0) (hk : highDigit p a b (r%2) (U%p).toNat w ≠ 4) :
    atom p (expr X Y w) = highDigit p a b (r%2) (U%p).toNat w := by
  have np : (p:ℤ) ≠ 0 := by omega
  by_cases hw : expr a b w ≠ 0
  · simp only [highDigit, if_pos hw] at hk ⊢
    have hm : expr X Y w ≡ expr a b w [ZMOD (p:ℤ)^4] :=
      (((highCenter hr hx).mul_left w.1).add
        ((highCenter hr hy).mul_left w.2.1)).add_right w.2.2
    exact (cap_sound hp hm hk).2
  simp only [highDigit, if_neg hw] at hk ⊢
  have ez := not_not.mp hw
  by_cases hj : w.2.1 = 0
  · rw [if_pos hj] at hk ⊢
    have hn : cap p 4 w.1 ≠ 4 := fun h => hk (if_pos h)
    rw [if_neg hn]
    obtain ⟨ni, ai⟩ := cap_sound hp (Int.ModEq.refl w.1) hn
    have line : expr X Y w = (p:ℤ)^r * w.1 * U := by
      unfold expr at ez ⊢
      rw [hj] at ez ⊢
      rw [hx]
      linear_combination ez
    have un : U ≠ 0 := fun h => hu (h.symm ▸ dvd_zero _)
    have au : atom p U = (nonsq p (U%p).toNat).toNat := by
      simpa using
        highUnit hp hu (k := 1) (.inl rfl)
    rw [line, atom_mul hp (mul_ne_zero (pow_ne_zero r np) ni) un,
      atom_mul hp (pow_ne_zero r np) ni, atom_pow hp, ai, au]
  rw [if_neg hj] at hk ⊢
  let i := w.1
  let j := w.2.1
  let k := if coef a b i j 1 ≠ 0 then 1 else if coef a b i j 2 ≠ 0 then 2 else 3
  obtain ⟨small, lower⟩ := pickHigh (i := i) (j := j) ha hb
  have hn : ¬ (cap p (precision p a b i j k) (coef a b i j k) = 4 ∨ cap p 4 (j^6*der b) = 4) :=
    fun h => hk (if_pos h)
  rw [if_neg hn]
  obtain ⟨C, D, hC, hD, e⟩ :=
    highResidual X Y a b i j w.2.2 U V p r k hr hx hy eq ez small lower
  have hm : 0 < precision p a b i j k := by unfold precision; split <;> decide
  obtain ⟨nc, ac⟩ := highCapMul hm hp hC (highCoprime hp hu _ k) (fun h => hn (.inl h))
  obtain ⟨nd, ad⟩ := cap_sound hp hD (fun h => hn (.inr h))
  change expr X Y w * D = (p:ℤ)^(r*k) * C at e
  have ed := congrArg (atom p) e
  rw [atom_mul hp npos nd, ad, atom_mul hp (pow_ne_zero _ np) nc,
    atom_pow hp, ac, highUnit hp hu small] at ed
  have rev := congrArg (fun z => z ^^^ cap p 4 (j^6*der b)) ed
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, ← Nat.xor_assoc,
    ← Nat.mod_mul_mod] at rev
  exact rev

def bits (p x y t f : ℕ) : ℕ :=
  if p=3 then t/2^((x%9*12+y%9)%27)%2 else f/2^((x%25*50+y%25)%140)%2

def holes (d : ℕ → ℕ) : List ℕ := (List.range 48).filter (fun i => d i == 4)

def fill (d : ℕ → ℕ) (z i : ℕ) : ℕ :=
  if d i = 4 then if i = 18 ∨ i = 19 then z ^^^ 1 else z else d i

def checkBits (p x y : ℕ) (d : ℕ → ℕ) (z : ℕ) : Bool :=
  let ev := word fun i => fill d z i / 2 == 1
  let un := word fun i => fill d z i % 2 == 1
  signBit p maskA ev un == bits p x y a3 a5 &&
  signBit p maskB ev un == bits p x y b3 b5

def checks (p x y : ℕ) (d : ℕ → ℕ) : Bool :=
  (if (holes d).isEmpty then [0] else [0,1,2,3]).all (checkBits p x y d)

def allowed (p k x y : ℕ) (d : ℕ → ℕ) : Bool :=
  decide ((holes d).length ≤ 1) ||
  (p == 3 && decide (4 ≤ k) &&
   ((holes d == [18,43] && (5*x)%81 == 73 && (5*y)%81 == 13) ||
    (holes d == [19,44] && (5*x)%81 == 8 && (5*y)%81 == 68)))

def covering (p k x : ℕ) : Bool :=
  (List.range 7).any fun a => (x+3)%p^k == a%p^k

def off (p k x y : ℕ) : ℕ :=
  if 2 ≤ k ∧ der x % (p:ℤ)^2 = 0 ∧ der y % (p:ℤ)^2 = 0 then 2
  else if der x % p = 0 ∧ der y % p = 0 then 1 else 0

def feasible (p k x y : ℕ) : Bool :=
  (F y - 4*F x)%((p:ℤ)^k * (p:ℤ)^(off p k x y)) == 0 &&
  (covering p k x == covering p k y) && !(k == 4 && covering p k x)

-- At the origin the cubic tangency of 4X−Y at 5 requires
-- more digits than a direct lifting search. Read it from X itself.
def lowDigit (p k x y i : ℕ) :=
  if i = 28 ∧ p = 5 ∧ x%5 = 0 ∧ y%5 = 0 then
    let c := cap p k x
    if c = 4 then 4 else c ^^^ 3
  else cap p k (expr x y (axis i))

def solved (p k x y : ℕ) : Bool :=
  let d := lowDigit p k x y
  decide (2 ≤ k) && allowed p k x y d && checks p x y d

abbrev Pair := ℕ × ℕ
def nextOK (p k : ℕ) (t : List Pair) (x y : ℕ) : Bool :=
  !feasible p k x y || t.contains (x,y) || solved p k x y

def pass (p k : ℕ) (l t : List Pair) : Bool :=
  l.all fun b => (List.range p).all fun i => (List.range p).all fun j =>
    nextOK p (k+1) t (b.1+p^k*i) (b.2+p^k*j)


private lemma hole_iff (d : ℕ → ℕ) (i : ℕ) : i ∈ holes d ↔ i < 48 ∧ d i = 4 := by
  simp [holes]

private lemma four_choices (u : ℕ) (h : u < 4) :
    u ∈ [0,1,2,3] ∧ (u ^^^ 1) ∈ [0,1,2,3] ∧ (u ^^^ 1 ^^^ 1) = u := by
  have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

lemma fill_one (d a : ℕ → ℕ) (he : ∀ i < 48, d i ≠ 4 → a i = d i)
    (ha : ∀ i < 48, a i < 4) (h : (holes d).length ≤ 1) :
    ∃ z ∈ (if (holes d).isEmpty then [0] else [0,1,2,3]), ∀ i < 48, a i = fill d z i := by
  cases hd : holes d with
  | nil =>
    refine ⟨0, by decide, fun i hi => ?_⟩
    have hn : d i ≠ 4 := by
      intro e
      have ht := (hole_iff d i).mpr ⟨hi, e⟩
      rw [hd] at ht
      exact List.not_mem_nil ht
    rw [fill, if_neg hn, he i hi hn]
  | cons j l =>
    have hl : l = [] := by simpa [hd] using h
    subst l
    have hj := ((hole_iff d j).mp (by rw [hd]; simp)).1
    obtain ⟨hh, hu, hx⟩ := four_choices _ (ha j hj)
    let z := if j = 18 ∨ j = 19 then a j ^^^ 1 else a j
    have hz : z ∈ [0,1,2,3] := by unfold z; split <;> assumption
    refine ⟨z, hz, fun i hi => ?_⟩
    rw [fill]
    split
    next e =>
      have eq : i = j := by simpa [hd] using (hole_iff d i).mpr ⟨hi, e⟩
      subst i
      by_cases hh' : j = 18 ∨ j = 19
      · rw [if_pos hh']
        unfold z
        rw [if_pos hh', hx]
      · rw [if_neg hh']
        unfold z
        rw [if_neg hh']
    next e => exact he i hi e

lemma fill_two (d a : ℕ → ℕ) (he : ∀ i < 48, d i ≠ 4 → a i = d i)
    (ha : ∀ i < 48, a i < 4) (j k : ℕ) (hj : j = 18 ∨ j = 19)
    (hk : k = 43 ∨ k = 44) (h : holes d = [j,k]) (link : a j = a k ^^^ 1) :
    ∃ z ∈ (if (holes d).isEmpty then [0] else [0,1,2,3]), ∀ i < 48, a i = fill d z i := by
  rw [h]
  refine ⟨a k, (four_choices _ (ha k (by omega))).1, fun i hi => ?_⟩
  rw [fill]
  split
  next e =>
    have eq : i = j ∨ i = k := by simpa [h] using (hole_iff d i).mpr ⟨hi, e⟩
    rcases eq with rfl | rfl
    · rw [if_pos hj, link]
    · rw [if_neg (by omega)]
  next e => exact he i hi e

private lemma first_order (x h : ℤ) :
    ∃ w : ℤ, F (x+h) = F x+der x*h+h^2*w := by
  refine ⟨21*x^5-140*x^3+147*x + h*(35*x^4-140*x^2+49) +
    h^2*(35*x^3-70*x)+h^3*(21*x^2-14)+7*x*h^4+h^5, ?_⟩
  unfold F der
  ring

private lemma centerMod (X p k : ℕ) : (X:ℤ) ≡ ((X%p^k:ℕ):ℤ) [ZMOD (p:ℤ)^k] := by
  unfold Int.ModEq
  rw [Int.natCast_emod, Nat.cast_pow, Int.emod_emod]

private lemma liftMod {X x p k c : ℕ} (hc : c ≤ k) (he : (p:ℤ)^c ∣ der x)
    (hx : (X:ℤ) ≡ (x:ℤ) [ZMOD (p:ℤ)^k]) :
    F X ≡ F x [ZMOD ((p:ℤ)^k*(p:ℤ)^c)] := by
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hx.symm
  obtain ⟨z,hz⟩ := he
  obtain ⟨u,hu⟩ := pow_dvd_pow (p:ℤ) hc
  obtain ⟨w,hw⟩ := first_order x ((p:ℤ)^k*r)
  rw [← hr, add_sub_cancel] at hw
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨z*r + u*r^2*w, ?_⟩
  rw [hw, hr, hz, hu]
  ring

private lemma off_spec (p k x y : ℕ) (hk : 0<k) :
    let c := off p k x y
    c ≤ k ∧ (p:ℤ)^c ∣ der x ∧ (p:ℤ)^c ∣ der y := by
  unfold off
  split
  · rename_i h
    exact ⟨h.1,Int.dvd_of_emod_eq_zero h.2.1,Int.dvd_of_emod_eq_zero h.2.2⟩
  · split
    · rename_i h
      simp only [pow_one]
      exact ⟨hk,Int.dvd_of_emod_eq_zero h.1,Int.dvd_of_emod_eq_zero h.2⟩
    · simp

private def Near (p X r : ℕ) : Prop :=
  (∃ a : ℕ, a≤6 ∧ (p:ℤ)^r ∣ (X:ℤ)-((a:ℤ)-3)) ∧
  ∀ c : ℕ, c≤6 → ¬(p:ℤ)^(r+1) ∣ (X:ℤ)-((c:ℤ)-3)

private lemma cover_iff (X p k r : ℕ) (h : Near p X r) :
    covering p k (X%p^k) = true ↔ k ≤ r := by
  have ee (a : ℕ) : (X%p^k+3)%p^k = a%p^k ↔ (p:ℤ)^k ∣ (X:ℤ)-((a:ℤ)-3) := by
    rw [Nat.mod_add_mod, ← Int.modEq_iff_dvd]
    have hq : ((a:ℤ)-3) ≡ (X:ℤ) [ZMOD (p:ℤ)^k] ↔
        (a:ℤ) ≡ (X:ℤ)+3 [ZMOD (p:ℤ)^k] := by
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, show (X:ℤ)-(a-3) = X+3-a by ring]
    rw [hq]
    simp only [Int.ModEq, ← Nat.cast_pow, ← Nat.cast_ofNat (R:=ℤ) (n:=3),
      ← Nat.cast_add, ← Int.natCast_emod, Nat.cast_inj]
    exact eq_comm
  simp only [covering, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨a,ha,ea⟩
    by_contra! bad
    exact h.2 a (by omega) (dvd_trans (pow_dvd_pow _ bad) ((ee a).mp ea))
  · intro le
    obtain ⟨a,ha,ea⟩ := h.1
    exact ⟨a,by omega,(ee a).mpr (dvd_trans (pow_dvd_pow _ le) ea)⟩

private lemma low_feasible {p k r X Y : ℕ} (hk : 0<k) (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near p X r) (ny : Near p Y r) :
    feasible p k (X%p^k) (Y%p^k) = true := by
  let x := X%p^k
  let y := Y%p^k
  obtain ⟨le,hd,he⟩ := off_spec p k x y hk
  have hy := liftMod le he (centerMod Y p k)
  have hx := liftMod le hd (centerMod X p k)
  have h : F y - 4*F x ≡ 0 [ZMOD (p:ℤ)^k * (p:ℤ)^off p k x y] := by
    rw [eq] at hy
    simpa only [sub_self] using hy.symm.sub ((Int.ModEq.refl (4:ℤ)).mul hx.symm)
  have cc : covering p k x = covering p k y := by
    rw [Bool.eq_iff_iff, cover_iff X p k r nx, cover_iff Y p k r ny]
  have neg : ¬ (k=4 ∧ covering p k x=true) := by
    rw [cover_iff X p k r nx]
    omega
  change feasible p k x y = true
  unfold Int.ModEq at h
  rw [Int.zero_emod] at h
  simp only [feasible, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  exact ⟨⟨h,cc⟩,by by_cases he : k=4 <;> simp_all⟩


private def row3_0 : List Pair :=
  [(0,0)]
private def row3_1 : List Pair :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),
   (2,2)]
private def row3_2 : List Pair :=
  [(0,0),(0,3),(0,6),(3,0),(3,3),(3,6),(6,0),(6,3),
   (6,6),(0,1),(0,7),(3,1),(3,7),(6,1),(6,7),(0,2),
   (0,8),(3,2),(3,8),(6,2),(6,8),(1,0),(1,3),(1,6),
   (7,0),(7,3),(7,6),(1,1),(1,7),(7,1),(7,7),(1,2),
   (1,8),(7,2),(7,8),(2,0),(2,3),(2,6),(8,0),(8,3),
   (8,6),(2,1),(2,7),(8,1),(8,7),(2,2),(2,8),(8,2),
   (8,8)]
private def row3_3 : List Pair :=
  [(0,0),(9,9),(18,18),(0,3),(9,12),(18,21),(0,24),(9,6),
   (3,0),(3,3),(12,12),(21,21),(3,24),(12,6),(21,15),(24,0),
   (6,12),(15,21),(24,3),(6,6),(15,15),(24,24),(0,1),(0,25),
   (3,1),(3,25),(24,1),(24,25),(0,2),(0,26),(3,2),(3,26),
   (24,2),(24,26),(1,0),(1,3),(1,24),(25,0),(25,3),(25,24),
   (1,1),(10,10),(19,19),(1,25),(10,16),(19,7),(7,19),(16,10),
   (25,1),(7,7),(16,16),(25,25),(1,2),(10,20),(19,11),(1,26),
   (10,8),(19,17),(25,2),(7,17),(16,8),(25,26),(2,0),(2,3),
   (2,24),(26,0),(26,3),(26,24),(2,1),(11,19),(20,10),(2,25),
   (8,10),(17,19),(26,1),(8,16),(17,7),(26,25),(2,2),(11,11),
   (20,20),(2,26),(11,17),(20,8),(8,20),(17,11),(26,2),(8,8),
   (17,17),(26,26)]
private def row3_4 : List Pair :=
  [(27,27),(54,54),(9,36),(36,63),(63,9),(18,72),(45,18),(72,45),
   (27,30),(54,57),(18,48),(45,75),(72,21),(27,24),(54,51),(9,60),
   (36,6),(63,33),(30,30),(57,57),(66,12),(21,75),(48,21),(75,48),
   (30,24),(57,51),(51,57),(6,33),(33,60),(60,6),(15,69),(24,24),
   (51,51),(28,28),(55,55),(28,52),(55,25),(7,73),(61,19),(16,64),
   (43,37),(70,10),(25,55),(52,28),(25,25),(52,52),(28,56),(55,29),
   (28,26),(55,53),(25,53),(52,26),(29,55),(56,28),(26,28),(53,55),
   (26,52),(53,25),(29,29),(56,56),(29,53),(56,26),(11,71),(38,44),
   (65,17),(20,62),(74,8),(26,56),(53,29),(26,26),(53,53)]
private def row3_5 : List Pair :=
  [(27,108),(108,189),(189,27),(54,216),(135,54),(216,135),(9,36),(90,117),
   (171,198),(36,144),(117,225),(198,63),(63,9),(144,90),(225,171),(18,72),
   (99,153),(180,234),(45,180),(126,18),(207,99),(72,45),(153,126),(234,207),
   (27,192),(108,30),(189,111),(54,138),(135,219),(216,57),(27,186),(108,24),
   (189,105),(54,132),(135,213),(216,51),(30,111),(111,192),(192,30),(57,219),
   (138,57),(219,138),(147,93),(21,75),(102,156),(183,237),(48,183),(129,21),
   (210,102),(75,48),(156,129),(237,210),(6,33),(87,114),(168,195),(33,141),
   (114,222),(195,60),(60,6),(141,87),(222,168),(96,150),(24,105),(105,186),
   (186,24),(51,213),(132,51),(213,132),(7,235),(88,154),(169,73),(61,181),
   (142,100),(223,19),(25,217),(106,136),(187,55),(52,190),(133,109),(214,28),
   (25,215),(106,134),(187,53),(56,190),(137,109),(218,28),(29,215),(110,134),
   (191,53),(56,188),(137,107),(218,26),(20,224),(101,143),(182,62),(74,170),
   (155,89),(236,8)]
private def row3_6 : List Pair :=
  [(27,108),(270,351),(513,594),(108,432),(351,675),(594,189),(189,27),(432,270),
   (675,513),(54,216),(297,459),(540,702),(135,540),(378,54),(621,297),(216,135),
   (459,378),(702,621),(30,111),(273,354),(516,597),(111,435),(354,678),(597,192),
   (192,30),(435,273),(678,516),(57,219),(300,462),(543,705),(138,543),(381,57),
   (624,300),(219,138),(462,381),(705,624),(147,579),(582,150),(24,105),(267,348),
   (510,591),(105,429),(348,672),(591,186),(186,24),(429,267),(672,510),(51,213),
   (294,456),(537,699),(132,537),(375,51),(618,294),(213,132),(456,375),(699,618)]
private def row3_7 : List Pair :=
  [(27,108),(756,837),(1485,1566),(270,1080),(999,1809),(1728,351),(513,2052),(1242,594),
   (1971,1323),(108,432),(837,1161),(1566,1890),(351,1404),(1080,2133),(1809,675),(594,189),
   (1323,918),(2052,1647),(189,756),(918,1485),(1647,27),(432,1728),(1161,270),(1890,999),
   (675,513),(1404,1242),(2133,1971),(54,216),(783,945),(1512,1674),(297,1188),(1026,1917),
   (1755,459),(540,2160),(1269,702),(1998,1431),(135,540),(864,1269),(1593,1998),(378,1512),
   (1107,54),(1836,783),(621,297),(1350,1026),(2079,1755),(216,864),(945,1593),(1674,135),
   (459,1836),(1188,378),(1917,1107),(702,621),(1431,1350),(2160,2079),(30,111),(759,840),
   (1488,1569),(273,1083),(1002,1812),(1731,354),(516,2055),(1245,597),(1974,1326),(111,435),
   (840,1164),(1569,1893),(354,1407),(1083,2136),(1812,678),(597,192),(1326,921),(2055,1650),
   (192,759),(921,1488),(1650,30),(435,1731),(1164,273),(1893,1002),(678,516),(1407,1245),
   (2136,1974),(57,219),(786,948),(1515,1677),(300,1191),(1029,1920),(1758,462),(543,2163),
   (1272,705),(2001,1434),(138,543),(867,1272),(1596,2001),(381,1515),(1110,57),(1839,786),
   (624,300),(1353,1029),(2082,1758),(219,867),(948,1596),(1677,138),(462,1839),(1191,381),
   (1920,1110),(705,624),(1434,1353),(2163,2082),(24,105),(753,834),(1482,1563),(267,1077),
   (996,1806),(1725,348),(510,2049),(1239,591),(1968,1320),(105,429),(834,1158),(1563,1887),
   (348,1401),(1077,2130),(1806,672),(591,186),(1320,915),(2049,1644),(186,753),(915,1482),
   (1644,24),(429,1725),(1158,267),(1887,996),(672,510),(1401,1239),(2130,1968),(51,213),
   (780,942),(1509,1671),(294,1185),(1023,1914),(1752,456),(537,2157),(1266,699),(1995,1428),
   (132,537),(861,1266),(1590,1995),(375,1509),(1104,51),(1833,780),(618,294),(1347,1023),
   (2076,1752),(213,861),(942,1590),(1671,132),(456,1833),(1185,375),(1914,1104),(699,618),
   (1428,1347),(2157,2076)]
private def row3_8 : List Pair :=
  [(27,108),(2214,2295),(4401,4482),(756,3024),(2943,5211),(5130,837),(1485,5940),(3672,1566),
   (5859,3753),(270,1080),(2457,3267),(4644,5454),(999,3996),(3186,6183),(5373,1809),(1728,351),
   (3915,2538),(6102,4725),(513,2052),(2700,4239),(4887,6426),(1242,4968),(3429,594),(5616,2781),
   (1971,1323),(4158,3510),(6345,5697),(108,432),(2295,2619),(4482,4806),(837,3348),(3024,5535),
   (5211,1161),(1566,6264),(3753,1890),(5940,4077),(351,1404),(2538,3591),(4725,5778),(1080,4320),
   (3267,6507),(5454,2133),(1809,675),(3996,2862),(6183,5049),(594,2376),(2781,4563),(4968,189),
   (1323,5292),(3510,918),(5697,3105),(2052,1647),(4239,3834),(6426,6021),(189,756),(2376,2943),
   (4563,5130),(918,3672),(3105,5859),(5292,1485),(1647,27),(3834,2214),(6021,4401),(432,1728),
   (2619,3915),(4806,6102),(1161,4644),(3348,270),(5535,2457),(1890,999),(4077,3186),(6264,5373),
   (675,2700),(2862,4887),(5049,513),(1404,5616),(3591,1242),(5778,3429),(2133,1971),(4320,4158),
   (6507,6345),(54,216),(2241,2403),(4428,4590),(783,3132),(2970,5319),(5157,945),(1512,6048),
   (3699,1674),(5886,3861),(297,1188),(2484,3375),(4671,5562),(1026,4104),(3213,6291),(5400,1917),
   (1755,459),(3942,2646),(6129,4833),(540,2160),(2727,4347),(4914,6534),(1269,5076),(3456,702),
   (5643,2889),(1998,1431),(4185,3618),(6372,5805),(135,540),(2322,2727),(4509,4914),(864,3456),
   (3051,5643),(5238,1269),(1593,6372),(3780,1998),(5967,4185),(378,1512),(2565,3699),(4752,5886),
   (1107,4428),(3294,54),(5481,2241),(1836,783),(4023,2970),(6210,5157),(621,2484),(2808,4671),
   (4995,297),(1350,5400),(3537,1026),(5724,3213),(2079,1755),(4266,3942),(6453,6129),(216,864),
   (2403,3051),(4590,5238),(945,3780),(3132,5967),(5319,1593),(1674,135),(3861,2322),(6048,4509),
   (459,1836),(2646,4023),(4833,6210),(1188,4752),(3375,378),(5562,2565),(1917,1107),(4104,3294),
   (6291,5481),(702,2808),(2889,4995),(5076,621),(1431,5724),(3618,1350),(5805,3537),(2160,2079),
   (4347,4266),(6534,6453)]
private def row3_9 : List Pair :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_0 : pass 3 0 row3_0 row3_1 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_1 : pass 3 1 row3_1 row3_2 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_2 : pass 3 2 row3_2 row3_3 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_3 : pass 3 3 row3_3 row3_4 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_4 : pass 3 4 row3_4 row3_5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_5 : pass 3 5 row3_5 row3_6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_6 : pass 3 6 row3_6 row3_7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_7 : pass 3 7 row3_7 row3_8 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step3_8 : pass 3 8 row3_8 row3_9 = true := by decide +kernel
private def row5_0 : List Pair :=
  [(0,0)]
private def row5_1 : List Pair :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),
   (1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),
   (3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),
   (4,4)]
private def row5_2 : List Pair :=
  [(0,0),(5,20),(10,15),(15,10),(20,5),(0,1),(5,11),(15,6),
   (20,16),(0,2),(0,22),(0,3),(0,23),(0,24),(5,9),(10,19),
   (15,4),(20,14),(1,0),(6,15),(11,5),(16,20),(1,1),(6,21),
   (21,6),(1,2),(1,22),(1,3),(1,23),(1,24),(6,19),(11,14),
   (16,9),(21,4),(2,0),(22,0),(2,1),(22,1),(2,2),(2,22),
   (22,2),(22,22),(2,3),(2,23),(7,8),(7,18),(17,8),(17,18),
   (22,3),(22,23),(2,24),(22,24),(3,0),(23,0),(3,1),(23,1),
   (3,2),(3,22),(8,7),(8,17),(18,7),(18,17),(23,2),(23,22),
   (3,3),(3,23),(23,3),(23,23),(3,24),(23,24),(9,5),(14,20),
   (19,10),(24,0),(4,21),(9,16),(14,11),(19,6),(24,1),(24,2),
   (24,22),(24,3),(24,23),(4,19),(19,4),(24,24)]
private def row5_3 : List Pair :=
  [(0,0),(25,100),(50,75),(75,50),(100,25),(0,1),(25,51),(50,101),
   (75,26),(100,76),(5,11),(0,2),(0,122),(0,3),(0,123),(0,124),
   (25,49),(50,99),(75,24),(100,74),(45,89),(70,14),(120,114),(1,0),
   (26,75),(51,25),(76,100),(101,50),(1,1),(26,101),(51,76),(76,51),
   (101,26),(1,2),(1,122),(1,3),(1,123),(1,124),(51,74),(76,49),
   (2,0),(122,0),(2,1),(122,1),(2,2),(2,122),(122,2),(22,97),
   (47,72),(72,47),(97,22),(122,122),(2,3),(27,28),(52,53),(77,78),
   (102,103),(2,123),(27,98),(52,73),(77,48),(102,23),(22,103),(47,78),
   (72,53),(97,28),(122,3),(22,23),(97,98),(122,123),(2,124),(122,124),
   (3,0),(123,0),(3,1),(123,1),(3,2),(28,27),(103,102),(3,122),
   (28,97),(53,72),(78,47),(103,22),(23,102),(48,77),(73,52),(98,27),
   (123,2),(23,22),(48,47),(73,72),(98,97),(123,122),(3,3),(28,103),
   (53,78),(78,53),(103,28),(3,123),(123,3),(123,123),(3,124),(123,124),
   (24,75),(49,25),(74,100),(99,50),(124,0),(24,101),(49,76),(74,51),
   (99,26),(124,1),(124,2),(124,122),(124,3),(124,123),(24,99),(49,74),
   (74,49),(99,24),(124,124)]
private def row5_4 : List Pair :=
  [(125,500),(250,375),(375,250),(500,125),(250,501),(375,126),(125,249),(250,499),
   (375,124),(500,374),(251,125),(376,500),(126,501),(501,126),(126,499),(251,374),
   (376,249),(501,124),(122,497),(247,372),(372,247),(497,122),(127,128),(252,253),
   (377,378),(502,503),(127,498),(252,373),(377,248),(502,123),(122,503),(247,378),
   (372,253),(497,128),(22,23),(147,148),(272,273),(397,398),(522,523),(97,98),
   (222,223),(347,348),(472,473),(597,598),(122,123),(247,248),(372,373),(497,498),
   (128,127),(253,252),(378,377),(503,502),(28,27),(153,152),(278,277),(403,402),
   (528,527),(103,102),(228,227),(353,352),(478,477),(603,602),(128,497),(253,372),
   (378,247),(503,122),(123,502),(248,377),(373,252),(498,127),(123,122),(248,247),
   (373,372),(498,497),(128,503),(253,378),(378,253),(503,128),(249,125),(374,500),
   (124,501),(249,376),(374,251),(499,126),(124,499),(499,124)]
private def row5_5 : List Pair :=
  [(122,497),(747,2997),(1372,2372),(1997,1747),(2622,1122),(247,997),(872,372),(1497,2872),
   (2122,2247),(2747,1622),(372,1497),(997,872),(1622,247),(2247,2747),(2872,2122),(497,1997),
   (1122,1372),(1747,747),(2372,122),(2997,2622),(122,123),(747,748),(1372,1373),(1997,1998),
   (2622,2623),(247,248),(872,873),(1497,1498),(2122,2123),(2747,2748),(372,373),(997,998),
   (1622,1623),(2247,2248),(2872,2873),(497,498),(1122,1123),(1747,1748),(2372,2373),(2997,2998),
   (128,127),(753,752),(1378,1377),(2003,2002),(2628,2627),(253,252),(878,877),(1503,1502),
   (2128,2127),(2753,2752),(378,377),(1003,1002),(1628,1627),(2253,2252),(2878,2877),(503,502),
   (1128,1127),(1753,1752),(2378,2377),(3003,3002),(128,503),(753,3003),(1378,2378),(2003,1753),
   (2628,1128),(253,1003),(878,378),(1503,2878),(2128,2253),(2753,1628),(378,1503),(1003,878),
   (1628,253),(2253,2753),(2878,2128),(503,2003),(1128,1378),(1753,753),(2378,128),(3003,2628)]
private def row5_6 : List Pair :=
  []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_0 : pass 5 0 row5_0 row5_1 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_1 : pass 5 1 row5_1 row5_2 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_2 : pass 5 2 row5_2 row5_3 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_3 : pass 5 3 row5_3 row5_4 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_4 : pass 5 4 row5_4 row5_5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
private lemma step5_5 : pass 5 5 row5_5 row5_6 = true := by decide +kernel

private lemma digit_step (p k X : ℕ) (hp : 0 < p) :
    ∃ i ∈ List.range p, X % p^(k+1) = X % p^k + p^k*i := by
  refine ⟨(X / p^k) % p, List.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
  rw [pow_succ, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod X (p^k) p]
  exact (Nat.mod_add_div _ _).symm

private def Found (p X Y : ℕ) : Prop :=
  ∃ k : ℕ, solved p k (X%p^k) (Y%p^k) = true

private lemma advance {p r X Y : ℕ} (hp : 0<p) (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near p X r) (ny : Near p Y r)
    {k : ℕ} {l t : List Pair} (step : pass p k l t = true)
    (hin : Found p X Y ∨ (X%p^k,Y%p^k) ∈ l) :
    Found p X Y ∨ (X%p^(k+1),Y%p^(k+1)) ∈ t := by
  rcases hin with h|h
  · exact Or.inl h
  obtain ⟨i,hi,xi⟩ := digit_step p k X hp
  obtain ⟨j,hj,yj⟩ := digit_step p k Y hp
  simp only [pass, List.all_eq_true] at step
  have a := step _ h i hi j hj
  simp only [nextOK, ← xi, ← yj, low_feasible (Nat.succ_pos k) hr eq nx ny,
    Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at a
  exact a.elim Or.inr (fun z => Or.inl ⟨k+1,z⟩)


private lemma find3 {r X Y : ℕ} (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near 3 X r) (ny : Near 3 Y r) :
    Found 3 X Y := by
  have go := @advance 3 r X Y (by decide) hr eq nx ny
  have h0 : Found 3 X Y ∨ (X%3^0,Y%3^0) ∈ row3_0 := by
    right
    simp [row3_0, Nat.mod_one]
  have h1 := go step3_0 h0
  have h2 := go step3_1 h1
  have h3 := go step3_2 h2
  have h4 := go step3_3 h3
  have h5 := go step3_4 h4
  have h6 := go step3_5 h5
  have h7 := go step3_6 h6
  have h8 := go step3_7 h7
  have h9 := go step3_8 h8
  simpa only [row3_9, List.not_mem_nil, or_false] using h9

private lemma find5 {r X Y : ℕ} (hr : r<4)
    (eq : F Y = 4*F X) (nx : Near 5 X r) (ny : Near 5 Y r) :
    Found 5 X Y := by
  have go := @advance 5 r X Y (by decide) hr eq nx ny
  have h0 : Found 5 X Y ∨ (X%5^0,Y%5^0) ∈ row5_0 := by
    right
    simp [row5_0, Nat.mod_one]
  have h1 := go step5_0 h0
  have h2 := go step5_1 h1
  have h3 := go step5_2 h2
  have h4 := go step5_3 h3
  have h5 := go step5_4 h4
  have h6 := go step5_5 h5
  simpa only [row5_6, List.not_mem_nil, or_false] using h6


def matchDer (p : ℕ) (a b : ℤ) : Prop :=
  if p=3 then ((9:ℤ)∣der a ↔ (9:ℤ)∣der b) else ((5:ℤ)∣der a ↔ (5:ℤ)∣der b)

def highOK (p : ℕ) : Prop :=
  ∀ i ∈ List.range 7, ∀ j ∈ List.range 7,
    let a := (i:ℤ)-3
    let b := (j:ℤ)-3
    matchDer p a b →
    ∀ s ∈ List.range 2, ∀ u ∈ List.range p, u ≠ 0 →
      let d := fun n => highDigit p a b s u (axis n)
      (holes d).length ≤ 1 ∧ checks p ((a%(p:ℤ)^2).toNat) ((b%(p:ℤ)^2).toNat) d = true

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
lemma all_high_three : highOK 3 := by
  unfold highOK matchDer
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
lemma all_high_five : highOK 5 := by
  unfold highOK matchDer
  decide +kernel


def actual (p X Y i : ℕ) := atom p (expr X Y (axis i))

private def Good (p X Y : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ) (z : ℕ), (∀ i<48, actual p X Y i = fill d z i) ∧ checkBits p X Y d z = true

private lemma finish {p X Y x y : ℕ} (hp : p=3 ∨ p=5)
    (hx : X%p^2 = x%p^2) (hy : Y%p^2 = y%p^2)
    (d : ℕ → ℕ) (hc : checks p x y d = true)
    (hz : ∃ z ∈ (if (holes d).isEmpty then [0] else [0,1,2,3]),
      ∀ i<48, actual p X Y i = fill d z i) : Good p X Y := by
  obtain ⟨z,hz,he⟩ := hz
  have ch := List.all_eq_true.mp hc z hz
  refine ⟨d,z,he,?_⟩
  rcases hp with rfl|rfl
  · change X%9=x%9 at hx
    change Y%9=y%9 at hy
    simpa only [checkBits, bits, if_true, hx, hy] using ch
  · change X%25=x%25 at hx
    change Y%25=y%25 at hy
    simpa only [checkBits, bits, if_neg (by decide : (5:ℕ)≠3), hx, hy] using ch

private lemma tangentFive (X Y : ℤ) (hx : X ≡ 0 [ZMOD 5]) (hy : Y ≡ 0 [ZMOD 5])
    (nx : X ≠ 0) (nl : 4*X-Y ≠ 0) (eq : F Y=4*F X) :
    atom 5 (4*X-Y) = atom 5 X ^^^ 3 := by
  let C := 2940 - 14280*X^2 + 16380*X^4
  let D := sec 1 (4*X) Y
  have e : (4*X-Y)*D = X^3*C := by
    unfold C D
    rw [secOne, eq]
    unfold F
    ring
  have hx2 : X^2 ≡ 0 [ZMOD (5:ℤ)^2] := by
    exact Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (Int.modEq_zero_iff_dvd.mp hx) 2)
  have hx4 : X^4 ≡ 0 [ZMOD (5:ℤ)^2] := by
    rw [show (4:ℕ)=2+2 by rfl, pow_add]
    simpa using hx2.mul_right (X^2)
  have hC : C ≡ 2940 [ZMOD (5:ℤ)^2] := by
    simpa only [mul_zero, sub_zero, add_zero, C] using
      ((hx2.mul_left 14280).sub_left 2940).add (hx4.mul_left 16380)
  have hD : D ≡ -36 [ZMOD (5:ℤ)^1] := by
    rw [pow_one]
    exact sec_mod 1 0 (4*X) Y 5 (by simpa using hx.mul_left 4) (by simpa using hy)
  have hp : (5:ℕ)=3 ∨ (5:ℕ)=5 := Or.inr rfl
  obtain ⟨nc,ac⟩ := cap_sound hp (k:=2) hC (by decide)
  obtain ⟨nd,ad⟩ := cap_sound hp (k:=1) hD (by decide)
  change atom 5 C = 3 at ac
  change atom 5 D = 0 at ad
  have h := congrArg (atom 5) e
  rw [atom_mul hp nl nd, ad, Nat.xor_zero, atom_mul hp (pow_ne_zero _ nx) nc, ac,
    pow_succ, atom_mul hp (pow_ne_zero _ nx) nx, pow_two, atom_mul hp nx nx,
    Nat.xor_self, Nat.zero_xor] at h
  exact h

private lemma low_result {p X Y : ℕ} (hp : p=3 ∨ p=5) (found : Found p X Y)
    (eq : F Y=4*F X) (gap : X+7≤Y) (le : Y+4≤2*X) : Good p X Y := by
  obtain ⟨k,hk⟩ := found
  simp only [solved, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨k2,ha⟩,ch⟩ := hk
  let d := lowDigit p k (X%p^k) (Y%p^k)
  have same (i : ℕ) (_ : i<48) (h : d i≠4) : actual p X Y i = d i := by
    have e : expr X Y (axis i) ≡ expr (X%p^k:ℕ) (Y%p^k:ℕ) (axis i) [ZMOD (p:ℤ)^k] := by
      unfold expr
      exact (((centerMod X p k).mul_left _).add ((centerMod Y p k).mul_left _)).add_right _
    unfold actual
    unfold d lowDigit at h ⊢
    split at h
    · rename_i hc
      rw [if_pos hc]
      obtain ⟨rfl, rfl, hx, hy⟩ := hc
      have md (Z : ℕ) (hz : (Z%5^k)%5 = 0) : (Z:ℤ) ≡ 0 [ZMOD 5] := by
        rw [Nat.mod_mod_of_dvd Z (dvd_pow_self _ (by omega))] at hz
        exact_mod_cast (show Z ≡ 0 [MOD 5] by simpa [Nat.ModEq] using hz)
      have hc : cap 5 k (X%5^k:ℕ) ≠ 4 := by
        intro he
        exact h (if_pos he)
      rw [if_neg hc, show axis 28=(4,-1,0) by decide +kernel]
      simp only [expr, neg_one_mul, add_zero, ← sub_eq_add_neg]
      rw [tangentFive X Y (md X hx) (md Y hy) (by omega) (by omega) eq,
        (cap_sound hp (centerMod X 5 k) hc).2]
    · rename_i hc
      rw [if_neg hc]
      exact (cap_sound hp e h).2
  have ab (i : ℕ) (_ : i<48) : actual p X Y i < 4 := atom_bound _ _
  have md (Z : ℕ) : Z%p^2=(Z%p^k)%p^2 :=
    (Nat.mod_mod_of_dvd Z (pow_dvd_pow _ k2)).symm
  apply finish hp (md X) (md Y) d ch
  change allowed p k (X%p^k) (Y%p^k) d = true at ha
  simp only [allowed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
  rcases ha with h|⟨⟨rfl,k4⟩,h⟩
  · exact fill_one d _ same ab h
  have sm (Z : ℕ) : (5*(Z%3^k))%81=(5*Z)%81 := by
    have hh : Z%3^k ≡ Z [MOD 81] :=
      Nat.mod_mod_of_dvd Z (show 81 ∣ 3^k from pow_dvd_pow 3 k4)
    exact hh.mul_left 5
  rw [sm X,sm Y] at h
  rcases h with ⟨⟨hh,hx⟩,hy⟩|⟨⟨hh,hx⟩,hy⟩
  · apply fill_two d _ same ab 18 43 (by decide) (by decide) hh
    have ex : 5*(X:ℤ) ≡ -8*(1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have ey : 5*(Y:ℤ) ≡ 13*(1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have em := small_link X Y 1 (Or.inl rfl) eq ex ey (by omega) (by omega)
    unfold actual
    rw [show axis 18=(1,1,-1) by decide +kernel, show axis 43=(4,-1,9) by decide +kernel]
    simpa [expr, sub_eq_add_neg] using em
  · apply fill_two d _ same ab 19 44 (by decide) (by decide) hh
    have ex : 5*(X:ℤ) ≡ -8*(-1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have ey : 5*(Y:ℤ) ≡ 13*(-1:ℤ) [ZMOD (3:ℤ)^4] := by unfold Int.ModEq; norm_num; omega
    have em := small_link X Y (-1) (Or.inr rfl) eq ex ey (by omega) (by omega)
    unfold actual
    rw [show axis 19=(1,1,1) by decide +kernel, show axis 44=(4,-1,-9) by decide +kernel]
    simpa [expr, sub_eq_add_neg] using em

private lemma roots (i : ℕ) (hi : i≤6) : F ((i:ℤ)-3) = 0 := by
  interval_cases i <;> decide

private lemma high_mod {p r X : ℕ} {a U : ℤ} (hr : 4≤r) (hx : (X:ℤ)=a+(p:ℤ)^r*U) :
    X%p^2 = (a%(p:ℤ)^2).toNat % p^2 := by
  have e : (X:ℤ) ≡ a [ZMOD (p:ℤ)^2] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [hx, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2≤r)) _
  unfold Int.ModEq at e
  rw [← e, ← Nat.cast_pow, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_mod]

private lemma high_result {p r X Y i j : ℕ} {U V : ℤ} (hp : p=3 ∨ p=5)
    (hr : 4≤r) (hi : i≤6) (hj : j≤6)
    (hu : ¬(p:ℤ)∣U) (hv : ¬(p:ℤ)∣V)
    (hx : (X:ℤ)=((i:ℤ)-3)+(p:ℤ)^r*U) (hy : (Y:ℤ)=((j:ℤ)-3)+(p:ℤ)^r*V)
    (eq : F Y=4*F X) (pos : ∀ n<48, expr X Y (axis n)≠0) : Good p X Y := by
  have test : highOK p := by rcases hp with rfl | rfl; exact all_high_three; exact all_high_five
  have pp : 0 < (p:ℤ) := by omega
  have e0 := Int.emod_nonneg U pp.ne'
  have e1 := Int.emod_lt_of_pos U pp
  have e2 : U%(p:ℤ) ≠ 0 := fun h => hu (Int.dvd_of_emod_eq_zero h)
  have ma := roots i hi
  have mb := roots j hj
  have hm := der_match hp hr hx hy hu hv eq ma mb
  have ht := test i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) hm
    (r%2) (List.mem_range.mpr (by omega)) (U%p).toNat (List.mem_range.mpr (by omega)) (by omega)
  let d := fun n => highDigit p ((i:ℤ)-3) ((j:ℤ)-3) (r%2) (U%p).toNat (axis n)
  apply finish hp (high_mod hr hx) (high_mod hr hy) d ht.2
  apply fill_one d _ _ (fun n _ => atom_bound _ _) ht.1
  intro n hn h
  exact high_sound hp hr hx hy hu hv eq ma mb _ (pos n hn) h


def data : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(maskA,1,a3,a5,1), (maskB,0,b3,b5,0)]

lemma extract {p X Y : ℕ} (hp : p = 3 ∨ p = 5) (I : ℕ → ℕ) (U : ℕ → ℤ)
    (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i) (d : ℕ → ℕ) (z : ℕ)
    (h : ∀ i < 48, tag p (I i) (U i) = fill d z i) (hc : checkBits p X Y d z = true) :
    ∀ t ∈ data, ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      (z^2 * 2^(if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0))%p := by
  let ev := word fun i => fill d z i / 2 == 1
  let un := word fun i => fill d z i % 2 == 1
  have hv (i : ℕ) (hi : i < 48) : ev.testBit i = (I i % 2 == 1) := by
    unfold ev
    rw [word_bit _ i hi]
    rw [← h i hi, tag]
    rcases Nat.mod_two_eq_zero_or_one (I i) with q | q <;>
      rw [q] <;> cases nonsq p (U i) <;> rfl
  have hn (i : ℕ) (hi : i < 48) : un.testBit i = nonsq p (U i) := by
    unfold un
    rw [word_bit _ i hi]
    rw [← h i hi, tag]
    rcases Nat.mod_two_eq_zero_or_one (I i) with q | q <;>
      rw [q] <;> cases nonsq p (U i) <;> rfl
  have hm : signBit p maskA ev un = bits p X Y a3 a5 ∧
      signBit p maskB ev un = bits p X Y b3 b5 := by
    simpa only [checkBits, Bool.and_eq_true, beq_iff_eq, ev, un] using hc
  intro t ht
  refine signSound hp I U t.1 ev un _ hu hv hn ?_
  have eq : signBit p t.1 ev un = bits p X Y t.2.2.1 t.2.2.2.1 := by
    simp only [data, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hm.1
    · exact hm.2
  rw [eq, bits]
  rcases hp with rfl | rfl <;> rfl

open Finset

-- A positive prime exponent of the lcm is attained by a member.
private lemma attained {p : ℕ} (s : Finset ℕ) (hn : ∀ i ∈ s, i ≠ 0)
    (hp : 0 < (s.lcm id).factorization p) :
    ∃ i ∈ s, i.factorization p = (s.lcm id).factorization p := by
  induction s using Finset.induction_on with
  | empty => simp at hp
  | @insert x s _ ih =>
    have hx : x ≠ 0 := hn x (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, j ≠ 0 := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    have ht : s.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs
    have he : ((insert x s).lcm id).factorization p =
        max (x.factorization p) ((s.lcm id).factorization p) := by
      rw [Finset.lcm_insert]
      change (Nat.lcm x (s.lcm id)).factorization p = _
      rw [Nat.factorization_lcm hx ht]
      rfl
    rw [he] at hp ⊢
    rcases le_total ((s.lcm id).factorization p) (x.factorization p) with h|h
    · exact ⟨x, Finset.mem_insert_self _ _, (max_eq_left h).symm⟩
    · rw [max_eq_right h] at hp ⊢
      obtain ⟨i, hi, hv⟩ := ih hs hp
      exact ⟨i, Finset.mem_insert_of_mem hi, hv⟩

private lemma nearOne (n p : ℕ) (hp : p.Prime) (hb : p ≤ 7) :
    0 < (lcmInterval n 7).factorization p ∧
    ∃ (a : ℕ) (u : ℤ), a ≤ 6 ∧ ¬ (p:ℤ) ∣ u ∧
      ((n+4:ℕ):ℤ) = ((a:ℤ)-3)+(p:ℤ)^((lcmInterval n 7).factorization p)*u := by
  let s := Finset.Ioc n (n+7)
  have hn : ∀ i ∈ s, i ≠ 0 := fun i hi =>
    (Nat.zero_le n |>.trans_lt (Finset.mem_Ioc.mp hi).1).ne'
  have hpos : 0 < (s.lcm id).factorization p := by
    apply hp.factorization_pos_of_dvd (Finset.lcm_ne_zero_iff.mpr hn)
    have hm : p*(n/p)+p ∈ s := by
      have := Nat.mod_add_div n p
      have := Nat.mod_lt n hp.pos
      apply Finset.mem_Ioc.mpr
      omega
    have hd : p ∣ p*(n/p)+p := Nat.dvd_add (Nat.dvd_mul_right _ _) (dvd_refl p)
    exact hd.trans (Finset.dvd_lcm hm)
  obtain ⟨i, hi, hv⟩ := attained s hn hpos
  have hpci := Nat.not_dvd_ordCompl hp (hn i hi)
  have he : p^((s.lcm id).factorization p)*(ordCompl[p] i) = i := by
    rw [← hv]
    exact Nat.ordProj_mul_ordCompl_eq_self i p
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
  refine ⟨hpos, n+7-i, ((ordCompl[p] i):ℤ), by omega, ?_, ?_⟩
  · exact fun h => hpci (Int.natCast_dvd_natCast.mp h)
  · have hc : (p:ℤ)^((s.lcm id).factorization p)*((ordCompl[p] i):ℤ) = i := by
      exact_mod_cast he
    change ((n+4:ℕ):ℤ) = _ + (p:ℤ)^((s.lcm id).factorization p)*((ordCompl[p] i):ℤ)
    rw [hc]
    omega

private lemma nearMax (n p : ℕ) (hp : p.Prime) (c : ℕ) (hc : c ≤ 6) :
    ¬ (p:ℤ)^((lcmInterval n 7).factorization p+1) ∣ ((n+4:ℕ):ℤ)-((c:ℤ)-3) := by
  have ht : n+7-c ∈ Finset.Ioc n (n+7) := Finset.mem_Ioc.mpr (by omega)
  have hn : lcmInterval n 7 ≠ 0 := by
    unfold lcmInterval
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact (Nat.zero_le n |>.trans_lt (Finset.mem_Ioc.mp hi).1).ne'
  have hd : n+7-c ∣ lcmInterval n 7 := Finset.dvd_lcm ht
  rw [show ((n+4:ℕ):ℤ)-((c:ℤ)-3) = ((n+7-c:ℕ):ℤ) by omega,
    ← Int.natCast_pow, Int.natCast_dvd_natCast]
  intro h
  exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization hn).mp (h.trans hd))

lemma nearest {n m p : ℕ} (hp : p=3 ∨ p=5)
    (eq : (lcmInterval n 7).factorization p = (lcmInterval m 7).factorization p) :
    ∃ (r a b : ℕ) (u v : ℤ), 0<r ∧ a≤6 ∧ b≤6 ∧ ¬(p:ℤ)∣u ∧ ¬(p:ℤ)∣v ∧
      ((n+4:ℕ):ℤ)=((a:ℤ)-3)+(p:ℤ)^r*u ∧
      ((m+4:ℕ):ℤ)=((b:ℤ)-3)+(p:ℤ)^r*v ∧
      (∀ c : ℕ, c ≤ 6 → ¬ (p:ℤ)^(r+1) ∣ ((n+4:ℕ):ℤ)-((c:ℤ)-3)) ∧
      (∀ c : ℕ, c ≤ 6 → ¬ (p:ℤ)^(r+1) ∣ ((m+4:ℕ):ℤ)-((c:ℤ)-3)) := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have hb : p ≤ 7 := by omega
  obtain ⟨hr,a,u,ha,hu,hx⟩ := nearOne n p pp hb
  obtain ⟨_,b,v,hb,hv,hy⟩ := nearOne m p pp hb
  rw [← eq] at hy
  refine ⟨_,a,b,u,v,hr,ha,hb,hu,hv,hx,hy,nearMax n p pp,?_⟩
  rw [eq]
  exact nearMax m p pp

private def vals (X Y : ℕ) : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]

private lemma getMapped {K : Type} (g : ℕ → K) (l : List ℕ) (i : ℕ) :
    (l.map g).getD i (g 1) = g (l.getD i 1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private lemma line_value {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
    ((vals X Y).getD i 1 : ℤ) = expr X Y (axis i) := by
  let g := fun l : ℤ × ℤ × ℤ => l.1*X + l.2.1*Y + l.2.2
  have ht : (vals X Y).map (fun a : ℕ => (a : ℤ)) = forms.map g := by
    simp (disch := omega) only [vals, forms, g, List.map_cons, List.map_nil,
      Nat.cast_add, Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    simp only [List.cons.injEq]
    repeat' first | constructor | ring
  change ((vals X Y).getD i 1 : ℤ) = g (forms.getD i (0,0,1))
  rw [← getMapped (fun a : ℕ => (a : ℤ)) (vals X Y) i, ht]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases forms[i]? <;> simp [g]

private lemma positive_vals {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
    0 < (vals X Y).getD i 1 := by
  have h : ∀ x ∈ vals X Y, 0 < x := by
    simp only [vals, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    repeat' first | apply And.intro | omega
  rw [List.getD_eq_getElem?_getD]
  by_cases b : i < (vals X Y).length
  · rw [List.getElem?_eq_getElem b]
    exact h _ (List.getElem_mem _)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.one_pos

private lemma convert_form {X Y p : ℕ} (hp : p=3 ∨ p=5)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X) (i : ℕ) :
    ∃ k a : ℕ, (vals X Y).getD i 1 = p^k*a ∧ ¬p∣a ∧
      actual p X Y i = tag p k a := by
  let l := (vals X Y).getD i 1
  have pos : 0 < (l:ℤ) := by exact_mod_cast positive_vals gap le i
  obtain ⟨k,a,e,u,h⟩ := decomp hp pos.ne'
  have na : 0 ≤ a := by
    by_contra! ha
    have neg := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Int.natCast_nonneg p) k) ha.le
    exact pos.not_ge (e.trans_le neg)
  have he := Int.toNat_of_nonneg na
  refine ⟨k,a.toNat,?_,?_,?_⟩
  · have aux : (l:ℤ)=(p:ℤ)^k*(a.toNat:ℤ) := by rw [he];exact e
    exact_mod_cast aux
  · intro dv
    apply u
    rw [← he]
    exact_mod_cast dv
  · unfold actual
    rw [← line_value gap le,he]
    exact h

private lemma intCurve {X Y : ℕ} (gap : X+7≤Y) (le : Y+4≤2*X)
    (eq : Y*(Y^2-1)*(Y^2-4)*(Y^2-9) = 4*(X*(X^2-1)*(X^2-4)*(X^2-9))) :
    F Y = 4*F X := by
  have u : 9 ≤ X^2 := by nlinarith [show 11≤X by omega]
  have v : 9 ≤ Y^2 := by nlinarith [show 11≤Y by omega]
  have hh := congrArg (fun t : ℕ => (t:ℤ)) eq
  simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hh
  exact hh

def Geom : Prop :=
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800,
     1,0x4116830,0x848f800068800168001144001f13100007,1),
    (0x8002e12c1400800a801eaa00000000000000004060b140000209071400000000000848000e000842000b00008038748d5200b1711aa0000000000004403f70002801f7a0008103cc002181324000c4372000c4370222406c049780b00f0cc000c0c02408214104102840820010410010000001028983148c0441c113389036881b00cb2036319180807e0212f9712c52c000,
     0,0x7fffe79,0x284038000a8810108081154001c0314100b,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p≤5 →
    (lcmInterval n 7).factorization p = (lcmInterval m 7).factorization p →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  (∃ i<48, p ∣ L.getD i 1) →
  ∃ (r : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ) (w : ℤ), 0 < r ∧ (p≤5 → r=1) ∧ w.gcd p=1 ∧
    (∀ i<48, ∃ a : ℕ, L.getD i 1=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) ∧
    ∀ t ∈ data, ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      (z^2 * 2^(if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0))%p

end OMA.Small

open OMA.Small

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem OMA.smallGeom : OMA.Small.Geom := by
  intro n m gap eq p prime ne two hval X Y L _hit
  have hp : p=3 ∨ p=5 := by
    have h2 := prime.two_le
    have h4 : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ prime)
    omega
  have gg : X+7≤Y := by unfold X Y; omega
  have lim := OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1.limit (n:=n) (m:=m) eq
  have le : Y+4≤2*X := by unfold X Y; omega
  have curve := intCurve gg le eq
  have pos (i : ℕ) (_ : i<48) : expr X Y (axis i) ≠ 0 := by
    rw [← line_value gg le]
    exact_mod_cast (positive_vals gg le i).ne'
  obtain ⟨r,a,b,U,V,hr,ha,hb,hu,hv,hx,hy,up,vp⟩ := nearest hp hval
  have g : Good p X Y := by
    by_cases big : 4≤r
    · exact high_result hp big ha hb hu hv hx hy curve pos
    · have nx : Near p X r :=
        ⟨⟨a,ha,U,by change ((n+4:ℕ):ℤ)-_ = _; rw [hx,add_sub_cancel_left]⟩,up⟩
      have ny : Near p Y r :=
        ⟨⟨b,hb,V,by change ((m+4:ℕ):ℤ)-_ = _; rw [hy,add_sub_cancel_left]⟩,vp⟩
      apply low_result hp _ curve gg le
      rcases hp with rfl|rfl
      · exact find3 (by omega) curve nx ny
      · exact find5 (by omega) curve nx ny
  obtain ⟨d,z,he,hc⟩ := g
  choose I A h using convert_form hp gg le
  let B := fun i => (A i : ℤ)
  have unit (i : ℕ) (_ : i<48) : ¬ (p:ℤ) ∣ B i := by
    unfold B
    exact_mod_cast (h i).2.1
  have fillEq (i : ℕ) (hi : i<48) : tag p (I i) (B i) = fill d z i :=
    (h i).2.2.symm.trans (he i hi)
  refine ⟨1,I,B,1,by decide,fun _ => rfl, by simp,?_,?_⟩
  · intro i _
    refine ⟨A i,?_,(h i).2.1,?_⟩
    · rw [one_mul]
      exact (h i).1
    · simp [B]
  · exact extract hp I B unit d z fillEq hc

end

-- Credit: @KoukiHama
/- A residue test for many odd-prime symbols with arbitrarily large
orders of contact. The input is a common local parameter of order r,
with unit part w. The units A and B may be signed. -/
namespace SignParam
open Finset

def v (p x : ℕ) := x.factorization p
def u (p x : ℕ) := x / p^(v p x)
def h (p a b : ℕ) :=
  jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
    jacobiSym (u p b) p^(v p a)

theorem read_unit {p r a x : ℕ} (hp : Nat.Prime p) (d : ¬p∣a) (e : x=p^r*a) :
    v p x=r ∧ u p x=a := by
  have nz : a ≠ 0 := by intro z;rw [z] at d;exact d (dvd_zero p)
  have t : v p x = r := by
    unfold v
    rw [e,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) nz]
    change (p^r).factorization p + a.factorization p = r
    rw [Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd d,add_zero]
  exact ⟨t,by rw [u,t,e,Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]⟩

theorem parity_power (x : ℤ) (hx : x^2 = 1) (n : ℕ) : x^(n*n)=x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*(n+1)=n*n+2*n+1 by ring,pow_succ,pow_add,pow_mul x 2,hx,
      one_pow,mul_one,ih,pow_succ]

theorem edge (p a b r i j : ℕ) (A B w : ℤ)
    (inv : w.gcd p=1)
    (va : v p a=r*i) (vb : v p b=r*j)
    (ua : (u p a:ℤ) % p=(w^i*A)%p) (ub : (u p b:ℤ) % p=(w^j*B)%p) :
    h p a b = jacobiSym ((-1)^(i*j)*A^j*B^i) p ^ r := by
  have t : jacobiSym (-1) p^2=1 := jacobiSym.sq_one (by simp)
  have s : jacobiSym w p^2=1 := jacobiSym.sq_one inv
  rw [h,va,vb,jacobiSym.mod_left' ua,jacobiSym.mod_left' ub]
  simp only [jacobiSym.mul_left,jacobiSym.pow_left,mul_pow,← pow_mul]
  have minus : jacobiSym (-1) p^(r*i*(r*j))=jacobiSym (-1) p^(i*j*r) := by
    rw [show r*i*(r*j)=r*r*(i*j) by ring,pow_mul,parity_power _ t,←pow_mul,
      mul_comm r]
  have unit : jacobiSym w p^(i*(r*j)) * jacobiSym w p^(j*(r*i)) = 1 := by
    rw [←pow_add,show i*(r*j)+j*(r*i)=2*(i*r*j) by ring,pow_mul,s,one_pow]
  rw [minus]
  calc
    _ = (jacobiSym w p^(i*(r*j)) * jacobiSym w p^(j*(r*i))) *
        (jacobiSym (-1) p^(i*j*r) * jacobiSym A p^(j*r) * jacobiSym B p^(i*r)) := by ring
    _ = _ := by rw [unit,one_mul]

theorem jprod (p : ℕ) (s : Finset ℕ) (f : ℕ → ℤ) :
    ∏ i ∈ s, jacobiSym (f i) p = jacobiSym (∏ i ∈ s, f i) p := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,jacobiSym.one_left]
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha,ih,jacobiSym.mul_left]

theorem contact (p r mask d : ℕ) (L I : ℕ → ℕ) (U : ℕ → ℤ) (w z C : ℤ)
    (inv : w.gcd p=1) (iv : z.gcd p=1)
    (data : ∀ i < d, v p (L i)=r*I i ∧
      (u p (L i):ℤ)%p=(w^(I i)*U i)%p)
    (sq : (∏ i ∈ range d, ∏ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j) then
       (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p=(z^2*C)%p) :
    (∏ i ∈ range d, ∏ j ∈ range (i+1),
      if mask.testBit (i*(i+1)/2+j) then h p (L i) (L j) else 1)=jacobiSym C p ^ r := by
  let M := fun i j : ℕ => if mask.testBit (i*(i+1)/2+j) then
       (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)
  calc
    _ = ∏ i ∈ range d, ∏ j ∈ range (i+1), jacobiSym (M i j) p ^ r := by
      refine prod_congr rfl (fun i hi => prod_congr rfl (fun j hj => ?_))
      have a := data i (mem_range.mp hi)
      have b := data j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) (mem_range.mp hi))
      unfold M
      split
      · exact edge p _ _ r _ _ _ _ w inv a.1 b.1 a.2 b.2
      · rw [jacobiSym.one_left,one_pow]
    _ = jacobiSym (∏ i ∈ range d, ∏ j ∈ range (i+1), M i j) p ^ r := by
      simp only [prod_pow,jprod]
    _ = _ := by rw [jacobiSym.mod_left' sq,jacobiSym.mul_left,jacobiSym.sq_one' iv,one_mul]

theorem general :
  ∀ (p r mask d : ℕ) (L I : ℕ → ℕ) (U : ℕ → ℤ) (w z C : ℤ),
    Nat.Prime p → w.gcd p=1 → z.gcd p=1 →
    (∀ i<d, ∃ a : ℕ, L i=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) →
    (∏ i ∈ range d, ∏ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=(z^2*C)%p →
    (∏ i ∈ range d, ∏ j ∈ range (i+1),
      if mask.testBit (i*(i+1)/2+j) then h p (L i) (L j) else 1) = jacobiSym C p ^ r := by
  intro p r mask d L I U w z C hp inv iv dat sq
  refine contact p r mask d L I U w z C inv iv ?_ sq
  intro i hi
  obtain ⟨a,eq,nd,unit⟩ := dat i hi
  obtain ⟨v1,u1⟩ := read_unit hp nd eq
  exact ⟨v1,by rw [u1];exact unit⟩
theorem smallJacobi (p b : ℕ) (hp : p=3 ∨ p=5) :
    jacobiSym ((2:ℤ)^b) p = (-1)^b := by
  have k : jacobiSym 2 p = -1 := by
    rcases hp with rfl|rfl
    · rw [jacobiSym.at_two (by decide : Odd 3),ZMod.χ₈_nat_eq_if_mod_eight];decide
    · rw [jacobiSym.at_two (by decide : Odd 5),ZMod.χ₈_nat_eq_if_mod_eight];decide
  rw [jacobiSym.pow_left,k]

end SignParam


namespace OMA.Exc
open Finset

def selected (t : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then f i j else 1

lemma addSeven (t : ℕ) (f : ℕ → ℕ → ℤ) (ht : t.testBit 7 = false) :
    selected (t ^^^ 2^7) f = selected t f * f 3 1 := by
  have plain (i j : ℕ) (hj : j ≤ i) :
      i*(i+1)/2+j = 7 ↔ i = 3 ∧ j = 1 := by
    by_cases k : i < 4
    · interval_cases i <;> omega
    have a : 4*5 ≤ i*(i+1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have q :
      (∏ i ∈ range 48, ∏ j ∈ range (i+1),
        if i = 3 then (if j = 1 then f i j else 1) else 1) = f 3 1 := by
    have inner (i : ℕ) : (∏ j ∈ range (i+1),
        if i = 3 then (if j = 1 then f i j else 1) else 1) =
        if i = 3 then f i 1 else 1 := by
      by_cases h : i = 3
      · subst i; simp
      · simp [h]
    simp only [inner]
    simp
  unfold selected
  rw [← q, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have e := plain i j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i*(i+1)/2+j = 7
  · obtain ⟨rfl,rfl⟩ := e.mp h
    rw [h,ht]
    simp
  · have z := mt e.mpr h
    have zero : (2^7 : ℕ).testBit (i*(i+1)/2+j) = false := by
      rw [Nat.testBit_two_pow]
      simp only [decide_eq_false_iff_not]
      omega
    rw [Nat.testBit_two_pow] at zero
    rw [zero, Bool.xor_false]
    by_cases a : i=3
    · rw [if_pos a, if_neg (show j ≠ 1 from fun b => z ⟨a,b⟩), mul_one]
    · rw [if_neg a, mul_one]

lemma sevenSign {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    SignParam.h p 7 3 = if p=7 then -1 else 1 := by
  have v3 := Nat.factorization_eq_zero_of_not_dvd
    (show ¬p∣3 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  unfold SignParam.h SignParam.u SignParam.v
  rw [v3, mul_zero, pow_zero, pow_zero, one_mul, pow_zero, Nat.div_one]
  by_cases h : p = 7
  · subst p
    rw [Nat.Prime.factorization_self (by decide : Nat.Prime 7), pow_one, if_pos rfl]
    norm_num
  · have v7 := Nat.factorization_eq_zero_of_not_dvd (show ¬p∣7 from fun hd =>
      h ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hd))
    rw [v7,pow_zero,if_neg h,one_mul]

def firstMask : ℕ := 0xc600306018080009c013cd84111e47579c000002625500000000000002004b41108038643fa000907d2cc01008402c1000414e1400200872c00024810000000000000000002000c43700230124001681c002241040c0c02408290b84140ae2c20130400920009902228be028b4105c0124a8d00e101e049d091630d64b81c023025850f1760800

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
lemma highSigns {X Y p : ℕ} (prime : p.Prime) (hp : 5 < p) (cert : Out X Y p) :
    let L := vals X Y
    let f := fun i j => SignParam.h p (L.getD i 1) (L.getD j 1)
    selected firstMask f = (if p=7 then -1 else 1) ∧ selected maskB f = 1 := by
  intro L f
  obtain ⟨r,I,U,w,_,hw,dat,tests⟩ := cert
  have test (t : ℕ) (ht : t ∈ [maskA,maskB]) : selected t f = 1 := by
    obtain ⟨z,hz,sq⟩ := tests t ht
    have e := SignParam.general p r t 48 (fun i => L.getD i 1) I U w z 1 prime hw hz dat
      (by rw [mul_one]; exact sq)
    rw [jacobiSym.one_left, one_pow] at e
    exact e
  refine ⟨?_,test _ (by simp)⟩
  have e := test maskA (by simp)
  change selected (firstMask ^^^ 2^7) f = 1 at e
  rw [addSeven firstMask f (by decide +kernel)] at e
  have s : f 3 1 = if p=7 then -1 else 1 := sevenSign prime hp
  rw [s] at e
  split at e <;> rename_i h
  · rw [if_pos h]
    rw [mul_neg_one, neg_eq_iff_eq_neg] at e
    exact e
  · rw [if_neg h]
    rw [mul_one] at e
    exact e

end OMA.Exc

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1.H3 := by
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1.H3
  intro v u h data F n m gap eq p prime lc X Y L t ht
  by_cases pe : p=2
  · subst p
    exact OMA.dyad n m gap eq lc t ht
  simp only [h, if_neg pe]
  by_cases lo : p ≤ 5
  · have low : p=3 ∨ p=5 := by
      have two := prime.two_le
      have four : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ prime)
      omega
    have hit : ∃ i<48, p ∣ L.getD i 1 := by
      rcases low with rfl|rfl
      · exact ⟨1,by decide,dvd_refl 3⟩
      · exact ⟨2,by decide,dvd_refl 5⟩
    obtain ⟨r,I,U,w,_,small,inv,dat,tests⟩ := OMA.smallGeom n m gap eq p prime pe lo (lc lo) hit
    obtain ⟨z,iv,sq⟩ := tests t ht
    let k := if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
      t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0
    have c := SignParam.general p r t.1 48 (fun i => L.getD i 1) I U w z ((2:ℤ)^k) prime inv iv dat sq
    rw [small lo,pow_one,SignParam.smallJacobi p k low] at c
    rw [if_neg (show p ≠ 7 by omega)]
    exact c
  have : Fact p.Prime := ⟨prime⟩
  have gg : X+7≤Y := by unfold X Y; omega
  have lim := OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1.limit (n:=n) (m:=m) eq
  have le : Y+4≤2*X := by unfold X Y; omega
  have hp : 5 < p := by omega
  have hh := OMA.Exc.highSigns prime hp (OMA.Exc.solve hp gg le eq)
  rw [if_neg (show p ≠ 3 by omega),if_neg (show p ≠ 5 by omega)]
  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · have a := hh.1
    by_cases hp7 : p=7
    · rw [if_pos hp7] at a ⊢
      exact a
    · rw [if_neg hp7] at a ⊢
      exact a
  · simp only [ite_self,pow_zero]
    exact hh.2
