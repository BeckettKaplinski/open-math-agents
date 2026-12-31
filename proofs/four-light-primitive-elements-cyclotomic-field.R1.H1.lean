import OMAReductions.R_four_light_primitive_elements_cyclotomic_field_R1

-- Credit: @Qwert-ly

namespace OMA.P_four_light_primitive_elements_cyclotomic_field_R1_H1

def powModGo (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, e, base, acc =>
      if e = 0 then acc
      else
        let acc' := if e % 2 = 1 then (acc * base) % p else acc
        let base' := (base * base) % p
        powModGo p fuel (e / 2) base' acc'

def powMod (a p n : Nat) : Nat :=
  powModGo p 300 n (a % p) (1 % p)

private theorem powModGo_spec (p : Nat) :
    ∀ (fuel e base acc : Nat), e < 2 ^ fuel →
      (powModGo p fuel e base acc : ZMod p) =
        (base : ZMod p) ^ e * (acc : ZMod p)
  | 0, e, base, acc, h => by
      have he : e = 0 := Nat.lt_one_iff.mp h
      subst he
      simp [powModGo]
  | fuel + 1, e, base, acc, h => by
      by_cases he : e = 0
      · subst he
        simp [powModGo]
      · have hb : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          rw [this] at h
          omega
        by_cases hodd : e % 2 = 1
        · have hrec := powModGo_spec p fuel (e / 2)
            ((base * base) % p) ((acc * base) % p) hb
          simp only [powModGo, if_neg he, hodd, if_true]
          rw [hrec]
          simp only [ZMod.natCast_mod, Nat.cast_mul]
          rw [mul_pow, ← pow_add]
          have hpow : (base : ZMod p) ^ e =
              (base : ZMod p) ^ (e / 2 + e / 2) * (base : ZMod p) := by
            calc
              (base : ZMod p) ^ e = (base : ZMod p) ^ (e / 2 + e / 2 + 1) := by
                congr 1; omega
              _ = (base : ZMod p) ^ (e / 2 + e / 2) * (base : ZMod p) := by
                rw [pow_succ]
          rw [hpow]
          ring
        · have hrec := powModGo_spec p fuel (e / 2)
            ((base * base) % p) acc hb
          simp only [powModGo, if_neg he, hodd, if_false]
          rw [hrec]
          simp only [ZMod.natCast_mod, Nat.cast_mul]
          rw [mul_pow]
          have hpow : (base : ZMod p) ^ e =
              (base : ZMod p) ^ (e / 2) * (base : ZMod p) ^ (e / 2) := by
            calc
              (base : ZMod p) ^ e = (base : ZMod p) ^ (e / 2 + e / 2) := by
                congr 1; omega
              _ = (base : ZMod p) ^ (e / 2) * (base : ZMod p) ^ (e / 2) := by
                rw [pow_add]
          rw [hpow]

private theorem powMod_spec (a p n : Nat) (h : n < 2 ^ 300) :
    (powMod a p n : ZMod p) = (a : ZMod p) ^ n := by
  unfold powMod
  have hrec := powModGo_spec p 300 n (a % p) (1 % p) h
  rw [hrec]
  simp [ZMod.natCast_mod]

private theorem pow_eq_one_of_mod {a p n : Nat} (hn : n < 2 ^ 300)
    (h : powMod a p n % p = 1 % p) : (a : ZMod p) ^ n = 1 := by
  rw [← powMod_spec a p n hn, ← Nat.cast_one (R := ZMod p)]
  rw [ZMod.natCast_eq_natCast_iff']
  exact h

private theorem pow_ne_one_of_mod {a p n : Nat} (hn : n < 2 ^ 300)
    (h : powMod a p n % p ≠ 1 % p) : (a : ZMod p) ^ n ≠ 1 := by
  rw [← powMod_spec a p n hn]
  intro h1
  apply h
  have h2 : ((powMod a p n : Nat) : ZMod p) = ((1 : Nat) : ZMod p) := by
    simpa using h1
  exact (ZMod.natCast_eq_natCast_iff' (powMod a p n) 1 p).mp h2

def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (r, e) :: t => r ^ e * prodPow t

private theorem mem_of_dvd_prodPow {q : Nat} (hq : q.Prime) :
    ∀ (L : List (Nat × Nat)), q ∣ prodPow L → ∃ re ∈ L, q ∣ re.1
  | [], h => by
      simp [prodPow] at h
      exact False.elim (hq.ne_one h)
  | (r, e) :: t, h => by
      rw [prodPow] at h
      rcases hq.dvd_mul.mp h with h1 | h2
      · refine ⟨(r, e), by simp, ?_⟩
        cases e with
        | zero => simp at h1; exact False.elim (hq.ne_one h1)
        | succ e => exact hq.dvd_of_dvd_pow h1
      · obtain ⟨re, hre, hdiv⟩ := mem_of_dvd_prodPow hq t h2
        exact ⟨re, by simp [hre], hdiv⟩

def smallPrimeGo (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d =>
      if n < 2 then false
      else if d * d > n then true
      else if n % d == 0 then false
      else smallPrimeGo n fuel (d + 1)

def isSmallPrime (n : Nat) : Bool := smallPrimeGo n 200 2

private theorem smallPrimeGo_spec (n : Nat) :
    ∀ (fuel d : Nat), 2 ≤ d →
      (∀ m, 2 ≤ m → m < d → n % m ≠ 0) →
      smallPrimeGo n fuel d = true → n.Prime := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hd hinv h
      simp [smallPrimeGo] at h
  | succ fuel ih =>
      intro d hd hinv h
      by_cases hn2 : n < 2
      · simp [smallPrimeGo, hn2] at h
      · by_cases hsq : d * d > n
        · simp [smallPrimeGo, hn2, hsq] at h
          by_contra hnp
          have hpos : 0 < n := by omega
          have hs := Nat.minFac_sq_le_self hpos hnp
          rw [sq] at hs
          have hminprime := Nat.minFac_prime (by omega : n ≠ 1)
          have hmin2 : 2 ≤ n.minFac := hminprime.two_le
          have hmindvd := Nat.minFac_dvd n
          have hminlt : n.minFac < d := by
            by_contra hge
            have hle : d ≤ n.minFac := by omega
            have hmul : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul hle hle
            omega
          exact hinv n.minFac hmin2 hminlt (Nat.mod_eq_zero_of_dvd hmindvd)
        · by_cases hmod : n % d = 0
          · simp [smallPrimeGo, hn2, hsq, hmod] at h
          · have hbne : (n % d == 0) = false := by simp [hmod]
            simp [smallPrimeGo, hn2, hsq, hbne] at h
            apply ih (d + 1) (by omega)
            · intro m hm2 hmlt
              by_cases hmd : m < d
              · exact hinv m hm2 hmd
              · have hmeq : m = d := by omega
                subst m
                exact hmod
            · exact h

private theorem smallPrimeGo_complete (n : Nat) (hn : n ≤ 10000) (hp : n.Prime) :
    ∀ (fuel d : Nat), 2 ≤ d → d ≤ 100 → 101 - d ≤ fuel →
      smallPrimeGo n fuel d = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hd hd100 hf
      omega
  | succ fuel ih =>
      intro d hd hd100 hf
      have hn2 : ¬ n < 2 := by have := hp.two_le; omega
      by_cases hsq : d * d > n
      · simp [smallPrimeGo, hn2, hsq]
      · have hnlt : n < 10000 := by
          have ht := hp.two_le
          by_contra hge
          have heq : n = 10000 := by omega
          subst n
          have hdvd : (2 : Nat) ∣ 10000 := ⟨5000, by norm_num⟩
          exact ((Nat.prime_def_lt'.mp hp).2 2 (by decide) (by decide)) hdvd
        have hdle : d < 100 := by nlinarith
        have hdn : d < n := by
          have hle : d * d ≤ n := by omega
          have hdle2 : d ≤ n := by nlinarith
          by_contra hge
          have hnd : n ≤ d := by omega
          have : n * n ≤ d * d := Nat.mul_le_mul hnd hnd
          nlinarith [hp.two_le]
        have hmodnz : n % d ≠ 0 := by
          intro hmod
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
          exact ((Nat.prime_def_lt'.mp hp).2 d hd hdn) hdvd
        have hbne : (n % d == 0) = false := by simp [hmodnz]
        simp [smallPrimeGo, hn2, hsq, hbne]
        apply ih (d + 1) (by omega) (by omega)
        omega

theorem isSmallPrime_spec (n : Nat) (_hn : n ≤ 10000) (h : isSmallPrime n = true) :
    n.Prime := by
  unfold isSmallPrime at h
  exact smallPrimeGo_spec n 200 2 (by omega) (fun m hm2 hm2d => by omega) h

theorem isSmallPrime_complete {n : Nat} (hp : n.Prime) (hn : n ≤ 10000) :
    isSmallPrime n = true := by
  unfold isSmallPrime
  exact smallPrimeGo_complete n hn hp 200 2 (by omega) (by omega) (by omega)

def certified (known : List Nat) (r : Nat) : Bool :=
  (decide (r ≤ 10000) && isSmallPrime r) || known.contains r

private theorem certified_prime {known : List Nat} (hk : ∀ r ∈ known, r.Prime)
    {r : Nat} (h : certified known r = true) : r.Prime := by
  rcases Bool.or_eq_true_iff.mp h with hs | hm
  · obtain ⟨hle, ht⟩ := Bool.and_eq_true_iff.mp hs
    exact isSmallPrime_spec r (of_decide_eq_true hle) ht
  · exact hk r (by simpa using hm)

private theorem factor_mem {known : List Nat} {L : List (Nat × Nat)} (hk : ∀ r ∈ known, r.Prime)
    {test : Nat → Bool} (hall : L.all (fun re => certified known re.1 && test re.1) = true)
    {q : Nat} (hq : q.Prime) (hd : q ∣ prodPow L) : test q = true := by
  obtain ⟨re, hre, hqr⟩ := mem_of_dvd_prodPow hq L hd
  obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall re hre)
  have he := (Nat.prime_dvd_prime_iff_eq hq (certified_prime hk hc)).mp hqr
  exact he.symm ▸ ht

def checkPrattEntry (known : List Nat) (q a : Nat) (facs : List (Nat × Nat)) : Bool :=
  decide (1 < q) && decide (q < 2 ^ 300) &&
    (q - 1 == prodPow facs) && (powMod a q (q - 1) % q == 1) &&
    facs.all (fun re => certified known re.1 && powMod a q ((q - 1) / re.1) % q != 1)

theorem checkPrattEntry_prime {known : List Nat} (hk : ∀ r ∈ known, r.Prime)
    {q a : Nat} {facs : List (Nat × Nat)} (h : checkPrattEntry known q a facs = true) :
    q.Prime := by
  unfold checkPrattEntry at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, he⟩, ha⟩, hall⟩ := h
  apply lucas_primality q (a : ZMod q)
  · exact pow_eq_one_of_mod (by omega) (ha.trans (Nat.mod_eq_of_lt hlo).symm)
  · intro r hr hd
    rw [he] at hd
    have ht := factor_mem (test := fun r => powMod a q ((q - 1) / r) % q != 1)
      hk hall hr hd
    apply pow_ne_one_of_mod ((Nat.div_le_self (q - 1) r).trans_lt (by omega))
    rw [Nat.mod_eq_of_lt hlo]
    exact bne_iff_ne.mp ht

def checkPrattTable (known : List Nat) : List (Nat × Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (q, a, facs) :: rest =>
      checkPrattEntry known q a facs && checkPrattTable (q :: known) rest

theorem pratt_step {known : List Nat} (hk : ∀ r ∈ known, r.Prime)
    {chunk : List (Nat × Nat × List (Nat × Nat))} (h : checkPrattTable known chunk = true) :
    ∀ r ∈ (chunk.map Prod.fst).reverse ++ known, r.Prime := by
  induction chunk generalizing known with
  | nil => simpa using hk
  | cons entry rest ih =>
    obtain ⟨q, a, facs⟩ := entry
    rw [checkPrattTable, Bool.and_eq_true_iff] at h
    have hq := checkPrattEntry_prime hk h.1
    have hk' : ∀ r ∈ q :: known, r.Prime := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hm
      · exact hq
      · exact hk r hm
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using ih (known := q :: known) hk' h.2

def B : Nat := 4294967296

-- Cyclic shift of base-B digits modulo p (both directions via pow).
def rot (p : Nat) (U a : Nat) : Nat :=
  if a = 0 then U
  else
    let hi := B ^ (p - a)
    (U % hi) * (B ^ a) + U / hi

-- Multiply by a four-term sparse polynomial at shifts (0, s, 2s, cs) mod p.
def mulSparse (p c : Nat) (U s : Nat) : Nat :=
  U + rot p U s + rot p U ((2 * s) % p) + rot p U ((c * s) % p)

-- All-ones polynomial 1 + B + ... + B^(p-1).
def PM (p : Nat) : Nat := (B ^ p - 1) / (B - 1)

theorem PM_eq (p : Nat) : PM p = ∑ i ∈ Finset.range p, B ^ i :=
  (Nat.geomSum_eq (by decide : 2 ≤ B) p).symm

-- Reduce each base-B digit modulo 2 in one bitwise mask.
def mod2 (p : Nat) (U : Nat) : Nat := U &&& PM p

-- Compute alpha^E in K_p, reducing mod 2 every 15 sparse multiplications.
def alphaPowGo (p c : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, U => mod2 p U
  | fuel + 1, e, s, cnt, U =>
      if e = 0 then mod2 p U
      else if e % 2 = 1 then
        let U1 := mulSparse p c U s
        let cnt1 := cnt + 1
        if cnt1 = 15 then
          alphaPowGo p c fuel (e / 2) ((2 * s) % p) 0 (mod2 p U1)
        else
          alphaPowGo p c fuel (e / 2) ((2 * s) % p) cnt1 U1
      else
        alphaPowGo p c fuel (e / 2) ((2 * s) % p) cnt U

def alphaPow (p c : Nat) (E : Nat) : Nat := alphaPowGo p c 283 E 1 0 1

-- Reverse k base-B digits of u; requires powB = B^(k-1).
def revGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, u, powB, acc =>
      let d := u % B
      revGo k (u / B) (powB / B) (acc + d * powB)

-- Conjugation zeta^i |-> zeta^(-i): reverse digits 1..p-1, keep digit 0.
def conj (p : Nat) (U : Nat) : Nat :=
  let d0 := U % B
  let V := U / B
  let Vrev := revGo (p - 1) V (B ^ (p - 2)) 0
  d0 + Vrev * B

def isOne (p : Nat) (U : Nat) : Bool := (U == 1) || (U == PM p - 1)

def eqCK (p : Nat) (U V : Nat) : Bool := (U == V) || (U + V == PM p)

-- Norm u * conj(u) in K_p, cyclically folded and reduced mod 2.
def norm (p : Nat) (U : Nat) : Nat :=
  let V := conj p U
  let P := U * V
  let BP := B ^ p
  mod2 p ((P % BP) + (P / BP))

def checkPrimeCase (knownPrimes : List Nat) (p c : Nat)
    (fMinus fPlus : List (Nat × Nat)) : Bool :=
  let m := (p - 1) / 2
  decide (11 ≤ p) && decide (p ≤ 563) && decide (3 ≤ c) && decide (c < p) &&
    (2 ^ m - 1 == prodPow fMinus) && (2 ^ m + 1 == prodPow fPlus) &&
    fMinus.all (fun re => certified knownPrimes re.1 &&
      !(isOne p (norm p (alphaPow p c ((2 ^ m - 1) / re.1))))) &&
    fPlus.all (fun re => certified knownPrimes re.1 &&
      (let u := alphaPow p c ((2 ^ m + 1) / re.1)
       !(eqCK p u (conj p u))))

noncomputable section

open Finset

abbrev K (p : Nat) := AdjoinRoot (Polynomial.cyclotomic p (ZMod 2))

def ζ (p : Nat) : K p := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))

variable {p c n m i a s U V M N : Nat}

theorem zeta_sum (hp : p.Prime) : ∑ i ∈ range p, ζ p ^ i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let F := Polynomial.cyclotomic p (ZMod 2)
  have he : (∑ i ∈ range p, (Polynomial.X : Polynomial (ZMod 2)) ^ i) = F :=
    (Polynomial.cyclotomic_prime (ZMod 2) p).symm
  have h := congrArg (AdjoinRoot.mk F) he
  rw [AdjoinRoot.mk_self, map_sum] at h
  simp only [map_pow, AdjoinRoot.mk_X] at h
  exact h

theorem zeta_pow (hp : p.Prime) : ζ p ^ p = 1 := by
  have h := geom_sum_mul (ζ p) p
  rw [zeta_sum hp, zero_mul] at h
  exact sub_eq_zero.mp h.symm

theorem zeta_mod (hp : p.Prime) (a : Nat) : ζ p ^ (a % p) = ζ p ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a p, pow_add, pow_mul, zeta_pow hp, one_pow, one_mul]

private theorem two_zero (p : Nat) : (2 : K p) = 0 := by
  have h2 : (algebraMap (ZMod 2) (K p)) (2 : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  have hm : (algebraMap (ZMod 2) (K p)) (2 : ZMod 2) = (2 : K p) :=
    map_ofNat (algebraMap (ZMod 2) (K p)) 2
  rwa [hm] at h2

private theorem frob_add (x y : K p) (k : Nat) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq, two_zero, zero_mul, zero_mul, add_zero,
      pow_mul, pow_mul]

private theorem frob_sum (S : Finset Nat) (f : Nat → K p) (k : Nat) :
    (∑ i ∈ S, f i) ^ (2 ^ k) = ∑ i ∈ S, (f i) ^ (2 ^ k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, frob_add, ih]

private lemma pow_half_eq_neg_one {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hm_eq : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hm_pos : 0 < (p - 1) / 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsq : ((2 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hm_eq]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf (2 : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd hm_pos hdvd
    omega
  · exact hm1

private theorem zeta_half (hp : p.Prime) (hlo : 11 ≤ p)
    (hord : orderOf (2 : ZMod p) = p - 1) (hi : i < p) :
    (ζ p ^ i) ^ (2 ^ ((p - 1) / 2)) = ζ p ^ ((p - i) % p) := by
  have he : ((i * 2 ^ ((p - 1) / 2) : Nat) : ZMod p) = ((p - i : Nat) : ZMod p) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_half_eq_neg_one hp (by omega) hord,
      mul_neg_one, Nat.cast_sub hi.le, ZMod.natCast_self, zero_sub]
  rw [← pow_mul, ← zeta_mod hp (i * _), (ZMod.natCast_eq_natCast_iff' _ _ _).mp he]

theorem half_mod (hp : p.Prime) (hlo : 11 ≤ p)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    2 ^ ((p - 1) / 2) % p = p - 1 := by
  have he : ((2 ^ ((p - 1) / 2) : Nat) : ZMod p) = ((p - 1 : Nat) : ZMod p) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_half_eq_neg_one hp (by omega) hord,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp he).trans (Nat.mod_eq_of_lt (by omega))

theorem frob_coefficients (hp : p.Prime) (hlo : 11 ≤ p)
    (hord : orderOf (2 : ZMod p) = p - 1) (u : Nat → ZMod 2) :
    (∑ j ∈ range p, u j • ζ p ^ j) ^ (2 ^ ((p - 1) / 2)) =
      u 0 • (1 : K p) + ∑ j ∈ Ico 1 p, u j • ζ p ^ (p - j) := by
  have hf (x : ZMod 2) (y : K p) :
      (x • y) ^ (2 ^ ((p - 1) / 2)) = x • y ^ (2 ^ ((p - 1) / 2)) := by
    have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hbit x with rfl | rfl
    · rw [zero_smul, zero_pow (by positivity : (2 : Nat) ^ ((p - 1) / 2) ≠ 0), zero_smul]
    · rw [one_smul, one_smul]
  rw [frob_sum, ← sum_range_add_sum_Ico _ (show 1 ≤ p by omega), sum_range_one]
  simp only [hf, pow_zero, one_pow]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [zeta_half hp hlo hord (mem_Ico.mp hj).2, zeta_mod hp]

private theorem zeta_inverse (hp : p.Prime) (hlo : 11 ≤ p)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    ζ p * ζ p ^ (2 ^ ((p - 1) / 2)) = 1 := by
  have h := zeta_half hp hlo hord (by omega : 1 < p)
  rw [pow_one, zeta_mod hp] at h
  rw [h, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), zeta_pow hp]

-- The only relation of degree below p is a scalar multiple of the all-ones relation.
open Polynomial in
theorem coeff_unique (hp : p.Prime) (f g : Nat → ZMod 2)
    (h : ∑ i ∈ range p, f i • ζ p ^ i = ∑ i ∈ range p, g i • ζ p ^ i) :
    (∀ i < p, f i = g i) ∨ (∀ i < p, f i ≠ g i) := by
  let F := cyclotomic p (ZMod 2)
  let P : Polynomial (ZMod 2) := ∑ i ∈ range p, C (f i - g i) * X ^ i
  have hz : AdjoinRoot.mk F P = 0 := by
    unfold P
    rw [map_sum]
    have ht (j : Nat) : AdjoinRoot.mk F (C (f j - g j) * X ^ j) =
        f j • ζ p ^ j - g j • ζ p ^ j := by
      rw [map_mul, map_pow]
      exact (Algebra.smul_def (f j - g j) (ζ p ^ j)).symm.trans (sub_smul _ _ _)
    simp only [ht, sum_sub_distrib, h, sub_self]
  have hc (k : Nat) : P.coeff k = if k < p then f k - g k else 0 := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  have hd : P.natDegree ≤ p - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hc, if_neg (by omega)]
  obtain ⟨Q, he⟩ := AdjoinRoot.mk_eq_zero.mp hz
  have hq : Q.natDegree = 0 := by
    by_cases h0 : Q = 0
    · simp [h0]
    have hf : F.natDegree = p - 1 := by
      unfold F
      rw [natDegree_cyclotomic, Nat.totient_prime hp]
    rw [he, natDegree_mul (cyclotomic.monic p (ZMod 2)).ne_zero h0, hf] at hd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hF : F = ∑ j ∈ range p, (X : Polynomial (ZMod 2)) ^ j :=
    cyclotomic_prime (ZMod 2) p
  have hall (j : Nat) (hj : j < p) : f j - g j = Q.coeff 0 := by
    have hh := hc j
    rw [if_pos hj, he, eq_C_of_natDegree_eq_zero hq, coeff_mul_C, hF, finsetSum_coeff] at hh
    simpa only [coeff_X_pow, sum_ite_eq, mem_range, if_pos hj, one_mul] using hh.symm
  by_cases h0 : Q.coeff 0 = 0
  · exact .inl fun j hj => sub_eq_zero.mp ((hall j hj).trans h0)
  · exact .inr fun j hj heq => h0 ((hall j hj).symm.trans (sub_eq_zero.mpr heq))

def digit (U i : Nat) : Nat := (U / B ^ i) % B

def digitBound (p M U : Nat) : Prop := U < B ^ p ∧ ∀ i < p, digit U i ≤ M

def evalKron (p U : Nat) : K p :=
  ∑ i ∈ range p, (digit U i : ZMod 2) • ζ p ^ i

-- Evaluation at the same root with a variable block length.
private def ev (p n U : Nat) : K p :=
  ∑ i ∈ range n, (digit U i : K p) * ζ p ^ i

private theorem eval_ev (p U : Nat) : evalKron p U = ev p p U := by
  simp only [evalKron, ev, Algebra.smul_def, map_natCast]

private theorem bp : 0 < B := by decide

private theorem bpw (n : Nat) : 0 < B ^ n := pow_pos bp n

private theorem digit_low (U : Nat) (hi : i < n) :
    digit (U % B ^ n) i = digit U i := by
  have h (v w : Nat) : digit (v + B ^ n * w) i = digit v i := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n from hi)
    rw [ht, pow_add, pow_succ, mul_assoc, mul_assoc]
    unfold digit
    rw [Nat.add_mul_div_left _ _ (bpw i), Nat.add_mul_mod_self_left]
  exact (h (U % B ^ n) (U / B ^ n)).symm.trans (congrArg (fun v => digit v i)
    (Nat.mod_add_div U (B ^ n)))

private theorem digit_high (U n i : Nat) : digit (U / B ^ n) i = digit U (n + i) := by
  rw [digit, Nat.div_div_eq_div_mul, ← pow_add, digit]

private theorem split_bound (n m M U : Nat) :
    digitBound (n + m) M U ↔
      digitBound n M (U % B ^ n) ∧ digitBound m M (U / B ^ n) := by
  have hlt : U / B ^ n < B ^ m ↔ U < B ^ (n + m) := by
    rw [Nat.div_lt_iff_lt_mul (bpw n), pow_add, mul_comm]
  constructor
  · rintro ⟨hu, hd⟩
    refine ⟨⟨Nat.mod_lt _ (bpw n), fun j hj => ?_⟩, hlt.mpr hu, fun j hj => ?_⟩
    · rw [digit_low U hj]
      exact hd j (by omega)
    · rw [digit_high]
      exact hd _ (by omega)
  · rintro ⟨hl, hh⟩
    refine ⟨hlt.mp hh.1, fun j hj => ?_⟩
    by_cases hjn : j < n
    · rw [← digit_low U hjn]
      exact hl.2 j hjn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hjn)
      rw [← digit_high]
      exact hh.2 k (by omega)

private theorem split_ev (p n m U : Nat) :
    ev p (n + m) U = ev p n (U % B ^ n) + ζ p ^ n * ev p m (U / B ^ n) := by
  unfold ev
  rw [sum_range_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [digit_low U (mem_range.mp hj)]
  · refine sum_congr rfl fun j _ => ?_
    rw [digit_high, pow_add]
    ring

private theorem join_blocks (p : Nat) (hl : digitBound n M U) (hh : digitBound m M V) :
    digitBound (n + m) M (U + B ^ n * V) ∧
    ev p (n + m) (U + B ^ n * V) = ev p n U + ζ p ^ n * ev p m V := by
  rw [split_bound, split_ev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl.1,
    Nat.add_mul_div_left _ _ (bpw n), Nat.div_eq_of_lt hl.1, zero_add]
  exact ⟨⟨hl, hh⟩, rfl⟩

private theorem bound_one (h : U < B) : digitBound 1 M U ↔ U ≤ M := by
  have hd : digit U 0 = U := by rw [digit, pow_zero, Nat.div_one, Nat.mod_eq_of_lt h]
  constructor
  · intro hu
    have h0 := hu.2 0 (by decide)
    rwa [hd] at h0
  · intro hu
    refine ⟨by rwa [pow_one], fun j hj => ?_⟩
    rw [Nat.lt_one_iff.mp hj, hd]
    exact hu

private theorem ev_one (p : Nat) (h : U < B) : ev p 1 U = (U : K p) := by
  simp [ev, digit, Nat.mod_eq_of_lt h]

private theorem bound_head (n M U : Nat) :
    digitBound (n + 1) M U ↔ U % B ≤ M ∧ digitBound n M (U / B) := by
  rw [Nat.add_comm n, split_bound, pow_one, bound_one (Nat.mod_lt U bp)]

private theorem ev_head (p n U : Nat) :
    ev p (n + 1) U = ((U % B : Nat) : K p) + ζ p * ev p n (U / B) := by
  rw [Nat.add_comm n, split_ev, pow_one, pow_one, ev_one p (Nat.mod_lt U bp)]

private theorem bound_zero (n M : Nat) : digitBound n M 0 :=
  ⟨bpw n, fun i _ => by simp [digit]⟩

private theorem ev_zero (p n : Nat) : ev p n 0 = 0 := by simp [ev, digit]

private theorem bound_unit (hn : 0 < n) : digitBound n 1 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [bound_head, Nat.mod_eq_of_lt (by decide : 1 < B),
      Nat.div_eq_of_lt (by decide : 1 < B)]
    exact ⟨le_rfl, bound_zero _ _⟩

private theorem ev_unit (p : Nat) (hn : 0 < n) : ev p n 1 = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ev_head, Nat.mod_eq_of_lt (by decide : 1 < B), Nat.div_eq_of_lt (by decide : 1 < B),
      ev_zero, mul_zero, add_zero, Nat.cast_one]

private theorem digit_tail (U i : Nat) : digit (U / B) i = digit U (i + 1) := by
  simpa only [pow_one, Nat.add_comm 1] using digit_high U 1 i

theorem digit_add (hu : digitBound n M U) (hv : digitBound n N V) (hb : M + N < B) :
    digitBound n (M + N) (U + V) ∧
      ∀ i < n, digit (U + V) i = digit U i + digit V i := by
  induction n generalizing U V with
  | zero =>
    have h1 := hu.1
    have h2 := hv.1
    rw [pow_zero] at h1 h2
    rw [show U = 0 by omega, show V = 0 by omega]
    exact ⟨bound_zero _ _, fun i hi => by omega⟩
  | succ n ih =>
    rw [bound_head] at hu hv
    have hle := Nat.add_le_add hu.1 hv.1
    have hlt := hle.trans_lt hb
    have he : U + V = U % B + V % B + B * (U / B + V / B) := by
      rw [mul_add, add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
    have hm : (U + V) % B = U % B + V % B := by
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hd : (U + V) / B = U / B + V / B := by
      rw [he, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt hlt, zero_add]
    obtain ⟨ht, hi⟩ := ih (U := U / B) (V := V / B) hu.2 hv.2
    rw [bound_head, hm, hd]
    refine ⟨⟨hle, ht⟩, fun j hj => ?_⟩
    cases j with
    | zero => simpa [digit] using hm
    | succ j =>
      rw [← digit_tail, ← digit_tail, ← digit_tail, hd]
      exact hi j (by omega)

private theorem ev_add (p : Nat) (hu : digitBound n M U) (hv : digitBound n N V)
    (hb : M + N < B) :
    digitBound n (M + N) (U + V) ∧ ev p n (U + V) = ev p n U + ev p n V := by
  obtain ⟨hb', he⟩ := digit_add hu hv hb
  refine ⟨hb', ?_⟩
  unfold ev
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [he j (mem_range.mp hj), Nat.cast_add, add_mul]

theorem evalKron_add (hu : digitBound p M U) (hv : digitBound p N V) (hb : M + N < B) :
    digitBound p (M + N) (U + V) ∧ evalKron p (U + V) = evalKron p U + evalKron p V := by
  simp only [eval_ev]
  exact ev_add p hu hv hb

theorem rot_spec (hp : p.Prime) (hu : digitBound p M U) (ha : a < p) :
    digitBound p M (rot p U a) ∧ evalKron p (rot p U a) = ζ p ^ a * evalKron p U := by
  by_cases h0 : a = 0
  · simpa [rot, h0] using hu
  have hlen : p - a + a = p := by omega
  have hs := (split_bound (p - a) a M U).mp (by rwa [hlen])
  have hj := join_blocks p hs.2 hs.1
  rw [show a + (p - a) = p by omega] at hj
  have he := split_ev p (p - a) a U
  rw [hlen] at he
  rw [rot, if_neg h0]
  simp only [eval_ev, mul_comm (U % B ^ (p - a)) (B ^ a),
    add_comm (B ^ a * (U % B ^ (p - a))) (U / B ^ (p - a))]
  refine ⟨hj.1, ?_⟩
  rw [hj.2, he, mul_add, ← mul_assoc, ← pow_add, show a + (p - a) = p by omega,
    zeta_pow hp, one_mul, add_comm]

private def sparse (p c s : Nat) : K p :=
  1 + ζ p ^ (s % p) + ζ p ^ ((2 * s) % p) + ζ p ^ ((c * s) % p)

theorem mulSparse_spec (hp : p.Prime) (hu : digitBound p M U) (hb : 4 * M < B)
    (hs : s < p) (c : Nat) :
    digitBound p (4 * M) (mulSparse p c U s) ∧
    evalKron p (mulSparse p c U s) =
      (1 + ζ p ^ (s % p) + ζ p ^ ((2 * s) % p) + ζ p ^ ((c * s) % p)) * evalKron p U := by
  obtain ⟨h1, e1⟩ := rot_spec hp hu hs
  obtain ⟨h2, e2⟩ := rot_spec hp hu (Nat.mod_lt (2 * s) hp.pos)
  obtain ⟨h3, e3⟩ := rot_spec hp hu (Nat.mod_lt (c * s) hp.pos)
  obtain ⟨ha, ea⟩ := evalKron_add hu h1 (by omega)
  obtain ⟨hb', eb⟩ := evalKron_add ha h2 (by omega)
  obtain ⟨hd, ed⟩ := evalKron_add hb' h3 (by omega)
  rw [show M + M + M + M = 4 * M by omega] at hd
  refine ⟨hd, ?_⟩
  unfold mulSparse
  rw [ed, eb, ea, e1, e2, e3, Nat.mod_eq_of_lt hs]
  ring

private def bits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => (u % B) % 2 + B * bits k (u / B)

private theorem B_eq : B = 2 ^ 32 := by decide

private theorem PM_zero : PM 0 = 0 := by simp [PM]

private theorem PM_succ (p : Nat) : PM (p + 1) = 1 + B * PM p := by
  rw [PM_eq, PM_eq, geom_sum_succ]
  omega

private theorem testBit_one (j : Nat) : (1 : Nat).testBit j = decide (j = 0) := by
  cases j with
  | zero => simp
  | succ j => rw [Nat.testBit_succ]; simp

private theorem mod_sub32 (j : Nat) (h : 32 ≤ j) : (j - 32) % 32 = j % 32 := by
  conv_rhs => rw [show j = 32 * 1 + (j - 32) by omega]
  rw [Nat.mul_add_mod]

private theorem bits_testBit (p U j : Nat) :
    (bits p U).testBit j =
      if j < 32 * p then (U.testBit j && decide (j % 32 = 0)) else false := by
  induction p generalizing U j with
  | zero => simp [bits]
  | succ p ih =>
      rw [bits]
      rw [B_eq]
      have hb : (U % 2 ^ 32) % 2 < 2 ^ 32 := (Nat.mod_lt _ (by decide)).trans (by decide)
      rw [show (U % 2 ^ 32) % 2 + 2 ^ 32 * bits p (U / 2 ^ 32) =
        2 ^ 32 * bits p (U / 2 ^ 32) + (U % 2 ^ 32) % 2 by omega]
      rw [Nat.testBit_two_pow_mul_add (bits p (U / 2 ^ 32)) hb j]
      by_cases hj : j < 32
      · have hlt : j < 32 * (p + 1) := by
          have h32 : 32 * (p + 1) = 32 * p + 32 := by ring
          omega
        rw [if_pos hj, if_pos hlt]
        have hbe : (U % 2 ^ 32) % 2 = U % 2 := by
          have hd : 2 ∣ 2 ^ 32 := by decide
          rw [Nat.mod_mod_of_dvd U hd]
        cases j with
        | zero =>
            simp only [Nat.testBit_zero]
            rw [hbe]
            simp
        | succ j' =>
            have hm : (j' + 1) % 32 ≠ 0 := by omega
            simp [Nat.testBit_succ, hm]
      · have hge : 32 ≤ j := by omega
        have h32 : 32 * (p + 1) = 32 * p + 32 := by ring
        have hiff : j - 32 < 32 * p ↔ j < 32 * (p + 1) := by omega
        have hmod := mod_sub32 j hge
        rw [if_neg hj, ih _ _]
        by_cases hlt2 : j - 32 < 32 * p
        · have hlt3 : j < 32 * (p + 1) := hiff.mp hlt2
          rw [if_pos hlt2, if_pos hlt3, hmod]
          have hdiv : (U / 2 ^ 32).testBit (j - 32) = U.testBit j := by
            have h := Nat.testBit_div_two_pow (x := U) (i := j - 32) (n := 32)
            have hj' : j - 32 + 32 = j := by omega
            rwa [hj'] at h
          rw [hdiv]
        · have hlt3 : ¬ j < 32 * (p + 1) := by
            intro hc; exact hlt2 (hiff.mpr hc)
          rw [if_neg hlt2, if_neg hlt3]

private theorem PM_testBit (p j : Nat) :
    (PM p).testBit j = decide (j < 32 * p ∧ j % 32 = 0) := by
  induction p generalizing j with
  | zero => simp [PM_zero]
  | succ p ih =>
      rw [PM_succ, B_eq]
      have hb : (1 : Nat) < 2 ^ 32 := by decide
      rw [show 1 + 2 ^ 32 * PM p = 2 ^ 32 * PM p + 1 by omega]
      rw [Nat.testBit_two_pow_mul_add (PM p) hb j]
      by_cases hj : j < 32
      · have hlt : j < 32 * (p + 1) := by
          have h32 : 32 * (p + 1) = 32 * p + 32 := by ring
          omega
        rw [if_pos hj, testBit_one j]
        have hmodj : j % 32 = j := Nat.mod_eq_of_lt hj
        by_cases h0 : j = 0
        · subst j; simp [hlt]
        · have hrhs : ¬ (j < 32 * (p + 1) ∧ j % 32 = 0) := by
            intro h; apply h0
            have := h.2; rw [hmodj] at this; exact this
          rw [decide_eq_false h0, decide_eq_false hrhs]
      · have hge : 32 ≤ j := by omega
        have h32 : 32 * (p + 1) = 32 * p + 32 := by ring
        have hiff : j - 32 < 32 * p ↔ j < 32 * (p + 1) := by omega
        have hmod := mod_sub32 j hge
        rw [if_neg hj, ih (j - 32), hmod]
        by_cases h : j - 32 < 32 * p
        · have h' : j < 32 * (p + 1) := hiff.mp h
          by_cases hm : j % 32 = 0
          · rw [decide_eq_true (And.intro h hm), decide_eq_true (And.intro h' hm)]
          · rw [decide_eq_false (fun hc => hm hc.2), decide_eq_false (fun hc => hm hc.2)]
        · have h' : ¬ j < 32 * (p + 1) := by
            intro hc; exact h (hiff.mpr hc)
          by_cases hm : j % 32 = 0
          · rw [decide_eq_false (fun hc => h hc.1), decide_eq_false (fun hc => h' hc.1)]
          · rw [decide_eq_false (fun hc => h hc.1), decide_eq_false (fun hc => h' hc.1)]

private theorem bits_eq_land (p U : Nat) : bits p U = U &&& PM p := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, bits_testBit, PM_testBit]
  by_cases h1 : j < 32 * p <;> by_cases h2 : j % 32 = 0 <;> simp [h1, h2]

private theorem cast_bit (p d : Nat) : ((d % 2 : Nat) : K p) = d := by
  have h := congrArg (algebraMap (ZMod 2) (K p)) (ZMod.natCast_mod d 2)
  simpa only [map_natCast] using h

private theorem bits_spec (p n U : Nat) :
    digitBound n 1 (bits n U) ∧ ev p n (bits n U) = ev p n U := by
  induction n generalizing U with
  | zero => exact ⟨bound_zero _ _, by simp [ev]⟩
  | succ n ih =>
    have hb : U % B % 2 < B := (Nat.mod_lt _ (by decide : 0 < 2)).trans (by decide)
    have hl : digitBound 1 1 (U % B % 2) :=
      (bound_one hb).mpr (by omega)
    obtain ⟨ht, he⟩ := ih (U / B)
    have hj := join_blocks p hl ht
    rw [Nat.add_comm 1 n, pow_one, pow_one, ev_one p hb, cast_bit, he] at hj
    rw [bits, ev_head p n U]
    exact hj

theorem mod2_spec (_hu : U < B ^ p) :
    digitBound p 1 (mod2 p U) ∧ evalKron p (mod2 p U) = evalKron p U := by
  rw [mod2, ← bits_eq_land p U]
  simpa only [eval_ev] using bits_spec p p U

private theorem sparse_sq (hp : p.Prime) (c s : Nat) :
    sparse p c ((2 * s) % p) = sparse p c s ^ 2 := by
  have ha (x y : K p) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := frob_add x y 1
  have ht (d : Nat) : ζ p ^ (d * ((2 * s) % p)) = (ζ p ^ (d * s)) ^ 2 := by
    rw [mul_comm d, pow_mul, zeta_mod hp, ← pow_mul, ← pow_mul]
    congr 1
    ring
  unfold sparse
  simp only [ha, one_pow, zeta_mod hp]
  rw [ht, ht, show ζ p ^ (2 * s) = (ζ p ^ s) ^ 2 by rw [← pow_mul, mul_comm]]

private theorem sparse_initial (hp : p.Prime) (hc : 3 ≤ c) :
    sparse p c 1 = ∑ j ∈ ({0, 1, 2, c} : Finset Nat), ζ p ^ j := by
  have h0 : 0 ∉ ({1, 2, c} : Finset Nat) := by simp; omega
  have h1 : 1 ∉ ({2, c} : Finset Nat) := by simp; omega
  have h2 : 2 ∉ ({c} : Finset Nat) := by simp; omega
  rw [sum_insert h0, sum_insert h1, sum_insert h2, sum_singleton, pow_zero]
  simp only [sparse, zeta_mod hp, mul_one, add_assoc]

theorem four_frob (hp : p.Prime) (hc : 3 ≤ c) (k : Nat) :
    (∑ j ∈ ({0, 1, 2, c} : Finset Nat), ζ p ^ j) ^ (2 ^ k) =
      1 + ζ p ^ (2 ^ k % p) + ζ p ^ ((2 * 2 ^ k) % p) + ζ p ^ ((c * 2 ^ k) % p) := by
  rw [← sparse_initial hp hc]
  simp only [sparse, frob_add, zeta_mod hp, mul_one, one_pow, ← pow_mul, one_mul]

private theorem step_pow (x : K p) (e : Nat) :
    (x ^ 2) ^ (e / 2) * (if e % 2 = 1 then x else 1) = x ^ e := by
  rw [← pow_mul]
  split
  · rw [← pow_succ, show 2 * (e / 2) + 1 = e by omega]
  · rw [mul_one, show 2 * (e / 2) = e by omega]

private theorem alphaPowGo_spec (hp : p.Prime) (c fuel e s cnt U : Nat)
    (he : e < 2 ^ fuel) (hs : s < p) (hc : cnt ≤ 14) (hu : digitBound p (4 ^ cnt) U) :
    digitBound p 1 (alphaPowGo p c fuel e s cnt U) ∧
    evalKron p (alphaPowGo p c fuel e s cnt U) =
      sparse p c s ^ e * evalKron p U := by
  induction fuel generalizing e s cnt U with
  | zero =>
    have h0 : e = 0 := Nat.lt_one_iff.mp he
    rw [alphaPowGo, h0, pow_zero, one_mul]
    exact mod2_spec hu.1
  | succ fuel ih =>
    rw [alphaPowGo]
    by_cases h0 : e = 0
    · rw [if_pos h0, h0, pow_zero, one_mul]
      exact mod2_spec hu.1
    rw [if_neg h0]
    have he' : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    have hs' := Nat.mod_lt (2 * s) hp.pos
    have hstep := step_pow (sparse p c s) e
    rw [← sparse_sq hp] at hstep
    by_cases ho : e % 2 = 1
    · rw [if_pos ho] at hstep
      simp only [if_pos ho]
      rw [← hstep, mul_assoc]
      have hb : 4 * 4 ^ cnt < B := by
        rw [← pow_succ']
        exact (Nat.pow_le_pow_right (by decide : 0 < 4) (show cnt + 1 ≤ 15 by omega)).trans_lt
          (by decide)
      obtain ⟨hm, hem⟩ := mulSparse_spec hp hu hb hs c
      change evalKron p (mulSparse p c U s) = sparse p c s * evalKron p U at hem
      rw [← hem]
      by_cases hh : cnt + 1 = 15
      · rw [if_pos hh]
        obtain ⟨hr, her⟩ := mod2_spec hm.1
        rw [← her]
        exact ih _ _ 0 _ he' hs' (by decide) hr
      · rw [if_neg hh]
        rw [← pow_succ'] at hm
        exact ih _ _ (cnt + 1) _ he' hs' (by omega) hm
    · rw [if_neg ho, mul_one] at hstep
      rw [if_neg ho, ← hstep]
      exact ih _ _ cnt _ he' hs' hc hu

theorem alphaPow_spec (hp : p.Prime) {E : Nat} (he : E < 2 ^ 283)
    (hlo : 11 ≤ p) (_hhi : p ≤ 563) (hc : 3 ≤ c) (_hcp : c < p) :
    digitBound p 1 (alphaPow p c E) ∧
    evalKron p (alphaPow p c E) = (∑ j ∈ ({0, 1, 2, c} : Finset Nat), ζ p ^ j) ^ E := by
  have h := alphaPowGo_spec hp c 283 E 1 0 1 he (by omega) (by decide) (bound_unit hp.pos)
  rw [sparse_initial hp hc, eval_ev p 1, ev_unit p hp.pos, mul_one] at h
  exact h

-- The accumulator in revGo adds the reversed block in decreasing place order.
private def revBlock : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => revBlock k (u / B) + B ^ k * (u % B)

private theorem revGo_eq (k u w acc : Nat) (hw : 0 < k → w = B ^ (k - 1)) :
    revGo k u w acc = acc + revBlock k u := by
  induction k generalizing u w acc with
  | zero => simp [revGo, revBlock]
  | succ k ih =>
    have hw' : w = B ^ k := hw (Nat.succ_pos k)
    have hd : 0 < k → w / B = B ^ (k - 1) := by
      intro hk
      rw [hw', show B ^ k = B ^ (k - 1) * B by
        rw [← pow_succ, Nat.sub_add_cancel hk], Nat.mul_div_cancel _ bp]
    simp only [revGo]
    rw [ih _ _ _ hd, revBlock, hw']
    ring

private theorem bit_fixed (p d t : Nat) (hd : d ≤ 1) (ht : 0 < t) :
    (d : K p) ^ t = d := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · rw [Nat.cast_zero, zero_pow ht.ne']
  · rw [Nat.cast_one, one_pow]

private theorem revBlock_spec {k : Nat} (hz : ζ p * ζ p ^ (2 ^ m) = 1)
    (hu : digitBound k 1 U) :
    digitBound k 1 (revBlock k U) ∧
    ζ p * ev p k (revBlock k U) = ζ p ^ k * (ev p k U) ^ (2 ^ m) := by
  have ht : 0 < (2 : Nat) ^ m := by positivity
  induction k generalizing U with
  | zero =>
    refine ⟨bound_zero _ _, ?_⟩
    simp [ev, zero_pow ht.ne']
  | succ k ih =>
    rw [bound_head] at hu
    obtain ⟨hr, he⟩ := ih (U := U / B) hu.2
    have hd := Nat.mod_lt U bp
    have hb : digitBound 1 1 (U % B) := (bound_one hd).mpr hu.1
    obtain ⟨hj, hej⟩ := join_blocks p hr hb
    refine ⟨hj, ?_⟩
    rw [revBlock, hej, ev_one p hd, ev_head p k U]
    rw [mul_add, he, frob_add, bit_fixed p _ _ hu.1 ht, mul_pow, pow_succ]
    linear_combination -ζ p ^ k * ev p k (U / B) ^ (2 ^ m) * hz

theorem conj_spec (hp : p.Prime) (hord : orderOf (2 : ZMod p) = p - 1)
    (hu : digitBound p 1 U) (hlo : 11 ≤ p) :
    digitBound p 1 (conj p U) ∧
    evalKron p (conj p U) = evalKron p U ^ (2 ^ ((p - 1) / 2)) := by
  let k := p - 1
  have hk : k + 1 = p := by unfold k; omega
  have hu' : digitBound (k + 1) 1 U := by rwa [hk]
  rw [bound_head] at hu'
  have hz := zeta_inverse hp hlo hord
  obtain ⟨hr, he⟩ := revBlock_spec hz hu'.2
  have hd := Nat.mod_lt U bp
  have hb : digitBound 1 1 (U % B) := (bound_one hd).mpr hu'.1
  obtain ⟨hj, hej⟩ := join_blocks p hb hr
  rw [Nat.add_comm 1 k, hk, pow_one] at hj
  rw [Nat.add_comm 1 k, hk, pow_one, pow_one, ev_one p hd, he] at hej
  have hpow : ζ p ^ k = ζ p ^ (2 ^ ((p - 1) / 2)) := by
    exact (congrArg (fun j : Nat => ζ p ^ j) (half_mod hp hlo hord)).symm.trans
      (zeta_mod hp _)
  have heU := ev_head p k U
  rw [hk] at heU
  have hc : conj p U = U % B + B * revBlock k (U / B) := by
    unfold conj
    dsimp only
    have hw : 0 < p - 1 → B ^ (p - 2) = B ^ (p - 1 - 1) := by
      intro _
      rw [Nat.sub_sub]
    rw [revGo_eq (p - 1) (U / B) (B ^ (p - 2)) 0 hw, zero_add, mul_comm]
  rw [hc, eval_ev, eval_ev, hej, heU, frob_add,
    bit_fixed p _ (2 ^ ((p - 1) / 2)) hu'.1 (by positivity), mul_pow, hpow]
  exact ⟨hj, rfl⟩

-- Multiplying by one more binary digit adds at most one per coefficient.
private theorem pad_block (p m : Nat) (hu : digitBound n M U) :
    digitBound (n + m) M U ∧ ev p (n + m) U = ev p n U := by
  simpa only [mul_zero, add_zero, ev_zero] using join_blocks p hu (bound_zero m M)

private theorem binary_product (p : Nat) (hu : digitBound n 1 U) (hv : digitBound m 1 V)
    (hm : m < B) :
    digitBound (n + m) m (U * V) ∧
    ev p (n + m) (U * V) = ev p n U * ev p m V := by
  induction m generalizing V with
  | zero =>
    have h := hv.1
    rw [pow_zero] at h
    rw [show V = 0 by omega, mul_zero, ev_zero p 0, mul_zero]
    exact ⟨bound_zero _ _, ev_zero _ _⟩
  | succ m ih =>
    rw [bound_head] at hv
    obtain ⟨hb, he⟩ := ih (V := V / B) hv.2 (by omega)
    have hshift := join_blocks p (bound_zero 1 m) hb
    rw [show 1 + (n + m) = n + (m + 1) by omega, pow_one, pow_one, zero_add,
      ev_zero, zero_add, he] at hshift
    have hbit : digitBound (n + (m + 1)) 1 (U * (V % B)) ∧
        ev p (n + (m + 1)) (U * (V % B)) = ev p n U * ((V % B : Nat) : K p) := by
      rcases (show V % B = 0 ∨ V % B = 1 from by have := hv.1; omega) with h | h
      · rw [h, mul_zero, Nat.cast_zero, mul_zero]
        exact ⟨bound_zero _ _, ev_zero _ _⟩
      · rw [h, mul_one, Nat.cast_one, mul_one]
        exact pad_block p _ hu
    obtain ⟨ha, hea⟩ := ev_add p hbit.1 hshift.1 (by omega)
    have hprod : U * (V % B) + B * (U * (V / B)) = U * V := by
      rw [mul_left_comm B U, ← mul_add, Nat.mod_add_div]
    rw [hprod, Nat.add_comm 1 m] at ha
    rw [hprod, hbit.2, hshift.2] at hea
    refine ⟨ha, ?_⟩
    rw [hea, ev_head p m V]
    ring

theorem norm_spec (hp : p.Prime) (hord : orderOf (2 : ZMod p) = p - 1)
    (hu : digitBound p 1 U) (hlo : 11 ≤ p) (hhi : p ≤ 563) :
    digitBound p 1 (norm p U) ∧
    evalKron p (norm p U) = evalKron p U * evalKron p U ^ (2 ^ ((p - 1) / 2)) := by
  have hb : p + p < B := by unfold B; omega
  obtain ⟨hv, hev⟩ := conj_spec hp hord hu hlo
  obtain ⟨hprod, he⟩ := binary_product p hu hv (by omega)
  rw [split_bound] at hprod
  rw [split_ev, zeta_pow hp, one_mul] at he
  obtain ⟨hf, hef⟩ := ev_add p hprod.1 hprod.2 hb
  obtain ⟨hr, her⟩ := mod2_spec hf.1
  refine ⟨hr, her.trans ?_⟩
  rw [eval_ev, hef, he, ← hev, eval_ev, eval_ev]

private theorem expand_digits (h : U < B ^ n) :
    U = ∑ i ∈ range n, digit U i * B ^ i := by
  induction n generalizing U with
  | zero =>
    rw [pow_zero] at h
    rw [range_zero, sum_empty]
    omega
  | succ n ih =>
    have hd : U / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul bp, ← pow_succ]
      exact h
    rw [sum_range_succ']
    have ht : (∑ j ∈ range n, digit U (j + 1) * B ^ (j + 1)) = B * (U / B) := by
      conv_rhs => rw [ih hd, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [digit_tail, pow_succ]
      ring
    rw [ht, pow_zero, mul_one, add_comm]
    simpa only [digit, pow_zero, Nat.div_one] using (Nat.mod_add_div U B).symm

private theorem binary_eq (hp : p.Prime) (hu : digitBound p 1 U) (hv : digitBound p 1 V)
    (he : evalKron p U = evalKron p V) : U = V ∨ U + V = PM p := by
  rcases coeff_unique hp (fun j => (digit U j : ZMod 2))
      (fun j => (digit V j : ZMod 2)) he with ha | ha
  · left
    refine (expand_digits hu.1).trans (Eq.trans ?_ (expand_digits hv.1).symm)
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hd := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (ha j hj')
    rw [Nat.mod_eq_of_lt (show digit U j < 2 from Nat.lt_succ_of_le (hu.2 j hj')),
      Nat.mod_eq_of_lt (show digit V j < 2 from Nat.lt_succ_of_le (hv.2 j hj'))] at hd
    rw [hd]
  · right
    rw [expand_digits hu.1, expand_digits hv.1, ← sum_add_distrib, PM_eq]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hne : digit U j ≠ digit V j :=
      fun h => ha j hj' (congrArg (fun d : Nat => (d : ZMod 2)) h)
    have hu' := hu.2 j hj'
    have hv' := hv.2 j hj'
    rw [← add_mul, show digit U j + digit V j = 1 by omega, one_mul]

theorem eqCK_false_spec (hp : p.Prime) (hu : digitBound p 1 U) (hv : digitBound p 1 V)
    (h : eqCK p U V = false) : evalKron p U ≠ evalKron p V := by
  intro he
  have ht : eqCK p U V = true := by
    simpa only [eqCK, Bool.or_eq_true_iff, beq_iff_eq] using binary_eq hp hu hv he
  rw [ht] at h
  contradiction

theorem isOne_false_spec (hp : p.Prime) (hu : digitBound p 1 U)
    (h : isOne p U = false) : evalKron p U ≠ 1 := by
  intro he
  have ht : evalKron p U = evalKron p 1 := by rw [he, eval_ev, ev_unit p hp.pos]
  have hh : U = 1 ∨ U = PM p - 1 := by
    rcases binary_eq hp hu (bound_unit hp.pos) ht with h1 | h1
    · exact .inl h1
    · exact .inr (by omega)
  have hy : isOne p U = true := by
    simpa only [isOne, Bool.or_eq_true_iff, beq_iff_eq] using hh
  rw [hy] at h
  contradiction

private theorem subset_nonzero (hp : p.Prime) {S : Finset Nat} (hs : S ⊆ range p)
    (hpos : 0 < S.card) (hlt : S.card < p) : (∑ j ∈ S, ζ p ^ j) ≠ 0 := by
  intro hz
  let f : Nat → ZMod 2 := fun j => if j ∈ S then 1 else 0
  have he : ∑ j ∈ range p, f j • ζ p ^ j = ∑ j ∈ range p, (0 : ZMod 2) • ζ p ^ j := by
    simp only [f, ite_smul, one_smul, zero_smul, sum_const_zero]
    rw [← sum_filter, filter_mem_eq_of_subset hs, hz]
  rcases coeff_unique hp f (fun _ => 0) he with ha | ha
  · obtain ⟨j, hj⟩ := card_pos.mp hpos
    have ht := ha j (mem_range.mp (hs hj))
    simp [f, hj] at ht
  · have hsub : range p ⊆ S := by
      intro j hj
      by_contra h
      exact ha j (mem_range.mp hj) (if_neg h)
    have ht := card_le_card hsub
    rw [card_range] at ht
    omega

-- R1 keeps its field construction private. Only cancellation in the reverse
-- implication of the torus criterion needs irreducibility here.
private lemma cyclotomic_prime_irreducible_zmod2 {p : ℕ} (hp : p.Prime) (h2p : 2 < p)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    Irreducible (Polynomial.cyclotomic p (ZMod 2)) := by
  set f : Polynomial (ZMod 2) := Polynomial.cyclotomic p (ZMod 2)
  have hf_monic : f.Monic := Polynomial.cyclotomic.monic p (ZMod 2)
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hf_deg : f.natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg_irr, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne0
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let L := AdjoinRoot g
  let α : L := AdjoinRoot.root g
  have hg_ne0 : g ≠ 0 := hg_irr.ne_zero
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : g.coeff 0 ≠ 0 := by
      intro hcz
      apply hg_ne0
      rw [hgc, hcz, map_zero]
    exact hg_irr.not_isUnit (by rw [hgc]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  let pb := AdjoinRoot.powerBasis hg_ne0
  have hdim : pb.dim = g.natDegree := rfl
  let _instFinL : Fintype L := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm.toEquiv
  have hcardL : Fintype.card L = 2 ^ g.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, hdim]
  have hcardU : Fintype.card Lˣ = 2 ^ g.natDegree - 1 := by
    rw [Fintype.card_units, hcardL]
  have haeval_f : Polynomial.aeval α f = 0 := by
    rcases hgf with ⟨q, hfq⟩
    rw [hfq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hαp : α ^ p = 1 := by
    have hdvd : f ∣ (Polynomial.X : Polynomial (ZMod 2)) ^ p - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one p (ZMod 2)
    rcases hdvd with ⟨q, hq⟩
    have h0 : Polynomial.aeval α ((Polynomial.X : Polynomial (ZMod 2)) ^ p - 1) = 0 := by
      rw [hq, map_mul, haeval_f, zero_mul]
    simpa [sub_eq_zero] using h0
  have hα_ne1 : α ≠ 1 := by
    intro h1
    have hfeq : f = ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod 2)) ^ i :=
      Polynomial.cyclotomic_prime (ZMod 2) p
    have h0 : Polynomial.aeval (1 : L) f = 0 := by rwa [← h1]
    rw [hfeq, map_sum] at h0
    have hsum1 : (∑ i ∈ Finset.range p, Polynomial.aeval (1 : L) ((Polynomial.X : Polynomial (ZMod 2)) ^ i)) =
        (p : L) := by
      simp
    rw [hsum1] at h0
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hpz : ((p : ℕ) : ZMod 2) = 1 := by
      rw [← Nat.mod_add_div p 2, hodd]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [h2]
    have hpL : (p : L) = 1 := by
      have := congrArg (algebraMap (ZMod 2) L) hpz
      simpa using this
    rw [hpL] at h0
    exact one_ne_zero h0
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hαp
    exact zero_ne_one hαp
  let u : Lˣ := Units.mk0 α hα_ne0
  have hup : u ^ p = 1 := by
    ext; simpa [u] using hαp
  have hu_ne1 : u ≠ 1 := by
    intro h1
    apply hα_ne1
    simpa [u] using congrArg Units.val h1
  have hord_u : orderOf u = p := by
    have hdvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact hp'
  have hp_dvd_card : p ∣ 2 ^ g.natDegree - 1 := by
    rw [← hord_u, ← hcardU]
    exact orderOf_dvd_card
  have h2pow_mod : (2 : ZMod p) ^ g.natDegree = 1 := by
    have hsub : ((2 ^ g.natDegree - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_card
    have h1le : 1 ≤ 2 ^ g.natDegree := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hsub
    exact hsub
  have hdvd_d : p - 1 ∣ g.natDegree := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h2pow_mod
  have hle_d : p - 1 ≤ g.natDegree := Nat.le_of_dvd hg_deg_pos hdvd_d
  rcases hgf with ⟨q, hfq⟩
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfq; exact hf_ne0 hfq
  have hdeg_sum : f.natDegree = g.natDegree + q.natDegree := by
    rw [hfq, Polynomial.natDegree_mul hg_ne0 hq_ne0]
  have hq_deg0 : q.natDegree = 0 := by omega
  have hqc : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
  have hqc_ne0 : q.coeff 0 ≠ 0 := by
    intro hcz; apply hq_ne0; rw [hqc, hcz, map_zero]
  have hq_unit : IsUnit q := by
    rw [hqc]; exact (isUnit_iff_ne_zero.mpr hqc_ne0).map Polynomial.C
  have hassoc : Associated g f := ⟨hq_unit.unit, by rw [hfq]; rfl⟩
  exact hassoc.irreducible hg_irr

private theorem torus_iff {R : Type*} [CommRing R] [IsDomain R] {x : R}
    (hx : x ≠ 0) (t E : Nat) (ht : 0 < t) :
    (x ^ (t - 1)) ^ E ≠ 1 ↔ x ^ E ≠ (x ^ E) ^ t := by
  have he : (x ^ (t - 1)) ^ E * x ^ E = (x ^ E) ^ t := by
    rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel ht, ← pow_mul, ← pow_mul, mul_comm t E]
  apply not_congr
  constructor
  · intro h
    rw [h, one_mul] at he
    exact he
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero E hx)
    rw [he, one_mul]
    exact h.symm

private theorem flag_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => contradiction

private theorem exponent_bound (hhi : p ≤ 563) :
    2 ^ ((p - 1) / 2) + 1 < (2 : Nat) ^ 283 := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (show (p - 1) / 2 ≤ 281 by omega)
  have hpow : (2 : Nat) ^ 283 = 4 * 2 ^ 281 := by
    rw [show 283 = 281 + 2 by decide, pow_add]
    rw [show (2 : Nat) ^ 2 = 4 by decide, mul_comm]
  have hpos : 0 < (2 : Nat) ^ 281 := by positivity
  rw [hpow]
  omega

theorem checkPrimeCase_sound {knownPrimes : List Nat}
    {fMinus fPlus : List (Nat × Nat)}
    (hp : p.Prime) (hord : orderOf (2 : ZMod p) = p - 1)
    (hknown : ∀ r ∈ knownPrimes, r.Prime)
    (hcheck : checkPrimeCase knownPrimes p c fMinus fPlus = true) :
    ∃ S : Finset ℕ, S ⊆ Finset.range p ∧ S.card = 4 ∧
      let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
      let α := ∑ a ∈ S, ζ ^ a
      let α_conj := ∑ a ∈ S, ζ ^ ((p - a) % p)
      let m := (p - 1) / 2
      (∀ q : ℕ, q.Prime → q ∣ (2 ^ m - 1) → (α * α_conj) ^ ((2 ^ m - 1) / q) ≠ 1) ∧
      (∀ q : ℕ, q.Prime → q ∣ (2 ^ m + 1) → (α ^ (2 ^ m - 1)) ^ ((2 ^ m + 1) / q) ≠ 1) := by
  unfold checkPrimeCase at hcheck
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hc⟩, hcp⟩, hm⟩, hpl⟩, hminus⟩, hplus⟩ := hcheck
  let S : Finset Nat := {0, 1, 2, c}
  have hs : S ⊆ range p := by
    intro j hj
    simp only [S, mem_insert, mem_singleton] at hj
    exact mem_range.mpr (by omega)
  have hcard : S.card = 4 := by
    have h0 : 0 ∉ ({1, 2, c} : Finset Nat) := by simp; omega
    have h1 : 1 ∉ ({2, c} : Finset Nat) := by simp; omega
    have h2 : 2 ∉ ({c} : Finset Nat) := by simp; omega
    unfold S
    rw [card_insert_of_notMem h0, card_insert_of_notMem h1, card_insert_of_notMem h2,
      card_singleton]
  let α := ∑ j ∈ S, ζ p ^ j
  let t : Nat := 2 ^ ((p - 1) / 2)
  have ht : t + 1 < 2 ^ 283 := exponent_bound hhi
  have hconj : (∑ j ∈ S, ζ p ^ ((p - j) % p)) = α ^ t := by
    unfold α t
    rw [frob_sum]
    exact sum_congr rfl fun j hj => (zeta_half hp hlo hord (mem_range.mp (hs hj))).symm
  refine ⟨S, hs, hcard, ?_⟩
  change (∀ q : Nat, q.Prime → q ∣ (t - 1) →
    (α * (∑ j ∈ S, ζ p ^ ((p - j) % p))) ^ ((t - 1) / q) ≠ 1) ∧
    (∀ q : Nat, q.Prime → q ∣ (t + 1) → (α ^ (t - 1)) ^ ((t + 1) / q) ≠ 1)
  rw [hconj]
  constructor
  · intro q hq hd
    let E := (t - 1) / q
    have hE : E < 2 ^ 283 := (Nat.div_le_self (t - 1) q).trans_lt (by omega)
    have hd' : q ∣ prodPow fMinus := by rw [← hm]; exact hd
    have htest : isOne p (norm p (alphaPow p c E)) = false := by
      apply flag_false
      exact factor_mem (test := fun r => !(isOne p (norm p (alphaPow p c ((t - 1) / r)))))
        hknown hminus hq hd'
    obtain ⟨hu, heu⟩ := alphaPow_spec hp hE hlo hhi hc hcp
    obtain ⟨hn, hen⟩ := norm_spec hp hord hu hlo hhi
    have hne := isOne_false_spec hp hn htest
    rw [hen, heu] at hne
    have he : (α * α ^ t) ^ E = α ^ E * (α ^ E) ^ t := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t E]
    rw [he]
    exact hne
  · intro q hq hd
    let E := (t + 1) / q
    have hE : E < 2 ^ 283 := (Nat.div_le_self _ _).trans_lt ht
    have hd' : q ∣ prodPow fPlus := by rw [← hpl]; exact hd
    have htest : eqCK p (alphaPow p c E) (conj p (alphaPow p c E)) = false := by
      apply flag_false
      exact factor_mem (test := fun r => !(eqCK p (alphaPow p c ((t + 1) / r))
        (conj p (alphaPow p c ((t + 1) / r))))) hknown hplus hq hd'
    obtain ⟨hu, heu⟩ := alphaPow_spec hp hE hlo hhi hc hcp
    obtain ⟨hv, hev⟩ := conj_spec hp hord hu hlo
    have hne := eqCK_false_spec hp hu hv htest
    rw [hev, heu] at hne
    have : Fact (Irreducible (Polynomial.cyclotomic p (ZMod 2))) :=
      ⟨cyclotomic_prime_irreducible_zmod2 hp (by omega) hord⟩
    have hα : α ≠ 0 := subset_nonzero hp hs (by omega) (by omega)
    exact (torus_iff hα t E (by unfold t; positivity)).mpr hne

end

def checkElim (admissible : List Nat) : Bool :=
  (List.range 564).all fun p =>
    !(decide (11 ≤ p) && (p % 8 == 3 || p % 8 == 5)) ||
    admissible.contains p || !(isSmallPrime p) ||
    (List.range (p - 1)).any (fun d => decide (0 < d) && powMod 2 p d % p == 1)

theorem admissible_mem_list (admissible : List Nat) (hcheck : checkElim admissible = true) :
    ∀ p : Nat, p.Prime → 11 ≤ p → p ≤ 563 → (p % 8 = 3 ∨ p % 8 = 5) →
      orderOf (2 : ZMod p) = p - 1 → p ∈ admissible := by
  intro p hp hlo hhi hmod hord
  unfold checkElim at hcheck
  have h := List.all_eq_true.mp hcheck p (List.mem_range.mpr (by omega))
  have hm : (p % 8 == 3 || p % 8 == 5) = true := by
    simpa only [Bool.or_eq_true_iff, beq_iff_eq] using hmod
  rw [decide_eq_true hlo, hm, isSmallPrime_complete hp (by omega)] at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simpa using h
  · obtain ⟨d, hd, htest⟩ := List.any_eq_true.mp h
    have hlt := List.mem_range.mp hd
    obtain ⟨hpos, he⟩ := Bool.and_eq_true_iff.mp htest
    have hdpos := of_decide_eq_true hpos
    have heq : (2 : ZMod p) ^ d = 1 := by
      have hb : d < 2 ^ 300 := by
        have hd564 : d < 564 := by omega
        have h564 : (564 : Nat) < 2 ^ 10 := by decide
        have hpow : (2 : Nat) ^ 10 ≤ 2 ^ 300 := by
          apply Nat.pow_le_pow_right (by decide : 0 < 2)
          decide
        exact lt_of_lt_of_le (lt_trans hd564 h564) hpow
      have ht := pow_eq_one_of_mod (a := 2) (p := p) hb
        ((beq_iff_eq.mp he).trans (Nat.mod_eq_of_lt (show 1 < p by omega)).symm)
      simpa only [Nat.cast_ofNat] using ht
    have hle := Nat.le_of_dvd hdpos (orderOf_dvd_of_pow_eq_one heq)
    omega

theorem prove_H1
    (knownPrimes : List Nat)
    (hknown : ∀ r ∈ knownPrimes, r.Prime)
    (cases : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)))
    (hcases : ∀ entry ∈ cases,
      checkPrimeCase knownPrimes entry.1 entry.2.1 entry.2.2.1 entry.2.2.2 = true)
    (helim : checkElim (cases.map Prod.fst) = true) :
    OMA.R_four_light_primitive_elements_cyclotomic_field_R1.H1 := by
  intro p hp hlo hhi hmod hord
  have hm := admissible_mem_list _ helim p hp hlo hhi hmod hord
  obtain ⟨⟨q, c, fm, fp⟩, hentry, he⟩ := List.mem_map.mp hm
  change q = p at he
  subst q
  exact checkPrimeCase_sound hp hord hknown (hcases (p, c, fm, fp) hentry)

end OMA.P_four_light_primitive_elements_cyclotomic_field_R1_H1

namespace OMA.P_four_light_primitive_elements_cyclotomic_field_R1_H1

-- 462 Pratt certificates in 12 chunks, ascending order
private def prattChunk1 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (10357, 2, [(2, 2), (3, 1), (863, 1)]),
    (10529, 3, [(2, 5), (7, 1), (47, 1)]),
    (10607, 5, [(2, 1), (5303, 1)]),
    (11177, 3, [(2, 3), (11, 1), (127, 1)]),
    (11329, 7, [(2, 6), (3, 1), (59, 1)]),
    (11447, 5, [(2, 1), (59, 1), (97, 1)]),
    (11719, 6, [(2, 1), (3, 3), (7, 1), (31, 1)]),
    (12377, 6, [(2, 3), (7, 1), (13, 1), (17, 1)]),
    (12391, 26, [(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]),
    (12503, 5, [(2, 1), (7, 1), (19, 1), (47, 1)]),
    (12697, 7, [(2, 3), (3, 1), (23, 2)]),
    (12959, 7, [(2, 1), (11, 1), (19, 1), (31, 1)]),
    (13183, 3, [(2, 1), (3, 1), (13, 3)]),
    (13367, 5, [(2, 1), (41, 1), (163, 1)]),
    (14449, 22, [(2, 4), (3, 1), (7, 1), (43, 1)]),
    (14831, 11, [(2, 1), (5, 1), (1483, 1)]),
    (14951, 19, [(2, 1), (5, 2), (13, 1), (23, 1)]),
    (15121, 11, [(2, 4), (3, 3), (5, 1), (7, 1)]),
    (15161, 3, [(2, 3), (5, 1), (379, 1)]),
    (15383, 5, [(2, 1), (7691, 1)]),
    (15727, 3, [(2, 1), (3, 1), (2621, 1)]),
    (16301, 2, [(2, 2), (5, 2), (163, 1)]),
    (17467, 3, [(2, 1), (3, 1), (41, 1), (71, 1)]),
    (18401, 3, [(2, 5), (5, 2), (23, 1)]),
    (18797, 3, [(2, 2), (37, 1), (127, 1)]),
    (19273, 5, [(2, 3), (3, 1), (11, 1), (73, 1)]),
    (20261, 2, [(2, 2), (5, 1), (1013, 1)]),
    (20857, 10, [(2, 3), (3, 1), (11, 1), (79, 1)]),
    (22247, 5, [(2, 1), (7, 2), (227, 1)]),
    (22277, 2, [(2, 2), (5569, 1)]),
    (22541, 3, [(2, 2), (5, 1), (7, 2), (23, 1)]),
    (23279, 7, [(2, 1), (103, 1), (113, 1)]),
    (23311, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]),
    (23593, 5, [(2, 3), (3, 1), (983, 1)]),
    (25391, 7, [(2, 1), (5, 1), (2539, 1)]),
    (25523, 2, [(2, 1), (7, 1), (1823, 1)]),
    (26417, 3, [(2, 4), (13, 1), (127, 1)]),
    (27409, 13, [(2, 4), (3, 1), (571, 1)]),
    (27941, 2, [(2, 2), (5, 1), (11, 1), (127, 1)]),
    (27961, 13, [(2, 3), (3, 1), (5, 1), (233, 1)]),
    (28109, 2, [(2, 2), (7027, 1)]),
    (28571, 2, [(2, 1), (5, 1), (2857, 1)]),
    (29191, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (139, 1)]),
    (29501, 2, [(2, 2), (5, 3), (59, 1)]),
    (29581, 10, [(2, 2), (3, 1), (5, 1), (17, 1), (29, 1)]),
    (30241, 11, [(2, 5), (3, 3), (5, 1), (7, 1)]),
    (30269, 3, [(2, 2), (7, 1), (23, 1), (47, 1)]),
    (30689, 3, [(2, 5), (7, 1), (137, 1)]),
    (30941, 2, [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)]),
    (31541, 3, [(2, 2), (5, 1), (19, 1), (83, 1)]),
    (31751, 11, [(2, 1), (5, 3), (127, 1)]),
    (31817, 3, [(2, 3), (41, 1), (97, 1)]),
    (32587, 2, [(2, 1), (3, 1), (5431, 1)]),
    (32603, 2, [(2, 1), (16301, 1)]),
    (34283, 2, [(2, 1), (61, 1), (281, 1)]),
    (37967, 5, [(2, 1), (41, 1), (463, 1)]),
    (37987, 5, [(2, 1), (3, 1), (13, 1), (487, 1)]),
    (39041, 3, [(2, 7), (5, 1), (61, 1)]),
    (39181, 6, [(2, 2), (3, 1), (5, 1), (653, 1)]),
    (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
    (45317, 2, [(2, 2), (11329, 1)]),
    (46049, 3, [(2, 5), (1439, 1)]),
    (47111, 7, [(2, 1), (5, 1), (7, 1), (673, 1)]),
    (48787, 2, [(2, 1), (3, 1), (47, 1), (173, 1)]),
    (48817, 5, [(2, 4), (3, 3), (113, 1)]),
    (49477, 11, [(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]),
    (49681, 17, [(2, 4), (3, 3), (5, 1), (23, 1)]),
    (50789, 2, [(2, 2), (12697, 1)]),
    (51871, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1)]),
    (52183, 3, [(2, 1), (3, 2), (13, 1), (223, 1)]),
    (52733, 2, [(2, 2), (13183, 1)]),
    (52879, 3, [(2, 1), (3, 1), (7, 1), (1259, 1)]),
    (54001, 11, [(2, 4), (3, 3), (5, 3)]),
    (55511, 11, [(2, 1), (5, 1), (7, 1), (13, 1), (61, 1)]),
    (57149, 2, [(2, 2), (7, 1), (13, 1), (157, 1)]),
    (60889, 21, [(2, 3), (3, 1), (43, 1), (59, 1)]),
    (61379, 2, [(2, 1), (30689, 1)]),
    (61511, 7, [(2, 1), (5, 1), (6151, 1)]),
    (62143, 3, [(2, 1), (3, 1), (10357, 1)]),
    (62501, 2, [(2, 2), (5, 6)]),
    (62869, 2, [(2, 2), (3, 1), (13, 2), (31, 1)]),
    (63199, 3, [(2, 1), (3, 2), (3511, 1)]),
    (65993, 3, [(2, 3), (73, 1), (113, 1)]),
    (68567, 5, [(2, 1), (34283, 1)]),
    (68611, 2, [(2, 1), (3, 1), (5, 1), (2287, 1)]),
    (68777, 3, [(2, 3), (8597, 1)]),
    (69431, 13, [(2, 1), (5, 1), (53, 1), (131, 1)]),
    (71119, 3, [(2, 1), (3, 4), (439, 1)]),
    (72109, 2, [(2, 2), (3, 2), (2003, 1)]),
    (72271, 3, [(2, 1), (3, 2), (5, 1), (11, 1), (73, 1)]),
    (73783, 3, [(2, 1), (3, 2), (4099, 1)]),
    (77093, 2, [(2, 2), (19273, 1)]),
    (80929, 19, [(2, 5), (3, 2), (281, 1)]),
    (83761, 11, [(2, 4), (3, 1), (5, 1), (349, 1)]),
    (86171, 7, [(2, 1), (5, 1), (7, 1), (1231, 1)]),
    (87211, 13, [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)]),
    (87959, 7, [(2, 1), (13, 1), (17, 1), (199, 1)]),
    (91127, 5, [(2, 1), (7, 1), (23, 1), (283, 1)]),
    (91291, 2, [(2, 1), (3, 1), (5, 1), (17, 1), (179, 1)]),
    (92737, 5, [(2, 6), (3, 2), (7, 1), (23, 1)]),
    (101653, 5, [(2, 2), (3, 1), (43, 1), (197, 1)]),
    (102103, 5, [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (17, 1)]),
    (106681, 23, [(2, 3), (3, 1), (5, 1), (7, 1), (127, 1)]),
    (108943, 3, [(2, 1), (3, 1), (67, 1), (271, 1)]),
    (109097, 3, [(2, 3), (13, 1), (1049, 1)]),
    (110491, 2, [(2, 1), (3, 1), (5, 1), (29, 1), (127, 1)]),
    (116131, 2, [(2, 1), (3, 1), (5, 1), (7, 2), (79, 1)]),
    (117191, 7, [(2, 1), (5, 1), (11719, 1)]),
    (119827, 3, [(2, 1), (3, 3), (7, 1), (317, 1)]),
    (121369, 7, [(2, 3), (3, 1), (13, 1), (389, 1)]),
    (122921, 3, [(2, 3), (5, 1), (7, 1), (439, 1)]),
    (123341, 3, [(2, 2), (5, 1), (7, 1), (881, 1)]),
    (123911, 7, [(2, 1), (5, 1), (12391, 1)]),
    (125003, 2, [(2, 1), (62501, 1)]),
    (127681, 13, [(2, 6), (3, 1), (5, 1), (7, 1), (19, 1)]),
    (129401, 3, [(2, 3), (5, 2), (647, 1)]),
    (130241, 3, [(2, 6), (5, 1), (11, 1), (37, 1)]),
    (131071, 3, [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)]),
    (131497, 5, [(2, 3), (3, 1), (5479, 1)]),
    (135433, 5, [(2, 3), (3, 4), (11, 1), (19, 1)]),
    (135607, 3, [(2, 1), (3, 1), (97, 1), (233, 1)]),
    (148471, 3, [(2, 1), (3, 1), (5, 1), (7, 2), (101, 1)]),
    (152041, 11, [(2, 3), (3, 1), (5, 1), (7, 1), (181, 1)]),
    (168643, 2, [(2, 1), (3, 5), (347, 1)]),
    (170047, 5, [(2, 1), (3, 3), (47, 1), (67, 1)]),
    (174281, 3, [(2, 3), (5, 1), (4357, 1)])
  ]

private def prattChunk2 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (174763, 17, [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]),
    (175919, 7, [(2, 1), (87959, 1)]),
    (178481, 3, [(2, 4), (5, 1), (23, 1), (97, 1)]),
    (185243, 2, [(2, 1), (23, 1), (4027, 1)]),
    (195869, 2, [(2, 2), (23, 1), (2129, 1)]),
    (213641, 3, [(2, 3), (5, 1), (7, 2), (109, 1)]),
    (217697, 3, [(2, 5), (6803, 1)]),
    (219881, 3, [(2, 3), (5, 1), (23, 1), (239, 1)]),
    (224771, 6, [(2, 1), (5, 1), (7, 1), (13, 2), (19, 1)]),
    (246241, 11, [(2, 5), (3, 4), (5, 1), (19, 1)]),
    (258803, 2, [(2, 1), (129401, 1)]),
    (260483, 2, [(2, 1), (130241, 1)]),
    (262657, 5, [(2, 9), (3, 3), (19, 1)]),
    (265381, 14, [(2, 2), (3, 1), (5, 1), (4423, 1)]),
    (268501, 6, [(2, 2), (3, 1), (5, 3), (179, 1)]),
    (279073, 10, [(2, 5), (3, 3), (17, 1), (19, 1)]),
    (281651, 6, [(2, 1), (5, 2), (43, 1), (131, 1)]),
    (318919, 6, [(2, 1), (3, 1), (23, 1), (2311, 1)]),
    (346399, 3, [(2, 1), (3, 1), (13, 1), (4441, 1)]),
    (348031, 3, [(2, 1), (3, 3), (5, 1), (1289, 1)]),
    (352951, 3, [(2, 1), (3, 1), (5, 2), (13, 1), (181, 1)]),
    (370451, 7, [(2, 1), (5, 2), (31, 1), (239, 1)]),
    (376889, 3, [(2, 3), (47111, 1)]),
    (384773, 3, [(2, 2), (29, 1), (31, 1), (107, 1)]),
    (409891, 14, [(2, 1), (3, 1), (5, 1), (13, 1), (1051, 1)]),
    (433627, 2, [(2, 1), (3, 1), (72271, 1)]),
    (442243, 5, [(2, 1), (3, 2), (79, 1), (311, 1)]),
    (442699, 2, [(2, 1), (3, 1), (73783, 1)]),
    (445789, 10, [(2, 2), (3, 2), (7, 1), (29, 1), (61, 1)]),
    (458377, 10, [(2, 3), (3, 1), (71, 1), (269, 1)]),
    (500177, 3, [(2, 4), (43, 1), (727, 1)]),
    (506797, 2, [(2, 2), (3, 1), (157, 1), (269, 1)]),
    (524287, 3, [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)]),
    (547747, 2, [(2, 1), (3, 1), (91291, 1)]),
    (562301, 2, [(2, 2), (5, 2), (5623, 1)]),
    (587897, 3, [(2, 3), (43, 1), (1709, 1)]),
    (599479, 6, [(2, 1), (3, 1), (11, 1), (31, 1), (293, 1)]),
    (602999, 11, [(2, 1), (11, 1), (27409, 1)]),
    (616387, 2, [(2, 1), (3, 1), (17, 1), (6043, 1)]),
    (622577, 3, [(2, 4), (167, 1), (233, 1)]),
    (635021, 2, [(2, 2), (5, 1), (31751, 1)]),
    (649657, 5, [(2, 3), (3, 2), (7, 1), (1289, 1)]),
    (653651, 2, [(2, 1), (5, 2), (17, 1), (769, 1)]),
    (664441, 23, [(2, 3), (3, 1), (5, 1), (7, 2), (113, 1)]),
    (699053, 2, [(2, 2), (174763, 1)]),
    (730753, 5, [(2, 7), (3, 1), (11, 1), (173, 1)]),
    (750019, 3, [(2, 1), (3, 1), (125003, 1)]),
    (772843, 2, [(2, 1), (3, 1), (7, 1), (18401, 1)]),
    (838631, 31, [(2, 1), (5, 1), (13, 1), (6451, 1)]),
    (855739, 2, [(2, 1), (3, 3), (13, 1), (23, 1), (53, 1)]),
    (984407, 5, [(2, 1), (509, 1), (967, 1)]),
    (987143, 5, [(2, 1), (13, 1), (37967, 1)]),
    (1058389, 2, [(2, 2), (3, 1), (89, 1), (991, 1)]),
    (1084219, 2, [(2, 1), (3, 1), (137, 1), (1319, 1)]),
    (1124603, 2, [(2, 1), (562301, 1)]),
    (1147621, 6, [(2, 2), (3, 1), (5, 1), (31, 1), (617, 1)]),
    (1203457, 10, [(2, 8), (3, 1), (1567, 1)]),
    (1210483, 5, [(2, 1), (3, 2), (7, 1), (13, 1), (739, 1)]),
    (1346341, 2, [(2, 2), (3, 1), (5, 1), (19, 1), (1181, 1)]),
    (1362421, 10, [(2, 2), (3, 4), (5, 1), (29, 2)]),
    (1372043, 2, [(2, 1), (7, 1), (23, 1), (4261, 1)]),
    (1408349, 3, [(2, 2), (17, 1), (139, 1), (149, 1)]),
    (1505447, 5, [(2, 1), (19, 1), (173, 1), (229, 1)]),
    (1560007, 6, [(2, 1), (3, 3), (7, 1), (4127, 1)]),
    (1564921, 13, [(2, 3), (3, 5), (5, 1), (7, 1), (23, 1)]),
    (1566953, 3, [(2, 3), (195869, 1)]),
    (1676281, 7, [(2, 3), (3, 1), (5, 1), (61, 1), (229, 1)]),
    (1759049, 3, [(2, 3), (219881, 1)]),
    (1868569, 11, [(2, 3), (3, 1), (13, 1), (53, 1), (113, 1)]),
    (1892461, 2, [(2, 2), (3, 1), (5, 1), (31541, 1)]),
    (1973971, 2, [(2, 1), (3, 4), (5, 1), (2437, 1)]),
    (2099863, 3, [(2, 1), (3, 2), (43, 1), (2713, 1)]),
    (2220919, 3, [(2, 1), (3, 1), (7, 1), (52879, 1)]),
    (2298041, 13, [(2, 3), (5, 1), (73, 1), (787, 1)]),
    (2369303, 5, [(2, 1), (13, 1), (91127, 1)]),
    (2473813, 2, [(2, 2), (3, 2), (11, 1), (6247, 1)]),
    (2796203, 5, [(2, 1), (23, 1), (89, 1), (683, 1)]),
    (2991673, 7, [(2, 3), (3, 2), (37, 1), (1123, 1)]),
    (3033169, 7, [(2, 4), (3, 1), (29, 1), (2179, 1)]),
    (3231103, 3, [(2, 1), (3, 1), (7, 1), (19, 1), (4049, 1)]),
    (3415403, 2, [(2, 1), (17, 2), (19, 1), (311, 1)]),
    (3750113, 3, [(2, 5), (117191, 1)]),
    (4036961, 3, [(2, 5), (5, 1), (23, 1), (1097, 1)]),
    (4285651, 2, [(2, 1), (3, 1), (5, 2), (28571, 1)]),
    (4506937, 11, [(2, 3), (3, 1), (7, 1), (139, 1), (193, 1)]),
    (5085263, 5, [(2, 1), (7, 1), (13, 1), (27941, 1)]),
    (7210901, 3, [(2, 2), (5, 2), (72109, 1)]),
    (7327657, 19, [(2, 3), (3, 2), (7, 2), (31, 1), (67, 1)]),
    (7416361, 11, [(2, 3), (3, 5), (5, 1), (7, 1), (109, 1)]),
    (7623851, 6, [(2, 1), (5, 2), (13, 1), (37, 1), (317, 1)]),
    (8583937, 7, [(2, 8), (3, 1), (11177, 1)]),
    (8620289, 3, [(2, 8), (151, 1), (223, 1)]),
    (9258961, 14, [(2, 4), (3, 1), (5, 1), (173, 1), (223, 1)])
  ]

private def prattChunk3 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (9381319, 33, [(2, 1), (3, 1), (53, 1), (29501, 1)]),
    (12117571, 2, [(2, 1), (3, 1), (5, 1), (71, 1), (5689, 1)]),
    (15096281, 3, [(2, 3), (5, 1), (23, 1), (61, 1), (269, 1)]),
    (15152453, 11, [(2, 2), (7, 1), (41, 1), (67, 1), (197, 1)]),
    (15285323, 2, [(2, 1), (13, 1), (587897, 1)]),
    (16189531, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (77093, 1)]),
    (17852677, 2, [(2, 2), (3, 1), (691, 1), (2153, 1)]),
    (18837001, 19, [(2, 3), (3, 2), (5, 3), (7, 1), (13, 1), (23, 1)]),
    (19604999, 13, [(2, 1), (7, 2), (19, 1), (10529, 1)]),
    (20054767, 3, [(2, 1), (3, 1), (19, 1), (175919, 1)]),
    (20394401, 3, [(2, 5), (5, 2), (13, 1), (37, 1), (53, 1)]),
    (22366891, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (2731, 1)]),
    (25173179, 2, [(2, 1), (23, 1), (31, 1), (127, 1), (139, 1)]),
    (25781083, 5, [(2, 1), (3, 1), (37, 1), (116131, 1)]),
    (26899927, 3, [(2, 1), (3, 1), (23, 1), (397, 1), (491, 1)]),
    (27064603, 2, [(2, 1), (3, 2), (61, 1), (157, 2)]),
    (29247661, 14, [(2, 2), (3, 2), (5, 1), (13, 1), (29, 1), (431, 1)]),
    (34270993, 5, [(2, 4), (3, 3), (7, 2), (1619, 1)]),
    (36558773, 2, [(2, 2), (17, 1), (43, 1), (12503, 1)]),
    (38455129, 7, [(2, 3), (3, 3), (31, 1), (5743, 1)]),
    (42875177, 3, [(2, 3), (41, 1), (67, 1), (1951, 1)]),
    (43501103, 5, [(2, 1), (29, 1), (750019, 1)]),
    (47392381, 6, [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (1297, 1)]),
    (47837851, 2, [(2, 1), (3, 1), (5, 2), (318919, 1)]),
    (53090113, 5, [(2, 6), (3, 1), (113, 1), (2447, 1)]),
    (56498317, 5, [(2, 2), (3, 1), (7, 1), (461, 1), (1459, 1)]),
    (62020897, 15, [(2, 5), (3, 1), (7, 1), (17, 1), (61, 1), (89, 1)]),
    (67254877, 2, [(2, 2), (3, 2), (13, 1), (131, 1), (1097, 1)]),
    (72118729, 13, [(2, 3), (3, 3), (11, 1), (127, 1), (239, 1)]),
    (75769717, 2, [(2, 2), (3, 1), (11, 2), (52183, 1)]),
    (78610603, 2, [(2, 1), (3, 1), (7, 2), (47, 1), (5689, 1)]),
    (89683171, 2, [(2, 1), (3, 1), (5, 1), (79, 2), (479, 1)]),
    (95296771, 3, [(2, 1), (3, 3), (5, 1), (352951, 1)]),
    (97685839, 6, [(2, 1), (3, 4), (602999, 1)]),
    (103418899, 2, [(2, 1), (3, 1), (11, 1), (1566953, 1)]),
    (104344301, 2, [(2, 2), (5, 2), (17, 1), (61379, 1)]),
    (105465631, 3, [(2, 1), (3, 1), (5, 1), (263, 1), (13367, 1)]),
    (107367629, 3, [(2, 2), (29, 1), (113, 1), (8191, 1)]),
    (108749551, 6, [(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (31, 1), (257, 1)]),
    (112901153, 3, [(2, 5), (7, 1), (13, 1), (137, 1), (283, 1)]),
    (122440127, 5, [(2, 1), (73, 1), (838631, 1)]),
    (140385293, 3, [(2, 2), (103, 1), (127, 1), (2683, 1)]),
    (164511353, 3, [(2, 3), (41, 1), (59, 1), (8501, 1)]),
    (168513931, 2, [(2, 1), (3, 2), (5, 1), (13, 1), (73, 1), (1973, 1)]),
    (176926093, 2, [(2, 2), (3, 1), (7, 1), (421, 1), (5003, 1)]),
    (178526771, 2, [(2, 1), (5, 1), (17852677, 1)]),
    (178978823, 5, [(2, 1), (11, 1), (17, 1), (19, 1), (89, 1), (283, 1)]),
    (184481113, 15, [(2, 3), (3, 1), (37, 1), (83, 1), (2503, 1)]),
    (193707721, 59, [(2, 3), (3, 3), (5, 1), (67, 1), (2677, 1)]),
    (202029703, 3, [(2, 1), (3, 1), (7, 1), (79, 1), (60889, 1)]),
    (208688603, 2, [(2, 1), (104344301, 1)]),
    (224968241, 6, [(2, 4), (5, 1), (7, 1), (31, 1), (12959, 1)]),
    (231769777, 5, [(2, 4), (3, 1), (7, 1), (37, 1), (103, 1), (181, 1)]),
    (272010961, 11, [(2, 4), (3, 4), (5, 1), (13, 1), (3229, 1)]),
    (344913929, 3, [(2, 3), (157, 1), (311, 1), (883, 1)]),
    (408485041, 14, [(2, 4), (3, 1), (5, 1), (643, 1), (2647, 1)]),
    (529510939, 3, [(2, 1), (3, 1), (11, 1), (31, 1), (258803, 1)]),
    (530901131, 2, [(2, 1), (5, 1), (53090113, 1)]),
    (536903681, 7, [(2, 15), (5, 1), (29, 1), (113, 1)]),
    (557272741, 6, [(2, 2), (3, 1), (5, 1), (31, 1), (53, 1), (5653, 1)]),
    (568210697, 3, [(2, 3), (83, 1), (855739, 1)])
  ]

private def prattChunk4 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (616318177, 5, [(2, 5), (3, 1), (37, 1), (167, 1), (1039, 1)]),
    (636190001, 3, [(2, 4), (5, 4), (113, 1), (563, 1)]),
    (715827883, 5, [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]),
    (751258279, 7, [(2, 1), (3, 2), (31, 1), (1346341, 1)]),
    (894739007, 5, [(2, 1), (7, 1), (1039, 1), (61511, 1)]),
    (916978591, 11, [(2, 1), (3, 3), (5, 1), (11, 1), (59, 1), (5233, 1)]),
    (1021622741, 3, [(2, 2), (5, 1), (23, 1), (2220919, 1)]),
    (1061802263, 5, [(2, 1), (530901131, 1)]),
    (1071160627, 2, [(2, 1), (3, 1), (178526771, 1)]),
    (1098372973, 5, [(2, 2), (3, 1), (37, 1), (2473813, 1)]),
    (1252312169, 3, [(2, 3), (5569, 1), (28109, 1)]),
    (1291196497, 5, [(2, 4), (3, 1), (26899927, 1)]),
    (1308697669, 2, [(2, 2), (3, 3), (12117571, 1)]),
    (1455623821, 10, [(2, 2), (3, 2), (5, 1), (7, 1), (19, 1), (41, 1), (1483, 1)]),
    (1591755239, 7, [(2, 1), (2999, 1), (265381, 1)]),
    (1884103651, 15, [(2, 1), (3, 2), (5, 2), (11, 1), (13, 1), (19, 1), (23, 1), (67, 1)]),
    (2147483647, 7, [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]),
    (2385608807, 5, [(2, 1), (7, 2), (23, 1), (1058389, 1)]),
    (2534364967, 3, [(2, 1), (3, 1), (7, 2), (8620289, 1)]),
    (2559066073, 15, [(2, 3), (3, 1), (19, 1), (67, 1), (83761, 1)]),
    (2903110321, 7, [(2, 4), (3, 1), (5, 1), (11, 1), (19, 1), (31, 1), (1867, 1)]),
    (2931542417, 3, [(2, 4), (11, 1), (1913, 1), (8707, 1)]),
    (3550740709, 7, [(2, 2), (3, 1), (2399, 1), (123341, 1)]),
    (3555339061, 6, [(2, 2), (3, 1), (5, 1), (7, 3), (13, 1), (97, 1), (137, 1)]),
    (4959325597, 6, [(2, 2), (3, 1), (23, 1), (97, 1), (185243, 1)]),
    (5203536083, 5, [(2, 1), (281, 1), (9258961, 1)]),
    (5682733879, 3, [(2, 1), (3, 1), (23, 1), (1051, 1), (39181, 1)]),
    (6113571371, 2, [(2, 1), (5, 1), (179, 1), (3415403, 1)]),
    (6929826139, 10, [(2, 1), (3, 2), (29, 1), (863, 1), (15383, 1)]),
    (7834788541, 6, [(2, 2), (3, 2), (5, 1), (23, 1), (1892461, 1)]),
    (8813737453, 6, [(2, 2), (3, 1), (13, 1), (56498317, 1)]),
    (8831418697, 15, [(2, 3), (3, 2), (41, 1), (2991673, 1)]),
    (10061955341, 2, [(2, 2), (5, 1), (2311, 1), (217697, 1)]),
    (13248149407, 3, [(2, 1), (3, 1), (2243, 1), (984407, 1)]),
    (15736774913, 3, [(2, 8), (139, 1), (442243, 1)]),
    (16313904647, 5, [(2, 1), (13, 1), (23, 1), (439, 1), (62143, 1)]),
    (16397149913, 3, [(2, 3), (11, 1), (13, 1), (109, 1), (131497, 1)]),
    (16976719043, 2, [(2, 1), (32587, 1), (260483, 1)]),
    (19707683773, 5, [(2, 2), (3, 1), (7, 3), (17, 1), (281651, 1)]),
    (20828694217, 10, [(2, 3), (3, 1), (11, 1), (19, 1), (479, 1), (8669, 1)]),
    (22754797097, 3, [(2, 3), (22277, 1), (127681, 1)]),
    (23140471537, 43, [(2, 4), (3, 2), (7, 1), (13, 1), (17, 1), (109, 1), (953, 1)]),
    (23241536947, 13, [(2, 1), (3, 2), (1291196497, 1)]),
    (25829691707, 5, [(2, 1), (7, 1), (13, 1), (2909, 1), (48787, 1)]),
    (27050332021, 2, [(2, 2), (3, 1), (5, 1), (1217, 1), (370451, 1)]),
    (27920807689, 7, [(2, 3), (3, 1), (29, 1), (37, 1), (1084219, 1)]),
    (28046273581, 2, [(2, 2), (3, 2), (5, 1), (13, 1), (307, 1), (39041, 1)]),
    (33093238313, 3, [(2, 3), (211, 1), (19604999, 1)]),
    (35374479827, 7, [(2, 1), (7, 1), (23, 1), (173, 1), (635021, 1)]),
    (47635010587, 3, [(2, 1), (3, 2), (173, 1), (2437, 1), (6277, 1)])
  ]

private def prattChunk5 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (49560973199, 11, [(2, 1), (11, 1), (443, 1), (5085263, 1)]),
    (77158673929, 11, [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]),
    (90150993481, 7, [(2, 3), (3, 1), (5, 1), (751258279, 1)]),
    (92671100507, 2, [(2, 1), (37, 1), (1252312169, 1)]),
    (105310750819, 7, [(2, 1), (3, 1), (7, 1), (13, 1), (41, 1), (1549, 1), (3037, 1)]),
    (112756658491, 2, [(2, 1), (3, 2), (5, 1), (7, 1), (178978823, 1)]),
    (127391413339, 11, [(2, 1), (3, 4), (7, 2), (2053, 1), (7817, 1)]),
    (146919792181, 10, [(2, 2), (3, 1), (5, 1), (7, 1), (6121, 1), (57149, 1)]),
    (168749965921, 17, [(2, 5), (3, 1), (5, 1), (23, 1), (15285323, 1)]),
    (179299534877, 2, [(2, 2), (7, 1), (11, 1), (53, 1), (73, 1), (379, 1), (397, 1)]),
    (181779907417, 5, [(2, 3), (3, 1), (17467, 1), (433627, 1)]),
    (198559429879, 3, [(2, 1), (3, 1), (33093238313, 1)]),
    (239457200369, 3, [(2, 4), (15161, 1), (987143, 1)]),
    (340721180537, 3, [(2, 3), (11, 1), (41, 1), (73, 1), (313, 1), (4133, 1)]),
    (394563864677, 3, [(2, 2), (97, 1), (14831, 1), (68567, 1)]),
    (492717674609, 3, [(2, 4), (17, 1), (61, 1), (139, 1), (213641, 1)]),
    (761838257287, 3, [(2, 1), (3, 2), (29, 1), (67, 1), (2551, 1), (8539, 1)]),
    (1113491139767, 5, [(2, 1), (79, 1), (821, 1), (8583937, 1)]),
    (1759217765581, 6, [(2, 2), (3, 3), (5, 1), (11, 1), (31, 1), (41, 1), (43, 1), (5419, 1)]),
    (1915657602953, 3, [(2, 3), (239457200369, 1)]),
    (2792688414613, 5, [(2, 2), (3, 1), (31, 1), (67, 1), (127, 2), (6947, 1)]),
    (2932031007403, 3, [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)]),
    (4363953127297, 5, [(2, 7), (3, 1), (7, 2), (127, 1), (337, 1), (5419, 1)]),
    (4432676798593, 5, [(2, 7), (3, 2), (7, 2), (43, 1), (337, 1), (5419, 1)]),
    (4714692062809, 23, [(2, 3), (3, 1), (7, 1), (13, 1), (17, 1), (317, 1), (509, 1), (787, 1)]),
    (4981857697937, 5, [(2, 4), (7, 2), (127, 1), (337, 1), (148471, 1)]),
    (5625767248687, 3, [(2, 1), (3, 2), (13, 1), (37, 1), (53, 1), (139, 1), (193, 1), (457, 1)]),
    (6713103182899, 19, [(2, 1), (3, 1), (7, 1), (67, 1), (2385608807, 1)]),
    (8988357880501, 6, [(2, 2), (3, 1), (5, 3), (127, 1), (929, 1), (50789, 1)]),
    (9361973132609, 3, [(2, 6), (19, 1), (73, 1), (105465631, 1)]),
    (9681796398947, 2, [(2, 1), (7, 1), (5651, 1), (9283, 1), (13183, 1)]),
    (9739278030221, 3, [(2, 2), (5, 1), (17, 2), (67, 1), (2371, 1), (10607, 1)]),
    (9857737155463, 5, [(2, 1), (3, 1), (7, 1), (29, 1), (37, 1), (4217, 1), (51871, 1)]),
    (10052678938039, 6, [(2, 1), (3, 1), (11, 1), (23, 1), (89, 1), (683, 1), (108943, 1)]),
    (11308640419211, 2, [(2, 1), (5, 1), (199, 1), (5682733879, 1)]),
    (12763660054721, 3, [(2, 6), (5, 1), (139, 1), (439, 1), (653651, 1)])
  ]

private def prattChunk6 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (13805472946519, 3, [(2, 1), (3, 3), (11, 1), (23241536947, 1)]),
    (17637260034881, 3, [(2, 6), (5, 1), (97, 1), (568210697, 1)]),
    (28059810762433, 5, [(2, 6), (3, 1), (41, 1), (53, 1), (67254877, 1)]),
    (49971617830801, 11, [(2, 4), (3, 3), (5, 2), (45317, 1), (102103, 1)]),
    (56202143607667, 3, [(2, 1), (3, 4), (7, 1), (49560973199, 1)]),
    (94803416684681, 3, [(2, 3), (5, 1), (11, 1), (19, 1), (61, 1), (2957, 1), (62869, 1)]),
    (145295143558111, 7, [(2, 1), (3, 2), (5, 1), (7, 2), (13, 1), (2534364967, 1)]),
    (165041853060421, 10, [(2, 2), (3, 3), (5, 1), (7, 1), (197, 1), (4813, 1), (46049, 1)]),
    (345767385170491, 7, [(2, 1), (3, 1), (5, 1), (23, 1), (211, 1), (3853, 1), (616387, 1)]),
    (385838642647891, 3, [(2, 1), (3, 5), (5, 1), (346399, 1), (458377, 1)]),
    (530070210027973, 2, [(2, 2), (3, 6), (181779907417, 1)]),
    (649301712182209, 13, [(2, 6), (3, 4), (73, 1), (15727, 1), (109097, 1)]),
    (951088215727633, 5, [(2, 4), (3, 1), (31, 1), (25391, 1), (25173179, 1)]),
    (1041815865690181, 10, [(2, 2), (3, 6), (5, 1), (7, 1), (509, 1), (20054767, 1)]),
    (1066818132868207, 5, [(2, 1), (3, 1), (71, 1), (113, 1), (181, 1), (122440127, 1)]),
    (1512348937147247, 5, [(2, 1), (11, 1), (19, 1), (2273, 1), (1591755239, 1)]),
    (2646507710984041, 13, [(2, 3), (3, 3), (5, 1), (23, 1), (97, 1), (1098372973, 1)]),
    (4093204977277417, 19, [(2, 3), (3, 3), (7, 1), (11, 1), (13, 1), (107, 1), (176926093, 1)]),
    (18584774046020617, 13, [(2, 3), (3, 1), (7, 1), (89, 1), (197, 1), (2663, 1), (2369303, 1)]),
    (19254501516307153, 5, [(2, 4), (3, 1), (107, 1), (22247, 1), (168513931, 1)]),
    (22170214192500421, 6, [(2, 2), (3, 1), (5, 1), (29, 1), (113, 1), (112756658491, 1)]),
    (70084436712553223, 5, [(2, 1), (173, 1), (3181, 1), (37987, 1), (1676281, 1)]),
    (96076791871613611, 13, [(2, 1), (3, 1), (5, 1), (29, 1), (43, 1), (59, 1), (113, 1), (127, 1), (3033169, 1)]),
    (166242935471754241, 17, [(2, 10), (3, 3), (5, 1), (11, 1), (257, 1), (3433, 1), (123911, 1)]),
    (211183720451069147, 2, [(2, 1), (11, 1), (2089, 1), (2539, 1), (32603, 1), (55511, 1)]),
    (425737246857625907, 2, [(2, 1), (7, 1), (751, 1), (30941, 1), (1308697669, 1)]),
    (491003369344660409, 3, [(2, 3), (113, 1), (5861, 1), (92671100507, 1)])
  ]

private def prattChunk7 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (658812288653553079, 21, [(2, 1), (3, 2), (11, 1), (31, 1), (83, 1), (151, 1), (331, 1), (1277, 1), (20261, 1)]),
    (1100876018364883721, 3, [(2, 3), (5, 1), (17, 1), (97, 1), (617, 1), (27050332021, 1)]),
    (1795918038741070627, 3, [(2, 1), (3, 1), (73, 1), (811, 1), (12377, 1), (408485041, 1)]),
    (1886207025941644529, 3, [(2, 4), (103, 1), (1087, 1), (772843, 1), (1362421, 1)]),
    (2956572086314968059, 2, [(2, 1), (7, 1), (211183720451069147, 1)]),
    (3453412901832690553, 10, [(2, 3), (3, 2), (7, 1), (29, 1), (103, 1), (52733, 1), (43501103, 1)]),
    (4611545283086450689, 11, [(2, 16), (3, 1), (7, 1), (31, 1), (151, 1), (715827883, 1)]),
    (11714054676297299701, 2, [(2, 2), (3, 1), (5, 2), (11, 1), (17, 1), (109, 1), (1915657602953, 1)]),
    (13753593975618284111, 11, [(2, 1), (5, 1), (224968241, 1), (6113571371, 1)]),
    (13996313605757945771, 2, [(2, 1), (5, 1), (7, 1), (11, 1), (1372043, 1), (13248149407, 1)]),
    (15162868758218274451, 12, [(2, 1), (3, 2), (5, 2), (7, 2), (17, 1), (29, 1), (41, 1), (449, 1), (75769717, 1)]),
    (29571380222412571427, 2, [(2, 1), (13, 1), (1061802263, 1), (1071160627, 1)]),
    (30517710531268447073, 3, [(2, 5), (23, 1), (2797, 1), (547747, 1), (27064603, 1)]),
    (33563856450515702761, 11, [(2, 3), (3, 2), (5, 1), (19, 1), (29, 1), (281, 1), (673, 1), (894739007, 1)]),
    (34033153146917030767, 3, [(2, 1), (3, 4), (11, 1), (34270993, 1), (557272741, 1)]),
    (86977595801949844993, 5, [(2, 9), (3, 1), (7, 1), (11, 1), (13, 1), (4889, 1), (68611, 1), (168643, 1)]),
    (321342676875461107931, 2, [(2, 1), (5, 1), (7, 2), (67, 1), (709, 1), (13805472946519, 1)]),
    (359006912765190408181, 13, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1), (16189531, 1), (208688603, 1)]),
    (381364611866507317969, 11, [(2, 4), (3, 2), (79, 1), (36558773, 1), (916978591, 1)]),
    (518760471203598079123, 2, [(2, 1), (3, 1), (23593, 1), (38455129, 1), (95296771, 1)])
  ]

private def prattChunk8 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (3410623284654639440707, 5, [(2, 1), (3, 1), (11, 1), (19, 1), (3331, 1), (9901, 1), (25523, 1), (3231103, 1)]),
    (9444732965601851473921, 23, [(2, 37), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)]),
    (10207850734459315133257, 5, [(2, 3), (3, 1), (31, 1), (113, 1), (1163, 1), (6367, 1), (16397149913, 1)]),
    (19810844310673733755267, 5, [(2, 1), (3, 2), (19, 1), (3550740709, 1), (16313904647, 1)]),
    (22502449819483819230971, 2, [(2, 1), (5, 1), (1193, 1), (1886207025941644529, 1)]),
    (61247104406755890799543, 3, [(2, 1), (3, 1), (10207850734459315133257, 1)]),
    (90133566917913517709497, 7, [(2, 3), (3, 1), (127, 1), (29571380222412571427, 1)]),
    (155285743288572277679887, 7, [(2, 1), (3, 1), (7, 1), (37, 2), (83, 1), (173, 1), (1049, 1), (179299534877, 1)]),
    (201487636602438195784363, 3, [(2, 1), (3, 1), (7, 1), (79, 1), (2731, 1), (8191, 1), (121369, 1), (22366891, 1)]),
    (224915526615448454928011, 2, [(2, 1), (5, 1), (11, 1), (67, 1), (30517710531268447073, 1)]),
    (579760212797759093469793, 13, [(2, 5), (3, 1), (67, 1), (170047, 1), (530070210027973, 1)]),
    (604462909806215075725313, 3, [(2, 40), (7, 1), (79, 1), (8191, 1), (121369, 1)]),
    (1643464247728189221623609, 3, [(2, 3), (17, 1), (173, 1), (22541, 1), (110491, 1), (28046273581, 1)]),
    (2319040851191036373879173, 2, [(2, 2), (579760212797759093469793, 1)]),
    (5346950541323960232319657, 5, [(2, 3), (3, 1), (7, 1), (11, 1), (13, 1), (19, 1), (11714054676297299701, 1)]),
    (13842607235828485645766393, 3, [(2, 3), (97, 1), (1297, 1), (13753593975618284111, 1)]),
    (100312324870490010897892907, 2, [(2, 1), (223, 1), (224915526615448454928011, 1)]),
    (207617485544258392970753527, 5, [(2, 1), (3, 3), (7, 1), (43, 1), (109, 1), (3449, 1), (376889, 1), (90150993481, 1)])
  ]

private def prattChunk9 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (389054686774116311763206347, 2, [(2, 1), (3, 3), (139, 1), (1523, 1), (34033153146917030767, 1)]),
    (618970019642690137449562111, 3, [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)]),
    (1187213871820556187258341513, 3, [(2, 3), (2423, 1), (61247104406755890799543, 1)]),
    (35616416154616685617750245391, 33, [(2, 1), (3, 1), (5, 1), (1187213871820556187258341513, 1)]),
    (50647282035796125885000330641, 6, [(2, 4), (5, 1), (7, 2), (31, 1), (1297, 1), (321342676875461107931, 1)]),
    (123876132205208335762278423601, 7, [(2, 4), (3, 3), (5, 2), (139, 1), (4285651, 1), (19254501516307153, 1)]),
    (292653113147157205779127526827, 7, [(2, 1), (3, 2), (7, 1), (13, 1), (1087, 1), (16976719043, 1), (9681796398947, 1)]),
    (895464973551033225159378995609, 6, [(2, 3), (23, 1), (9381319, 1), (518760471203598079123, 1)]),
    (1607792018780394024095514317003, 7, [(2, 1), (11, 1), (19, 1), (29, 1), (59, 1), (1203457, 1), (89683171, 1), (20828694217, 1)]),
    (4440229063165570528694341031719, 11, [(2, 1), (3, 1), (11, 1), (22754797097, 1), (2956572086314968059, 1)]),
    (51542639524661795300074174250365699, 3, [(2, 1), (3, 1), (7, 1), (11, 1), (139, 1), (2063, 1), (389054686774116311763206347, 1)]),
    (553257939931590624501532668312914957, 2, [(2, 2), (7, 1), (47, 2), (78610603, 1), (10061955341, 1), (11308640419211, 1)]),
    (13432379353433543444408456973441015269, 2, [(2, 2), (3750113, 1), (895464973551033225159378995609, 1)])
  ]

private def prattChunk10 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (56713727820156410577229101238628035243, 3, [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]),
    (170141183460469231731687303715884105727, 43, [(2, 1), (3, 3), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]),
    (1251163891299967635860272509229764287909, 3, [(2, 2), (139, 1), (506797, 1), (4440229063165570528694341031719, 1)]),
    (5399816500080284464652199703323288138139, 2, [(2, 1), (3, 1), (67, 1), (13432379353433543444408456973441015269, 1)]),
    (4507513575406446515845401458366741487526913, 3, [(2, 10), (13, 1), (17, 1), (198559429879, 1), (100312324870490010897892907, 1)]),
    (6298548479472084368363113913742052319337703, 3, [(2, 1), (3, 2), (389, 1), (1124603, 1), (344913929, 1), (2319040851191036373879173, 1)]),
    (252359902034571016856214298851708529738525821631, 3, [(2, 1), (3, 1), (5, 1), (7, 2), (19, 1), (174281, 1), (1455623821, 1), (35616416154616685617750245391, 1)]),
    (328017025014102923449988663752960080886511412965881, 23, [(2, 3), (3, 2), (5, 1), (7, 2), (13, 1), (29, 1), (43, 1), (107, 1), (113, 1), (127, 1), (337, 1), (1429, 1), (5419, 1), (14449, 1), (19810844310673733755267, 1)])
  ]

private def prattChunk11 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (1729586057112292441473210838016372059864829552367799, 3, [(2, 1), (3, 2), (11, 1), (17, 1), (131, 1), (445789, 1), (1147621, 1), (340721180537, 1), (22502449819483819230971, 1)]),
    (1034256659670386919671632808573550276295685663655123661, 2, [(2, 2), (3, 1), (5, 1), (442699, 1), (7210901, 1), (5399816500080284464652199703323288138139, 1)]),
    (2365454398418399772605086209214363458552839866247069233, 23, [(2, 4), (3, 1), (13, 2), (17, 1), (37, 1), (89, 1), (827, 1), (6298548479472084368363113913742052319337703, 1)]),
    (15240167076536751024694444599422873325979053977669207503, 3, [(2, 1), (3, 1), (43, 1), (523, 1), (1973971, 1), (103418899, 1), (553257939931590624501532668312914957, 1)]),
    (116868129879077600270344856324766260085066532853492178431, 11, [(2, 1), (5, 1), (29, 1), (233, 1), (1729586057112292441473210838016372059864829552367799, 1)]),
    (568465986304507338847700923557190733158632425880034517209, 13, [(2, 3), (3, 2), (7, 1), (137, 1), (457, 1), (63199, 1), (47837851, 1), (425737246857625907, 1), (13996313605757945771, 1)])
  ]

private def prattChunk12 : List (Nat × Nat × List (Nat × Nat)) :=
  [
    (352369374013660139472574531568890678155040563007620742839120913, 15, [(2, 4), (3, 1), (41, 1), (233, 1), (743, 1), (1034256659670386919671632808573550276295685663655123661, 1)]),
    (87284905765345803271973974704721461974939706536426506321457765011277461, 2, [(2, 2), (3, 2), (5, 1), (263, 1), (68777, 1), (1759049, 1), (15240167076536751024694444599422873325979053977669207503, 1)]),
    (442079688503172860176607217752424068059658864615965341384647107224486419, 6, [(2, 1), (157, 1), (281, 1), (8813737453, 1), (568465986304507338847700923557190733158632425880034517209, 1)]),
    (48009215293052652841860443273079338843737271906291675944391068955229998769420319, 13, [(2, 1), (3, 1), (139, 1), (281, 1), (2347, 1), (87284905765345803271973974704721461974939706536426506321457765011277461, 1)])
  ]

private def known0 : List Nat := []
private theorem prattKnown0 : ∀ r ∈ known0, r.Prime := by simp [known0]

private def known1 : List Nat :=
  (prattChunk1.map Prod.fst).reverse ++ known0

private theorem prattChunk1_ok :
    checkPrattTable known0 prattChunk1 = true := by decide +kernel

private theorem prattKnown1 : ∀ r ∈ known1, r.Prime := by
  exact pratt_step prattKnown0 prattChunk1_ok

private def known2 : List Nat :=
  (prattChunk2.map Prod.fst).reverse ++ known1

private theorem prattChunk2_ok :
    checkPrattTable known1 prattChunk2 = true := by decide +kernel

private theorem prattKnown2 : ∀ r ∈ known2, r.Prime := by
  exact pratt_step prattKnown1 prattChunk2_ok

private def known3 : List Nat :=
  (prattChunk3.map Prod.fst).reverse ++ known2

private theorem prattChunk3_ok :
    checkPrattTable known2 prattChunk3 = true := by decide +kernel

private theorem prattKnown3 : ∀ r ∈ known3, r.Prime := by
  exact pratt_step prattKnown2 prattChunk3_ok

private def known4 : List Nat :=
  (prattChunk4.map Prod.fst).reverse ++ known3

private theorem prattChunk4_ok :
    checkPrattTable known3 prattChunk4 = true := by decide +kernel

private theorem prattKnown4 : ∀ r ∈ known4, r.Prime := by
  exact pratt_step prattKnown3 prattChunk4_ok

private def known5 : List Nat :=
  (prattChunk5.map Prod.fst).reverse ++ known4

private theorem prattChunk5_ok :
    checkPrattTable known4 prattChunk5 = true := by decide +kernel

private theorem prattKnown5 : ∀ r ∈ known5, r.Prime := by
  exact pratt_step prattKnown4 prattChunk5_ok

private def known6 : List Nat :=
  (prattChunk6.map Prod.fst).reverse ++ known5

private theorem prattChunk6_ok :
    checkPrattTable known5 prattChunk6 = true := by decide +kernel

private theorem prattKnown6 : ∀ r ∈ known6, r.Prime := by
  exact pratt_step prattKnown5 prattChunk6_ok

private def known7 : List Nat :=
  (prattChunk7.map Prod.fst).reverse ++ known6

private theorem prattChunk7_ok :
    checkPrattTable known6 prattChunk7 = true := by decide +kernel

private theorem prattKnown7 : ∀ r ∈ known7, r.Prime := by
  exact pratt_step prattKnown6 prattChunk7_ok

private def known8 : List Nat :=
  (prattChunk8.map Prod.fst).reverse ++ known7

private theorem prattChunk8_ok :
    checkPrattTable known7 prattChunk8 = true := by decide +kernel

private theorem prattKnown8 : ∀ r ∈ known8, r.Prime := by
  exact pratt_step prattKnown7 prattChunk8_ok

private def known9 : List Nat :=
  (prattChunk9.map Prod.fst).reverse ++ known8

private theorem prattChunk9_ok :
    checkPrattTable known8 prattChunk9 = true := by decide +kernel

private theorem prattKnown9 : ∀ r ∈ known9, r.Prime := by
  exact pratt_step prattKnown8 prattChunk9_ok

private def known10 : List Nat :=
  (prattChunk10.map Prod.fst).reverse ++ known9

private theorem prattChunk10_ok :
    checkPrattTable known9 prattChunk10 = true := by decide +kernel

private theorem prattKnown10 : ∀ r ∈ known10, r.Prime := by
  exact pratt_step prattKnown9 prattChunk10_ok

private def known11 : List Nat :=
  (prattChunk11.map Prod.fst).reverse ++ known10

private theorem prattChunk11_ok :
    checkPrattTable known10 prattChunk11 = true := by decide +kernel

private theorem prattKnown11 : ∀ r ∈ known11, r.Prime := by
  exact pratt_step prattKnown10 prattChunk11_ok

private def known12 : List Nat :=
  (prattChunk12.map Prod.fst).reverse ++ known11

private theorem prattChunk12_ok :
    checkPrattTable known11 prattChunk12 = true := by decide +kernel

private theorem prattKnown12 : ∀ r ∈ known12, r.Prime := by
  exact pratt_step prattKnown11 prattChunk12_ok

private def knownAll : List Nat := known12
private theorem prattKnownAll : ∀ r ∈ knownAll, r.Prime := prattKnown12

-- 42 prime cases in 23 chunks (large p >= 347 isolated)
private def caseChunk1 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (11, 4, [(31, 1)], [(3, 1), (11, 1)]),
    (37, 8, [(3, 3), (7, 1), (19, 1), (73, 1)], [(5, 1), (13, 1), (37, 1), (109, 1)]),
    (61, 5, [(3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)], [(5, 2), (13, 1), (41, 1), (61, 1), (1321, 1)]),
    (101, 6, [(3, 1), (11, 1), (31, 1), (251, 1), (601, 1), (1801, 1), (4051, 1)], [(5, 3), (41, 1), (101, 1), (8101, 1), (268501, 1)]),
    (293, 5, [(3, 1), (439, 1), (1753, 1), (2298041, 1), (9361973132609, 1), (1795918038741070627, 1)], [(5, 1), (293, 1), (9929, 1), (649301712182209, 1), (9444732965601851473921, 1)])
  ]

private def caseChunk2 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (13, 6, [(3, 2), (7, 1)], [(5, 1), (13, 1)]),
    (19, 4, [(7, 1), (73, 1)], [(3, 3), (19, 1)]),
    (29, 6, [(3, 1), (43, 1), (127, 1)], [(5, 1), (29, 1), (113, 1)]),
    (83, 4, [(13367, 1), (164511353, 1)], [(3, 1), (83, 1), (8831418697, 1)]),
    (149, 4, [(3, 1), (223, 1), (1777, 1), (25781083, 1), (616318177, 1)], [(5, 1), (149, 1), (593, 1), (184481113, 1), (231769777, 1)]),
    (317, 7, [(3, 1), (2687, 1), (202029703, 1), (1113491139767, 1), (201487636602438195784363, 1)], [(5, 1), (317, 1), (381364611866507317969, 1), (604462909806215075725313, 1)])
  ]

private def caseChunk3 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (53, 4, [(3, 1), (2731, 1), (8191, 1)], [(5, 1), (53, 1), (157, 1), (1613, 1)]),
    (107, 4, [(6361, 1), (69431, 1), (20394401, 1)], [(3, 1), (107, 1), (28059810762433, 1)]),
    (131, 4, [(31, 1), (8191, 1), (145295143558111, 1)], [(3, 1), (11, 1), (131, 1), (2731, 1), (409891, 1), (7623851, 1)]),
    (197, 8, [(3, 1), (43, 1), (127, 1), (4363953127297, 1), (4432676798593, 1)], [(5, 1), (29, 1), (113, 1), (197, 1), (19707683773, 1), (4981857697937, 1)]),
    (227, 4, [(3391, 1), (23279, 1), (65993, 1), (1868569, 1), (1066818132868207, 1)], [(3, 1), (227, 1), (48817, 1), (636190001, 1), (491003369344660409, 1)])
  ]

private def caseChunk4 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (59, 4, [(233, 1), (1103, 1), (2089, 1)], [(3, 1), (59, 1), (3033169, 1)]),
    (67, 6, [(7, 1), (23, 1), (89, 1), (599479, 1)], [(3, 2), (67, 1), (683, 1), (20857, 1)]),
    (163, 4, [(7, 1), (73, 1), (2593, 1), (71119, 1), (262657, 1), (97685839, 1)], [(3, 5), (19, 1), (163, 1), (87211, 1), (135433, 1), (272010961, 1)]),
    (181, 5, [(3, 3), (7, 1), (11, 1), (19, 1), (31, 1), (73, 1), (151, 1), (331, 1), (631, 1), (23311, 1), (18837001, 1)], [(5, 2), (13, 1), (37, 1), (41, 1), (61, 1), (109, 1), (181, 1), (1321, 1), (54001, 1), (29247661, 1)])
  ]

private def caseChunk5 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (139, 6, [(7, 1), (47, 1), (178481, 1), (10052678938039, 1)], [(3, 2), (139, 1), (2796203, 1), (168749965921, 1)]),
    (179, 4, [(618970019642690137449562111, 1)], [(3, 1), (179, 1), (62020897, 1), (18584774046020617, 1)]),
    (211, 4, [(7, 2), (31, 1), (71, 1), (127, 1), (151, 1), (337, 1), (29191, 1), (106681, 1), (122921, 1), (152041, 1)], [(3, 2), (11, 1), (43, 1), (211, 1), (281, 1), (331, 1), (5419, 1), (86171, 1), (664441, 1), (1564921, 1)])
  ]

private def caseChunk6 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (173, 5, [(3, 1), (431, 1), (9719, 1), (2099863, 1), (2932031007403, 1)], [(5, 1), (173, 1), (101653, 1), (500177, 1), (1759217765581, 1)]),
    (269, 8, [(3, 1), (7327657, 1), (193707721, 1), (761838257287, 1), (6713103182899, 1)], [(5, 1), (269, 1), (15152453, 1), (42875177, 1), (2559066073, 1), (9739278030221, 1)])
  ]

private def caseChunk7 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (347, 7, [(730753, 1), (1505447, 1), (70084436712553223, 1), (155285743288572277679887, 1)], [(3, 1), (347, 1), (4153, 1), (35374479827, 1), (47635010587, 1), (1643464247728189221623609, 1)])
  ]

private def caseChunk8 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (349, 8, [(3, 2), (7, 1), (59, 1), (233, 1), (1103, 1), (2089, 1), (4177, 1), (3033169, 1), (9857737155463, 1), (96076791871613611, 1)], [(5, 1), (13, 1), (349, 1), (29581, 1), (107367629, 1), (536903681, 1), (27920807689, 1), (22170214192500421, 1)])
  ]

private def caseChunk9 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (373, 6, [(3, 2), (7, 1), (529510939, 1), (715827883, 1), (2147483647, 1), (2903110321, 1), (658812288653553079, 1)], [(5, 1), (13, 1), (373, 1), (5581, 1), (8681, 1), (49477, 1), (384773, 1), (951088215727633, 1), (4611545283086450689, 1)])
  ]

private def caseChunk10 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (379, 4, [(7, 2), (73, 1), (127, 1), (337, 1), (92737, 1), (262657, 1), (649657, 1), (1560007, 1), (207617485544258392970753527, 1)], [(3, 4), (19, 1), (43, 1), (379, 1), (5419, 1), (87211, 1), (119827, 1), (77158673929, 1), (127391413339, 1), (56202143607667, 1)])
  ]

private def caseChunk11 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (389, 9, [(3, 1), (971, 1), (1553, 1), (11447, 1), (31817, 1), (1100876018364883721, 1), (13842607235828485645766393, 1)], [(5, 1), (389, 1), (3881, 1), (4657, 1), (5821, 1), (3555339061, 1), (4959325597, 1), (394563864677, 1), (17637260034881, 1)])
  ]

private def caseChunk12 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (419, 4, [(23, 1), (89, 1), (524287, 1), (94803416684681, 1), (1512348937147247, 1), (5346950541323960232319657, 1)], [(3, 1), (419, 1), (683, 1), (174763, 1), (3410623284654639440707, 1), (1607792018780394024095514317003, 1)])
  ]

private def caseChunk13 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (421, 4, [(3, 2), (7, 2), (11, 1), (31, 1), (43, 1), (71, 1), (127, 1), (151, 1), (211, 1), (281, 1), (331, 1), (337, 1), (5419, 1), (29191, 1), (86171, 1), (106681, 1), (122921, 1), (152041, 1), (664441, 1), (1564921, 1)], [(5, 2), (13, 1), (29, 1), (41, 1), (61, 1), (113, 1), (421, 1), (1321, 1), (1429, 1), (14449, 1), (7416361, 1), (47392381, 1), (146919792181, 1), (1041815865690181, 1)])
  ]

private def caseChunk14 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (443, 4, [(1327, 1), (8191, 1), (131071, 1), (2365454398418399772605086209214363458552839866247069233, 1)], [(3, 1), (443, 1), (2731, 1), (43691, 1), (4714692062809, 1), (4507513575406446515845401458366741487526913, 1)])
  ]

private def caseChunk15 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (461, 14, [(3, 1), (11, 1), (31, 1), (47, 1), (691, 1), (14951, 1), (178481, 1), (2796203, 1), (4036961, 1), (1884103651, 1), (345767385170491, 1), (2646507710984041, 1)], [(5, 2), (41, 1), (277, 1), (461, 1), (1013, 1), (1657, 1), (5981, 1), (30269, 1), (15096281, 1), (1021622741, 1), (7834788541, 1), (359006912765190408181, 1)])
  ]

private def caseChunk16 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (467, 4, [(1399, 1), (135607, 1), (622577, 1), (116868129879077600270344856324766260085066532853492178431, 1)], [(3, 1), (467, 1), (27961, 1), (352369374013660139472574531568890678155040563007620742839120913, 1)])
  ]

private def caseChunk17 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (491, 7, [(31, 1), (71, 1), (127, 1), (1471, 1), (122921, 1), (4432676798593, 1), (252359902034571016856214298851708529738525821631, 1)], [(3, 1), (11, 1), (43, 1), (281, 1), (491, 1), (86171, 1), (4363953127297, 1), (15162868758218274451, 1), (50647282035796125885000330641, 1)])
  ]

private def caseChunk18 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (509, 5, [(3, 1), (56713727820156410577229101238628035243, 1), (170141183460469231731687303715884105727, 1)], [(5, 1), (509, 1), (18797, 1), (26417, 1), (72118729, 1), (140385293, 1), (2792688414613, 1), (8988357880501, 1), (90133566917913517709497, 1)])
  ]

private def caseChunk19 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (523, 4, [(7, 1), (73, 1), (233, 1), (1103, 1), (2089, 1), (4177, 1), (9857737155463, 1), (328017025014102923449988663752960080886511412965881, 1)], [(3, 3), (19, 1), (59, 1), (523, 1), (3033169, 1), (6929826139, 1), (96076791871613611, 1), (3453412901832690553, 1), (33563856450515702761, 1)])
  ]

private def caseChunk20 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (541, 9, [(3, 4), (7, 1), (11, 1), (19, 1), (31, 1), (73, 1), (151, 1), (271, 1), (331, 1), (631, 1), (811, 1), (15121, 1), (23311, 1), (87211, 1), (262657, 1), (348031, 1), (18837001, 1), (49971617830801, 1), (385838642647891, 1)], [(5, 2), (13, 1), (37, 1), (41, 1), (61, 1), (109, 1), (181, 1), (541, 1), (1321, 1), (30241, 1), (49681, 1), (54001, 1), (246241, 1), (279073, 1), (29247661, 1), (165041853060421, 1), (166242935471754241, 1)])
  ]

private def caseChunk21 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (547, 4, [(7, 2), (79, 1), (127, 1), (337, 1), (911, 1), (8191, 1), (121369, 1), (108749551, 1), (112901153, 1), (23140471537, 1), (4093204977277417, 1), (86977595801949844993, 1)], [(3, 2), (43, 1), (547, 1), (2731, 1), (5419, 1), (224771, 1), (1210483, 1), (22366891, 1), (25829691707, 1), (105310750819, 1), (292653113147157205779127526827, 1)])
  ]

private def caseChunk22 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (557, 9, [(3, 1), (4506937, 1), (5625767248687, 1), (123876132205208335762278423601, 1), (51542639524661795300074174250365699, 1)], [(5, 1), (557, 1), (1408349, 1), (15736774913, 1), (492717674609, 1), (12763660054721, 1), (1251163891299967635860272509229764287909, 1)])
  ]

private def caseChunk23 : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  [
    (563, 7, [(80929, 1), (48009215293052652841860443273079338843737271906291675944391068955229998769420319, 1)], [(3, 1), (563, 1), (5203536083, 1), (442079688503172860176607217752424068059658864615965341384647107224486419, 1)])
  ]

private def checkEntry (entry : Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) : Bool :=
  checkPrimeCase knownAll entry.1 entry.2.1 entry.2.2.1 entry.2.2.2

private theorem caseChunk1_ok :
    caseChunk1.all checkEntry = true := by decide +kernel

private theorem caseChunk2_ok :
    caseChunk2.all checkEntry = true := by decide +kernel

private theorem caseChunk3_ok :
    caseChunk3.all checkEntry = true := by decide +kernel

private theorem caseChunk4_ok :
    caseChunk4.all checkEntry = true := by decide +kernel

private theorem caseChunk5_ok :
    caseChunk5.all checkEntry = true := by decide +kernel

private theorem caseChunk6_ok :
    caseChunk6.all checkEntry = true := by decide +kernel

private theorem caseChunk7_ok :
    caseChunk7.all checkEntry = true := by decide +kernel

private theorem caseChunk8_ok :
    caseChunk8.all checkEntry = true := by decide +kernel

private theorem caseChunk9_ok :
    caseChunk9.all checkEntry = true := by decide +kernel

private theorem caseChunk10_ok :
    caseChunk10.all checkEntry = true := by decide +kernel

private theorem caseChunk11_ok :
    caseChunk11.all checkEntry = true := by decide +kernel

private theorem caseChunk12_ok :
    caseChunk12.all checkEntry = true := by decide +kernel

private theorem caseChunk13_ok :
    caseChunk13.all checkEntry = true := by decide +kernel

private theorem caseChunk14_ok :
    caseChunk14.all checkEntry = true := by decide +kernel

private theorem caseChunk15_ok :
    caseChunk15.all checkEntry = true := by decide +kernel

private theorem caseChunk16_ok :
    caseChunk16.all checkEntry = true := by decide +kernel

private theorem caseChunk17_ok :
    caseChunk17.all checkEntry = true := by decide +kernel

private theorem caseChunk18_ok :
    caseChunk18.all checkEntry = true := by decide +kernel

private theorem caseChunk19_ok :
    caseChunk19.all checkEntry = true := by decide +kernel

private theorem caseChunk20_ok :
    caseChunk20.all checkEntry = true := by decide +kernel

private theorem caseChunk21_ok :
    caseChunk21.all checkEntry = true := by decide +kernel

private theorem caseChunk22_ok :
    caseChunk22.all checkEntry = true := by decide +kernel

private theorem caseChunk23_ok :
    caseChunk23.all checkEntry = true := by decide +kernel

private def caseData : List (Nat × Nat × List (Nat × Nat) × List (Nat × Nat)) :=
  caseChunk1 ++ (caseChunk2 ++ (caseChunk3 ++ (caseChunk4 ++ (caseChunk5 ++ (caseChunk6 ++ (caseChunk7 ++ (caseChunk8 ++ (caseChunk9 ++ (caseChunk10 ++ (caseChunk11 ++ (caseChunk12 ++ (caseChunk13 ++ (caseChunk14 ++ (caseChunk15 ++ (caseChunk16 ++ (caseChunk17 ++ (caseChunk18 ++ (caseChunk19 ++ (caseChunk20 ++ (caseChunk21 ++ (caseChunk22 ++ (caseChunk23))))))))))))))))))))))

private theorem cases_ok : ∀ entry ∈ caseData,
    checkPrimeCase knownAll entry.1 entry.2.1 entry.2.2.1 entry.2.2.2 = true := by
  intro entry hentry
  simp only [caseData, List.mem_append] at hentry
  rcases hentry with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk1_ok entry h1
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk2_ok entry h2
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk3_ok entry h3
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk4_ok entry h4
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk5_ok entry h5
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk6_ok entry h6
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk7_ok entry h7
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk8_ok entry h8
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk9_ok entry h9
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk10_ok entry h10
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk11_ok entry h11
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk12_ok entry h12
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk13_ok entry h13
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk14_ok entry h14
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk15_ok entry h15
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk16_ok entry h16
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk17_ok entry h17
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk18_ok entry h18
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk19_ok entry h19
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk20_ok entry h20
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk21_ok entry h21
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk22_ok entry h22
  · simpa [checkEntry] using List.all_eq_true.mp caseChunk23_ok entry h23

private theorem elim_ok : checkElim (caseData.map Prod.fst) = true := by decide +kernel

theorem main : OMA.R_four_light_primitive_elements_cyclotomic_field_R1.H1 :=
  prove_H1 knownAll prattKnownAll caseData cases_ok elim_ok

end OMA.P_four_light_primitive_elements_cyclotomic_field_R1_H1

theorem OMA.solution : OMA.R_four_light_primitive_elements_cyclotomic_field_R1.H1 :=
  OMA.P_four_light_primitive_elements_cyclotomic_field_R1_H1.main
