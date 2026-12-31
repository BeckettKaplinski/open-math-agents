import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-!
# Certified exclusion of unit-weight ties for 600 < l ≤ 89,000

Proves `OMA.solution` for `...H4.R1.H3.R1.H1`:
1. The sharp logarithmic window (`tie_log_window`) forces `500 < r ≤ 265,719`
   whenever `600 < l ≤ 89,000`.
2. The ternary leading-run condition `1^v 2` (`v ≥ 3`, `v % 6 + l % 6 = 4`, `Even r`)
   restricts `(v, r)` to 9 finite blocks totaling 1,650 even rows:
   - `v = 3, d = 6` (364 rows, `r ∈ [29889, 30617]`) and `v = 3, d = 7` (1,093 rows,
     `r ∈ [89667, 91853]`): eliminated en bloc by base-7 Lucas invariance (`kill_block_mod7`).
   - The remaining 193 even rows (`v = 3, d ∈ {3,4,5}`; `v = 7, d ∈ {1,2,3}`; `v = 9, d = 1`):
     each row is eliminated simultaneously for ALL `l ≡ lm6 (mod 6)` by a single
     Lucas–Fermat modular obstruction at its witness prime `p ∈ {7, 13, 19, 31}`,
     evaluated purely modulo `p` via modular Pascal rows.
-/

namespace Cutoff89k

open Finset Real OMA.S_arxiv_2604_14639

/-! ## Section 1: Pure modular Pascal + Lucas–Fermat evaluators -/

def powMod (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | e + 1 => (a * powMod p a e) % p

lemma powMod_eq (p a e : ℕ) : (powMod p a e : ZMod p) = (a : ZMod p) ^ e := by
  induction e with
  | zero => simp [powMod]
  | succ e ih => simp only [powMod, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ']

def nextRow (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | [a] => [a % p]
  | a :: b :: rest => ((a + b) % p) :: nextRow p (b :: rest)

def pascalRow (p : ℕ) : ℕ → List ℕ
  | 0 => [1 % p]
  | n + 1 => (1 % p) :: nextRow p (pascalRow p n)

lemma nextRow_getD (p : ℕ) (L : List ℕ) (k : ℕ) :
    ((nextRow p L).getD k 0 : ZMod p) = (L.getD k 0 : ZMod p) + (L.getD (k + 1) 0 : ZMod p) := by
  induction L generalizing k with
  | nil => simp [nextRow]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases k <;> simp [nextRow]
    | cons b rest' =>
      cases k with
      | zero => simp [nextRow]
      | succ k => simpa [nextRow] using ih k

lemma pascalRow_getD (p n k : ℕ) :
    ((pascalRow p n).getD k 0 : ZMod p) = (n.choose k : ZMod p) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [pascalRow]
  | succ n ih =>
    cases k with
    | zero => simp [pascalRow]
    | succ k =>
      simp only [pascalRow, List.getD_cons_succ, nextRow_getD, ih, Nat.choose_succ_succ, Nat.cast_add]

def listPowSum (p e : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, a :: rest => (powMod p a e + listPowSum p e k rest) % p

lemma listPowSum_eq (p e k : ℕ) (he : 0 < e) (L : List ℕ) :
    (listPowSum p e k L : ZMod p) = ∑ j ∈ range k, (L.getD j 0 : ZMod p) ^ e := by
  induction k generalizing L with
  | zero => simp [listPowSum]
  | succ k ih =>
    cases L with
    | nil =>
      simp only [listPowSum, Nat.cast_zero, List.getD_nil]
      symm
      exact sum_eq_zero fun _ _ => zero_pow he.ne'
    | cons a rest =>
      simp only [listPowSum, ZMod.natCast_mod, Nat.cast_add, powMod_eq, ih rest,
        sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
      ring

lemma pascalPowSum_eq (p e d k : ℕ) (he : 0 < e) :
    (listPowSum p e k (pascalRow p d) : ZMod p) = ∑ j ∈ range k, (d.choose j : ZMod p) ^ e := by
  rw [listPowSum_eq p e k he]
  exact sum_congr rfl fun j _ => by rw [pascalRow_getD]

private lemma mul_add_div_eq {q b j : ℕ} (hj : j < b) : (q * b + j) / b = q := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le j) hj
  rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, add_zero]

private lemma mul_add_mod_eq {q b j : ℕ} (hj : j < b) : (q * b + j) % b = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

lemma choose_zmod_div_mod {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    (n.choose k : ZMod p) =
      ((n % p).choose (k % p) : ZMod p) * ((n / p).choose (k / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  have h' := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
  simpa [Nat.cast_mul] using h'

lemma choose_zmod_pow {p : ℕ} [Fact p.Prime] (s n k : ℕ) :
    (n.choose k : ZMod p) =
      ((n / p ^ s).choose (k / p ^ s) : ZMod p) *
        ((n % p ^ s).choose (k % p ^ s) : ZMod p) := by
  induction s generalizing n k with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have hps : 0 < p ^ s := pow_pos hp s
    have hdiv_n : (n / p) / p ^ s = n / p ^ (s + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hdiv_k : (k / p) / p ^ s = k / p ^ (s + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hmod_split : ∀ x : ℕ, (x % p ^ (s + 1)) % p = x % p ∧
        (x % p ^ (s + 1)) / p = (x / p) % p ^ s := by
      intro x
      have h1 : x % p ^ (s + 1) = x % p + p * ((x / p) % p ^ s) := by
        have hx : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
        have hq : x / p = p ^ s * ((x / p) / p ^ s) + (x / p) % p ^ s :=
          (Nat.div_add_mod (x / p) (p ^ s)).symm
        have hcomb : x = p ^ (s + 1) * ((x / p) / p ^ s) + (x % p + p * ((x / p) % p ^ s)) := by
          calc x = p * (p ^ s * ((x / p) / p ^ s) + (x / p) % p ^ s) + x % p := by
                conv_lhs => rw [hx, hq]
            _ = p ^ (s + 1) * ((x / p) / p ^ s) + (x % p + p * ((x / p) % p ^ s)) := by
                rw [pow_succ']; ring
        have hlt : x % p + p * ((x / p) % p ^ s) < p ^ (s + 1) := by
          have h1' : x % p < p := Nat.mod_lt x hp
          have h2' : (x / p) % p ^ s < p ^ s := Nat.mod_lt (x / p) hps
          have h3' : p * ((x / p) % p ^ s + 1) ≤ p * p ^ s := Nat.mul_le_mul_left p h2'
          rw [pow_succ']; nlinarith
        conv_lhs => rw [hcomb]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      constructor
      · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_mod]
      · rw [h1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt x hp), zero_add]
    have hmn := hmod_split n
    have hmk := hmod_split k
    rw [choose_zmod_div_mod (p := p) n k, ih (n / p) (k / p), hdiv_n, hdiv_k]
    rw [choose_zmod_div_mod (p := p) (n % p ^ (s + 1)) (k % p ^ (s + 1)),
        hmn.1, hmn.2, hmk.1, hmk.2]
    ring

lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (Q b : ℕ) :
    ∑ i ∈ range (Q * b), f i = ∑ q ∈ range Q, ∑ j ∈ range b, f (q * b + j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma sum_range_full_pow {p : ℕ} [Fact p.Prime] (s e m Q : ℕ) :
    ∑ i ∈ range (Q * p ^ s), (m.choose i : ZMod p) ^ e =
      (∑ q ∈ range Q, ((m / p ^ s).choose q : ZMod p) ^ e) *
        (∑ j ∈ range (p ^ s), ((m % p ^ s).choose j : ZMod p) ^ e) := by
  rw [sum_range_mul_eq, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjlt : j < p ^ s := mem_range.mp hj
  rw [choose_zmod_pow (p := p) s m (q * p ^ s + j), mul_add_div_eq hjlt, mul_add_mod_eq hjlt, mul_pow]

lemma sum_range_choose_truncate {p : ℕ} (e d B : ℕ) (he : 0 < e) (hd : d < B) :
    ∑ j ∈ range B, (d.choose j : ZMod p) ^ e = ∑ j ∈ range (d + 1), (d.choose j : ZMod p) ^ e := by
  have hsplit : B = (d + 1) + (B - (d + 1)) := by omega
  rw [hsplit, sum_range_add]
  have hzero : ∑ x ∈ range (B - (d + 1)), (d.choose (d + 1 + x) : ZMod p) ^ e = 0 := by
    apply sum_eq_zero
    intro x _
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_pow he.ne']
  rw [hzero, add_zero]

def chooseMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, n, k =>
    if n = 0 ∧ k = 0 then 1
    else (((pascalRow p (n % p)).getD (k % p) 0) * chooseMod p fuel (n / p) (k / p)) % p

lemma chooseMod_eq {p : ℕ} [Fact p.Prime] (fuel n k : ℕ)
    (hn : n < p ^ fuel) (hk : k < p ^ fuel) :
    (chooseMod p fuel n k : ZMod p) = (n.choose k : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction fuel generalizing n k with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    have hk0 : k = 0 := by simpa using hk
    subst hn0 hk0; simp [chooseMod]
  | succ fuel ih =>
    simp only [chooseMod]
    split_ifs with h0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hn' : n / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp]; rwa [pow_succ] at hn
      have hk' : k / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp]; rwa [pow_succ] at hk
      simp only [ZMod.natCast_mod, Nat.cast_mul, pascalRow_getD, ih (n / p) (k / p) hn' hk']
      exact (choose_zmod_div_mod (p := p) n k).symm

def sumDMod (p e : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n = 0 then 1
    else
      let d := n % p
      let s := listPowSum p e (d + 1) (pascalRow p d)
      (s * sumDMod p e fuel (n / p)) % p

lemma sumDMod_eq {p : ℕ} [Fact p.Prime] (e fuel n : ℕ) (he : 0 < e) (hn : n < p ^ fuel) :
    (sumDMod p e fuel n : ZMod p) = ∑ i ∈ range (n + 1), (n.choose i : ZMod p) ^ e := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [sumDMod]
  | succ fuel ih =>
    simp only [sumDMod]
    split_ifs with h0
    · subst h0; simp
    · have hn' : n / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp]; rwa [pow_succ] at hn
      simp only [ZMod.natCast_mod, Nat.cast_mul, pascalPowSum_eq _ _ _ _ he, ih (n / p) hn']
      have hsplit : n + 1 = (n / p) * p + (n % p + 1) := by
        have := Nat.div_add_mod n p; rw [mul_comm] at this; omega
      conv_rhs => rw [hsplit, sum_range_add]
      have hhead : ∑ i ∈ range ((n / p) * p), (n.choose i : ZMod p) ^ e =
          (∑ q ∈ range (n / p), ((n / p).choose q : ZMod p) ^ e) *
            (∑ j ∈ range (n % p + 1), ((n % p).choose j : ZMod p) ^ e) := by
        have h1 := sum_range_full_pow (p := p) 1 e n (n / p)
        simp only [pow_one] at h1
        rw [h1, sum_range_choose_truncate e (n % p) p he (Nat.mod_lt n hp)]
      have htail : ∑ j ∈ range (n % p + 1), (n.choose ((n / p) * p + j) : ZMod p) ^ e =
          (((n / p).choose (n / p) : ZMod p) ^ e) *
            (∑ j ∈ range (n % p + 1), ((n % p).choose j : ZMod p) ^ e) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hjlt : j < p := lt_of_lt_of_le (mem_range.mp hj) (Nat.mod_lt n hp)
        rw [choose_zmod_div_mod (p := p) n ((n / p) * p + j), mul_add_div_eq hjlt, mul_add_mod_eq hjlt,
          mul_pow, mul_comm]
      rw [hhead, htail, ← add_mul, ← sum_range_succ, mul_comm]

def sumNMod (p e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, m, r =>
    if r = 0 then 1
    else
      let md := m % p
      let rd := r % p
      let row := pascalRow p md
      let fullS := listPowSum p e (md + 1) row
      let partS := listPowSum p e (rd + 1) row
      let prev := if r / p = 0 then 0 else (sumNMod p e fuel (m / p) (r / p - 1) * fullS) % p
      let cur := (powMod p (chooseMod p fuel (m / p) (r / p)) e * partS) % p
      (prev + cur) % p

lemma sumNMod_eq {p : ℕ} [Fact p.Prime] (e fuel m r : ℕ) (he : 0 < e)
    (hrm : r ≤ m) (hm : m < p ^ fuel) :
    (sumNMod p e fuel m r : ZMod p) = ∑ i ∈ range (r + 1), (m.choose i : ZMod p) ^ e := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction fuel generalizing m r with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    have hr0 : r = 0 := by omega
    subst hm0 hr0; simp [sumNMod]
  | succ fuel ih =>
    simp only [sumNMod]
    by_cases h0 : r = 0
    · subst h0; simp
    · simp only [if_neg h0]
      have hm' : m / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp]; rwa [pow_succ] at hm
      have hrm' : r / p ≤ m / p := Nat.div_le_div_right hrm
      have hr' : r / p < p ^ fuel := lt_of_le_of_lt hrm' hm'
      have hsplit : r + 1 = (r / p) * p + (r % p + 1) := by
        have := Nat.div_add_mod r p; rw [mul_comm] at this; omega
      conv_rhs => rw [hsplit, sum_range_add]
      have hhead :
          ((if r / p = 0 then 0 else (sumNMod p e fuel (m / p) (r / p - 1) *
              listPowSum p e (m % p + 1) (pascalRow p (m % p))) % p : ℕ) : ZMod p) =
          ∑ i ∈ range ((r / p) * p), (m.choose i : ZMod p) ^ e := by
        split_ifs with hq0
        · simp [hq0]
        · have hsub : r / p - 1 + 1 = r / p := Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)
          have h1 := sum_range_full_pow (p := p) 1 e m (r / p)
          simp only [pow_one] at h1
          rw [h1, sum_range_choose_truncate e (m % p) p he (Nat.mod_lt m hp)]
          simp only [ZMod.natCast_mod, Nat.cast_mul, pascalPowSum_eq _ _ _ _ he,
            ih (m / p) (r / p - 1) ((Nat.sub_le (r / p) 1).trans hrm') hm', hsub]
      have htail :
          ((powMod p (chooseMod p fuel (m / p) (r / p)) e *
              listPowSum p e (r % p + 1) (pascalRow p (m % p)) : ℕ) : ZMod p) =
          ∑ j ∈ range (r % p + 1), (m.choose ((r / p) * p + j) : ZMod p) ^ e := by
        simp only [Nat.cast_mul, powMod_eq, chooseMod_eq fuel (m / p) (r / p) hm' hr',
          pascalPowSum_eq _ _ _ _ he]
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hjlt : j < p := lt_of_lt_of_le (mem_range.mp hj) (Nat.mod_lt r hp)
        rw [choose_zmod_div_mod (p := p) m ((r / p) * p + j), mul_add_div_eq hjlt, mul_add_mod_eq hjlt,
          mul_pow, mul_comm]
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, hhead, htail]

lemma pow_eq_pow_mod_pred {p : ℕ} [Fact p.Prime] (a : ZMod p) {l : ℕ}
    (hl : 0 < l) (hmod : 0 < l % (p - 1)) :
    a ^ l = a ^ (l % (p - 1)) := by
  by_cases ha : a = 0
  · subst ha; rw [zero_pow hl.ne', zero_pow hmod.ne']
  · conv_lhs => rw [← Nat.div_add_mod l (p - 1)]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

def checkExps (p fuel : ℕ) (es : List ℕ) (r : ℕ) : Bool :=
  let m := 3 * r + 1
  es.all fun e =>
    let n0 := sumNMod p e fuel m r
    let n1 := sumNMod p e fuel m (r + 1)
    let d0 := sumDMod p e fuel r
    let d1 := sumDMod p e fuel (r + 1)
    (n0 * d1) % p != (n1 * d0) % p

def checkWith (r lm6 p : ℕ) : Bool :=
  match p with
  | 7 => checkExps 7 7 [lm6] r
  | 13 => checkExps 13 5 [lm6, lm6 + 6] r
  | 19 => checkExps 19 5 [lm6, lm6 + 6, lm6 + 12] r
  | 31 => checkExps 31 4 [lm6, lm6 + 6, lm6 + 12, lm6 + 18, lm6 + 24] r
  | _ => false

lemma tie_false_of_checkExps {p fuel : ℕ} [Fact p.Prime] {es : List ℕ}
    {r l : ℕ} (hl : 0 < l) (he_pos : 0 < l % (p - 1))
    (he_mem : l % (p - 1) ∈ es) (hm_lt : 3 * r + 1 < p ^ fuel)
    (hchk : checkExps p fuel es r = true)
    (htie :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i) ^ l) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 1), (r.choose i) ^ l)) : False := by
  set e := l % (p - 1)
  have hcast :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i : ZMod p) ^ e) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i : ZMod p) ^ e) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i : ZMod p) ^ e) *
          (∑ i ∈ range (r + 1), (r.choose i : ZMod p) ^ e) := by
    have hZ := congrArg (fun x : ℕ => (x : ZMod p)) htie
    push_cast at hZ
    simpa only [pow_eq_pow_mod_pred _ hl he_pos] using hZ
  rw [← sumNMod_eq e fuel (3 * r + 1) r he_pos (by omega) hm_lt,
      ← sumDMod_eq e fuel (r + 1) he_pos (by omega),
      ← sumNMod_eq e fuel (3 * r + 1) (r + 1) he_pos (by omega) hm_lt,
      ← sumDMod_eq e fuel r he_pos (by omega)] at hcast
  have hmod_eq :
      (sumNMod p e fuel (3 * r + 1) r * sumDMod p e fuel (r + 1)) % p =
      (sumNMod p e fuel (3 * r + 1) (r + 1) * sumDMod p e fuel r) % p := by
    rw [← Nat.cast_mul, ← Nat.cast_mul] at hcast
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
  unfold checkExps at hchk
  have hall := List.all_eq_true.mp hchk e he_mem
  simp only [bne_iff_ne] at hall
  exact hall hmod_eq

lemma tie_false_of_checkWith {r l lm6 p : ℕ} (hl : 0 < l) (hlm : lm6 = 1 ∨ lm6 = 3)
    (hlmod : l % 6 = lm6) (hr_lt : r ≤ 100000) (hchk : checkWith r lm6 p = true)
    (htie :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i) ^ l) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 1), (r.choose i) ^ l)) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  unfold checkWith at hchk
  split at hchk
  · exact tie_false_of_checkExps (p := 7) (fuel := 7) hl (by omega)
      (by simp only [List.mem_singleton]; omega) (by omega) hchk htie
  · exact tie_false_of_checkExps (p := 13) (fuel := 5) hl (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega) hchk htie
  · exact tie_false_of_checkExps (p := 19) (fuel := 5) hl (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega) hchk htie
  · exact tie_false_of_checkExps (p := 31) (fuel := 4) hl (by omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega) hchk htie
  · cases hchk

/-! ## Section 2: Base-7 Lucas block killer for d = 6 and d = 7 -/

private lemma two_ne_zero_zmod7 : (2 : ZMod 7) ≠ 0 := by decide

lemma kill_block_mod7 (r l s qm qr : ℕ) (hl : 0 < l) (hl1 : l % 6 = 1)
    (hmq : (3 * r + 1) / 7 ^ s = qm) (hrq : r / 7 ^ s = qr) (hr1q : (r + 1) / 7 ^ s = qr)
    (hzero : (qm.choose qr : ZMod 7) = 0)
    (hsum : (∑ q ∈ range qr, (qm.choose q : ZMod 7)) ≠ 0)
    (htie :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i) ^ l) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 1), (r.choose i) ^ l)) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he1 : l % (7 - 1) = 1 := hl1
  have hcast :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i : ZMod 7)) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i : ZMod 7)) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i : ZMod 7)) *
          (∑ i ∈ range (r + 1), (r.choose i : ZMod 7)) := by
    have hZ := congrArg (fun x : ℕ => (x : ZMod 7)) htie
    push_cast at hZ
    simpa only [pow_eq_pow_mod_pred _ hl (by omega : 0 < l % (7 - 1)), he1, pow_one] using hZ
  have hD0 : (∑ i ∈ range (r + 1), (r.choose i : ZMod 7)) = (2 : ZMod 7) ^ r := by
    have := congrArg (fun x : ℕ => (x : ZMod 7)) (Nat.sum_range_choose r)
    simpa using this
  have hD1 : (∑ i ∈ range (r + 2), ((r + 1).choose i : ZMod 7)) = (2 : ZMod 7) ^ (r + 1) := by
    have := congrArg (fun x : ℕ => (x : ZMod 7)) (Nat.sum_range_choose (r + 1))
    simpa using this
  rw [hD0, hD1, pow_succ, sum_range_succ _ (r + 1)] at hcast
  have h2ne : (2 : ZMod 7) ≠ 0 := two_ne_zero_zmod7
  have h2rne : (2 : ZMod 7) ^ r ≠ 0 := pow_ne_zero r h2ne
  have hEq : (∑ i ∈ range (r + 1), ((3 * r + 1).choose i : ZMod 7)) =
      ((3 * r + 1).choose (r + 1) : ZMod 7) := by
    have hmul : ((∑ i ∈ range (r + 1), ((3 * r + 1).choose i : ZMod 7)) -
        ((3 * r + 1).choose (r + 1) : ZMod 7)) * (2 : ZMod 7) ^ r = 0 := by
      linear_combination hcast
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2rne)
  have hC0 : ((3 * r + 1).choose (r + 1) : ZMod 7) = 0 := by
    rw [choose_zmod_pow (p := 7) s (3 * r + 1) (r + 1), hmq, hr1q, hzero, zero_mul]
  have h7s : 0 < 7 ^ s := pow_pos (by decide : 0 < 7) s
  have hsplit : r + 1 = qr * 7 ^ s + (r % 7 ^ s + 1) := by
    have := Nat.div_add_mod r (7 ^ s); rw [mul_comm, hrq] at this; omega
  have hN_ne : (∑ i ∈ range (r + 1), ((3 * r + 1).choose i : ZMod 7)) ≠ 0 := by
    rw [hsplit, sum_range_add]
    have htail : ∑ j ∈ range (r % 7 ^ s + 1), ((3 * r + 1).choose (qr * 7 ^ s + j) : ZMod 7) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hjlt : j < 7 ^ s := lt_of_lt_of_le (mem_range.mp hj) (Nat.mod_lt r h7s)
      rw [choose_zmod_pow (p := 7) s (3 * r + 1) (qr * 7 ^ s + j), hmq, mul_add_div_eq hjlt, hzero, zero_mul]
    rw [htail, add_zero]
    have hhead := sum_range_full_pow (p := 7) s 1 (3 * r + 1) qr
    simp only [pow_one] at hhead
    have htrunc := sum_range_choose_truncate (p := 7) 1 ((3 * r + 1) % 7 ^ s) (7 ^ s) one_pos
      (Nat.mod_lt _ h7s)
    simp only [pow_one] at htrunc
    rw [hhead, hmq, htrunc]
    have hpow2 : (∑ j ∈ range ((3 * r + 1) % 7 ^ s + 1), (((3 * r + 1) % 7 ^ s).choose j : ZMod 7)) =
        (2 : ZMod 7) ^ ((3 * r + 1) % 7 ^ s) := by
      have := congrArg (fun x : ℕ => (x : ZMod 7)) (Nat.sum_range_choose ((3 * r + 1) % 7 ^ s))
      simpa using this
    rw [hpow2]
    exact mul_ne_zero hsum (pow_ne_zero _ h2ne)
  exact hN_ne (hEq.trans hC0)

/-! ## Section 3: Kernel-checked finite tables (193 rows + 3 block checks) -/

private lemma blk_37_zero : ((37 : ℕ).choose 12 : ZMod 7) = 0 := by
  rw [← pascalRow_getD 7 37 12]; decide

private lemma blk_37_sum : (∑ q ∈ range 12, ((37 : ℕ).choose q : ZMod 7)) ≠ 0 := by
  have h := pascalPowSum_eq 7 1 37 12 one_pos
  simp only [pow_one] at h
  rw [← h]; decide

private lemma blk_38_zero : ((38 : ℕ).choose 12 : ZMod 7) = 0 := by
  rw [← pascalRow_getD 7 38 12]; decide

private lemma blk_38_sum : (∑ q ∈ range 12, ((38 : ℕ).choose q : ZMod 7)) ≠ 0 := by
  have h := pascalPowSum_eq 7 1 38 12 one_pos
  simp only [pow_one] at h
  rw [← h]; decide

private lemma blk_16_zero : ((16 : ℕ).choose 5 : ZMod 7) = 0 := by
  rw [← pascalRow_getD 7 16 5]; decide

private lemma blk_16_sum : (∑ q ∈ range 5, ((16 : ℕ).choose q : ZMod 7)) ≠ 0 := by
  have h := pascalPowSum_eq 7 1 16 5 one_pos
  simp only [pow_one] at h
  rw [← h]; decide

private def d5Primes : List ℕ :=
  [13, 13, 13, 13, 7, 7, 7, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 31, 31,
   7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
   7, 7, 13, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
   19, 13, 13, 13, 19, 19, 19, 13, 19, 13, 13, 13, 13, 19, 13, 13, 13, 13, 7, 7,
   13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 7, 7, 7, 7, 7, 7, 13, 19,
   13, 19, 7, 7, 7, 19, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]

private def v7d2Primes : List ℕ := [13, 31, 13, 13]
private def v7d3Primes : List ℕ := [31, 7, 7, 7, 7, 7, 19, 19, 7, 7, 7, 7, 7]

private lemma check_v3_d3 : (List.range 13).all (fun j => checkWith (1108 + 2 * j) 1 7) = true := by
  decide

private lemma check_v3_d4_a : (List.range 20).all (fun j => checkWith (3322 + 2 * j) 1 7) = true := by
  decide

private lemma check_v3_d4_b : (List.range 20).all (fun j => checkWith (3362 + 2 * j) 1 7) = true := by
  decide

private lemma check_v3_d5_0 :
    (List.range 15).all (fun j => checkWith (9964 + 2 * j) 1 (d5Primes.getD j 0)) = true := by
  decide

private lemma check_v3_d5_1 :
    (List.range 15).all (fun j => checkWith (9994 + 2 * j) 1 (d5Primes.getD (15 + j) 0)) = true := by
  decide

private lemma check_v3_d5_2 :
    (List.range 15).all (fun j => checkWith (10024 + 2 * j) 1 (d5Primes.getD (30 + j) 0)) = true := by
  decide

private lemma check_v3_d5_3 :
    (List.range 15).all (fun j => checkWith (10054 + 2 * j) 1 (d5Primes.getD (45 + j) 0)) = true := by
  decide

private lemma check_v3_d5_4 :
    (List.range 15).all (fun j => checkWith (10084 + 2 * j) 1 (d5Primes.getD (60 + j) 0)) = true := by
  decide

private lemma check_v3_d5_5 :
    (List.range 15).all (fun j => checkWith (10114 + 2 * j) 1 (d5Primes.getD (75 + j) 0)) = true := by
  decide

private lemma check_v3_d5_6 :
    (List.range 15).all (fun j => checkWith (10144 + 2 * j) 1 (d5Primes.getD (90 + j) 0)) = true := by
  decide

private lemma check_v3_d5_7 :
    (List.range 16).all (fun j => checkWith (10174 + 2 * j) 1 (d5Primes.getD (105 + j) 0)) = true := by
  decide

private lemma check_v7_d1 : checkWith 9844 3 19 = true := by decide

private lemma check_v7_d2 :
    (List.range 4).all (fun j => checkWith (29530 + 2 * j) 3 (v7d2Primes.getD j 0)) = true := by
  decide

private lemma check_v7_d3 :
    (List.range 13).all (fun j => checkWith (88588 + 2 * j) 3 (v7d3Primes.getD j 0)) = true := by
  decide

private lemma check_v9_d1 : checkWith 88576 1 7 = true := by decide

/-! ## Section 4: Bounding `r` from `tie_log_window` for `600 < l ≤ 89000` -/

lemma row_bounds_of_log_window {l r : ℕ} (hl_lo : 600 < l) (hl_hi : l ≤ 89000)
    (hhi : 3 * l < 5 * (r + 1))
    (hw_lo : π ^ 2 * ((r : ℝ) + 1) < 2 * (l : ℝ) * log (9 * ((r : ℝ) + 1)))
    (hw_hi : 2 * (l : ℝ) * log (6 * ((r : ℝ) + 1)) < π ^ 2 * ((r : ℝ) + 2)) :
    500 < r ∧ r ≤ 265719 := by
  have hpi2_lo : (9.869 : ℝ) < π ^ 2 := by nlinarith only [pi_gt_d4, pi_pos]
  have hpi2_hi : π ^ 2 < (9.87 : ℝ) := by nlinarith only [pi_lt_d4, pi_pos]
  constructor
  · by_contra hr
    push Not at hr
    have hr360 : 360 ≤ r := by omega
    have hr360R : (360 : ℝ) ≤ r := by exact_mod_cast hr360
    have hr500R : (r : ℝ) ≤ 500 := by exact_mod_cast hr
    have hl601R : (601 : ℝ) ≤ l := by exact_mod_cast (show 601 ≤ l by omega)
    have hexp7 : exp 7 < 1097 := by
      have h1 : exp 1 < (2.7183 : ℝ) := by linarith [exp_one_lt_d9]
      have h7 : exp 7 = (exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h7]
      calc (exp 1) ^ 7 < (2.7183 : ℝ) ^ 7 := pow_lt_pow_left₀ h1 (exp_pos 1).le (by decide)
        _ < 1097 := by norm_num
    have hlog7 : (7 : ℝ) < log (6 * ((r : ℝ) + 1)) := by
      rw [← exp_lt_exp, exp_log (by positivity)]
      linarith
    have hL : (8414 : ℝ) < 2 * (l : ℝ) * log (6 * ((r : ℝ) + 1)) := by nlinarith
    have hR : π ^ 2 * ((r : ℝ) + 2) < 4955 := by nlinarith
    linarith
  · by_contra hr
    push Not at hr
    let n : ℝ := (r : ℝ) + 1
    have hn_ge : (265721 : ℝ) ≤ n := by
      have : (265720 : ℝ) ≤ r := by exact_mod_cast (show 265720 ≤ r by omega)
      unfold n; linarith
    have hl_le : (l : ℝ) ≤ 89000 := by exact_mod_cast hl_hi
    have hexp147 : (9 * 265721 : ℝ) ≤ exp (14.7 : ℝ) := by
      have h1 : (2.71828 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      have hsp : exp (14.7 : ℝ) = (exp 1) ^ 14 * exp (7 / 10) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
      have hf : (201 / 100 : ℝ) ≤ exp (7 / 10 : ℝ) := by
        have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one] at this
        norm_num at this; linarith
      have hp14 : (2.71828 : ℝ) ^ 14 ≤ (exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) h1 14
      rw [hsp]
      calc (9 * 265721 : ℝ) ≤ (2.71828 : ℝ) ^ 14 * (201 / 100) := by norm_num
        _ ≤ (exp 1) ^ 14 * exp (7 / 10) := mul_le_mul hp14 hf (by norm_num) (by positivity)
    have hlog0 : log (9 * 265721) ≤ (14.7 : ℝ) := by
      rw [← exp_le_exp, exp_log (by norm_num)]; exact hexp147
    have hlogn : log (9 * n) ≤ 13.7 + n / 265721 := by
      rw [show 9 * n = (9 * 265721) * (n / 265721) by ring,
          log_mul (by norm_num) (by positivity)]
      have hsub := log_le_sub_one_of_pos (show 0 < n / 265721 by positivity)
      linarith
    have hlog_pos : 0 ≤ 13.7 + n / 265721 := by positivity
    have hR : 2 * (l : ℝ) * log (9 * n) ≤ 178000 * (13.7 + n / 265721) := by
      have h1 : 2 * (l : ℝ) * log (9 * n) ≤ 2 * (l : ℝ) * (13.7 + n / 265721) :=
        mul_le_mul_of_nonneg_left hlogn (by positivity)
      have h2 : 2 * (l : ℝ) * (13.7 + n / 265721) ≤ 178000 * (13.7 + n / 265721) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_pos
      linarith
    have hL : (9.869 : ℝ) * n < π ^ 2 * n := mul_lt_mul_of_pos_right hpi2_lo (by linarith)
    have hcontra : 178000 * (13.7 + n / 265721) ≤ 9.869 * n := by linarith
    have hw_lo' : π ^ 2 * n < 2 * (l : ℝ) * log (9 * n) := hw_lo
    linarith

private lemma cutoff_v3_d5 {l r : ℕ} (hp : 0 < l) (hl1 : l % 6 = 1) (heven : Even r)
    (hr_lo : 41 * 3 ^ 5 ≤ r) (hr_hi : r < 42 * 3 ^ 5)
    (htie :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i) ^ l) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 1), (r.choose i) ^ l)) : False := by
  obtain ⟨h, hr_even⟩ := heven
  by_cases h0 : r < 9994
  · have hchk := List.all_eq_true.mp check_v3_d5_0 ((r - 9964) / 2) (List.mem_range.mpr (by omega))
    rw [show 9964 + 2 * ((r - 9964) / 2) = r by omega] at hchk
    exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
  · by_cases h1 : r < 10024
    · have hchk := List.all_eq_true.mp check_v3_d5_1 ((r - 9994) / 2) (List.mem_range.mpr (by omega))
      rw [show 9994 + 2 * ((r - 9994) / 2) = r by omega] at hchk
      exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
    · by_cases h2 : r < 10054
      · have hchk := List.all_eq_true.mp check_v3_d5_2 ((r - 10024) / 2) (List.mem_range.mpr (by omega))
        rw [show 10024 + 2 * ((r - 10024) / 2) = r by omega] at hchk
        exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
      · by_cases h3 : r < 10084
        · have hchk := List.all_eq_true.mp check_v3_d5_3 ((r - 10054) / 2) (List.mem_range.mpr (by omega))
          rw [show 10054 + 2 * ((r - 10054) / 2) = r by omega] at hchk
          exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
        · by_cases h4 : r < 10114
          · have hchk := List.all_eq_true.mp check_v3_d5_4 ((r - 10084) / 2) (List.mem_range.mpr (by omega))
            rw [show 10084 + 2 * ((r - 10084) / 2) = r by omega] at hchk
            exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
          · by_cases h5 : r < 10144
            · have hchk := List.all_eq_true.mp check_v3_d5_5 ((r - 10114) / 2) (List.mem_range.mpr (by omega))
              rw [show 10114 + 2 * ((r - 10114) / 2) = r by omega] at hchk
              exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
            · by_cases h6 : r < 10174
              · have hchk := List.all_eq_true.mp check_v3_d5_6 ((r - 10144) / 2) (List.mem_range.mpr (by omega))
                rw [show 10144 + 2 * ((r - 10144) / 2) = r by omega] at hchk
                exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
              · have hchk := List.all_eq_true.mp check_v3_d5_7 ((r - 10174) / 2) (List.mem_range.mpr (by omega))
                rw [show 10174 + 2 * ((r - 10174) / 2) = r by omega] at hchk
                exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie

lemma cutoff_cases {l r v a n b : ℕ} (hp : 0 < l) (hr500 : 500 < r) (hr_ub : r ≤ 265719)
    (heven : Even r) (hodd : Odd l) (hv3 : 3 ≤ v) (hvmod : v % 6 + l % 6 = 4)
    (hn_lo : (3 * ((3 ^ v - 1) / 2) + 2) * 3 ^ a ≤ n)
    (hn_hi : n < (3 * ((3 ^ v - 1) / 2) + 2 + 1) * 3 ^ a)
    (hnb_lo : n * 3 ^ b ≤ 3 * r + 1) (hnb_hi : 3 * r + 1 < (n + 1) * 3 ^ b)
    (htie :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i) ^ l) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 1), (r.choose i) ^ l)) : False := by
  set P := 3 * ((3 ^ v - 1) / 2) + 2
  set D := a + b
  have hD_lo : P * 3 ^ D ≤ 3 * r + 1 := by
    rw [show D = a + b from rfl, pow_add, ← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right (3 ^ b) hn_lo) hnb_lo
  have hD_hi : 3 * r + 1 < (P + 1) * 3 ^ D := by
    rw [show D = a + b from rfl, pow_add, ← mul_assoc]
    have h1 : n + 1 ≤ (P + 1) * 3 ^ a := hn_hi
    exact lt_of_lt_of_le hnb_hi (Nat.mul_le_mul_right (3 ^ b) h1)
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    rw [hD0, pow_zero, mul_one] at hD_lo hD_hi
    have : 3 * r + 1 = P := by omega
    omega
  set d := D - 1
  have hD_eq : D = d + 1 := by omega
  rw [hD_eq, pow_succ, ← mul_assoc] at hD_lo hD_hi
  have hr_lo : P * 3 ^ d ≤ r := by omega
  have hr_hi : r < (P + 1) * 3 ^ d := by omega
  have hP_le : P ≤ r := le_trans (Nat.le_mul_of_pos_right P (pow_pos (by decide : 0 < 3) d)) hr_lo
  have hv_lt13 : v < 13 := by
    by_contra hv13
    have h3 : 3 ^ 13 ≤ 3 ^ v := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have hPbig : 2391485 ≤ P := by omega
    omega
  have hv_mod : (v % 6 = 3 ∧ l % 6 = 1) ∨ (v % 6 = 1 ∧ l % 6 = 3) := by
    obtain ⟨z, hz⟩ := hodd; omega
  have hv_cases : v = 3 ∨ v = 7 ∨ v = 9 := by omega
  obtain ⟨h, hr_even⟩ := heven
  rcases hv_cases with rfl | rfl | rfl
  · have hl1 : l % 6 = 1 := by omega
    have hP41 : P = 41 := by norm_num [P]
    rw [hP41] at hr_lo hr_hi
    have hd_lt8 : d < 8 := by
      by_contra hd8
      have hpow : 3 ^ 8 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    have hd_ge3 : 3 ≤ d := by
      by_contra hd2
      have hpow : 3 ^ d ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    have hd_cases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases hd_cases with hd | hd | hd | hd | hd
    · rw [hd] at hr_lo hr_hi
      have hchk := List.all_eq_true.mp check_v3_d3 ((r - 1108) / 2) (List.mem_range.mpr (by omega))
      rw [show 1108 + 2 * ((r - 1108) / 2) = r by omega] at hchk
      exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
    · rw [hd] at hr_lo hr_hi
      by_cases hmid : r < 3362
      · have hchk := List.all_eq_true.mp check_v3_d4_a ((r - 3322) / 2) (List.mem_range.mpr (by omega))
        rw [show 3322 + 2 * ((r - 3322) / 2) = r by omega] at hchk
        exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
      · have hchk := List.all_eq_true.mp check_v3_d4_b ((r - 3362) / 2) (List.mem_range.mpr (by omega))
        rw [show 3362 + 2 * ((r - 3362) / 2) = r by omega] at hchk
        exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) hchk htie
    · rw [hd] at hr_lo hr_hi
      exact cutoff_v3_d5 hp hl1 ⟨h, hr_even⟩ hr_lo hr_hi htie
    · rw [hd] at hr_lo hr_hi
      by_cases hq37 : (3 * r + 1) / 7 ^ 4 = 37
      · exact kill_block_mod7 r l 4 37 12 hp hl1 hq37 (by omega) (by omega) blk_37_zero blk_37_sum htie
      · exact kill_block_mod7 r l 4 38 12 hp hl1 (by omega) (by omega) (by omega) blk_38_zero blk_38_sum htie
    · rw [hd] at hr_lo hr_hi
      exact kill_block_mod7 r l 5 16 5 hp hl1 (by omega) (by omega) (by omega) blk_16_zero blk_16_sum htie
  · have hl3 : l % 6 = 3 := by omega
    have hP3281 : P = 3281 := by norm_num [P]
    rw [hP3281] at hr_lo hr_hi
    have hd_lt4 : d < 4 := by
      by_contra hd4
      have hpow : 3 ^ 4 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with hd | hd | hd | hd
    · rw [hd] at hr_lo hr_hi; omega
    · rw [hd] at hr_lo hr_hi
      have hr9844 : r = 9844 := by omega
      subst hr9844
      exact tie_false_of_checkWith hp (Or.inr rfl) hl3 (by omega) check_v7_d1 htie
    · rw [hd] at hr_lo hr_hi
      have hchk := List.all_eq_true.mp check_v7_d2 ((r - 29530) / 2) (List.mem_range.mpr (by omega))
      rw [show 29530 + 2 * ((r - 29530) / 2) = r by omega] at hchk
      exact tie_false_of_checkWith hp (Or.inr rfl) hl3 (by omega) hchk htie
    · rw [hd] at hr_lo hr_hi
      have hchk := List.all_eq_true.mp check_v7_d3 ((r - 88588) / 2) (List.mem_range.mpr (by omega))
      rw [show 88588 + 2 * ((r - 88588) / 2) = r by omega] at hchk
      exact tie_false_of_checkWith hp (Or.inr rfl) hl3 (by omega) hchk htie
  · have hl1 : l % 6 = 1 := by omega
    have hP29525 : P = 29525 := by norm_num [P]
    rw [hP29525] at hr_lo hr_hi
    have hd_lt2 : d < 2 := by
      by_contra hd2
      have hpow : 3 ^ 2 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with hd | hd
    · rw [hd] at hr_lo hr_hi; omega
    · rw [hd] at hr_lo hr_hi
      have hr88576 : r = 88576 := by omega
      subst hr88576
      exact tie_false_of_checkWith hp (Or.inl rfl) hl1 (by omega) check_v9_d1 htie

end Cutoff89k

theorem OMA.solution :
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  open Finset Cutoff89k OMA.S_arxiv_2604_14639 in
  intro l m r s hl hl89 hp hw hm hr hr' hs hs' hrs hcond heq
  obtain ⟨hmr, hsr, heven, hodd, _hlo, hhi, hw_lo, hw_hi, _hband,
    v, _hv_mem, hv3, hvmod, a, _ha_mem, n, hn_mem, ⟨b, _hb_mem, hnb_lo, hnb_hi⟩, _hl_eq⟩ := hcond
  subst hmr hsr
  have htie :
      (∑ i ∈ range (r + 1), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 2), ((r + 1).choose i) ^ l) =
        (∑ i ∈ range (r + 2), ((3 * r + 1).choose i) ^ l) *
          (∑ i ∈ range (r + 1), (r.choose i) ^ l) := by
    have hD1 : (0 : ℝ) < ∑ i ∈ range (r + 1), ((r.choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
      OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l r
    have hD2 : (0 : ℝ) < ∑ i ∈ range (r + 2), (((r + 1).choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
      OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l (r + 1)
    have h' := heq
    unfold x at h'
    rw [div_eq_div_iff hD1.ne' hD2.ne'] at h'
    simp only [one_pow, mul_one] at h'
    exact_mod_cast h'
  obtain ⟨hr500, hr_ub⟩ := row_bounds_of_log_window hl hl89 hhi hw_lo hw_hi
  obtain ⟨hn_lo, hn_hi⟩ := mem_Ico.mp hn_mem
  exact cutoff_cases hp hr500 hr_ub heven hodd hv3 hvmod hn_lo hn_hi hnb_lo hnb_hi htie
