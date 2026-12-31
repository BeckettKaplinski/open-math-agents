import OMAReductions.R_oeis_a242222_R1
import Mathlib

-- Credit: @kumagi

namespace OMA.R_oeis_a242222_R1_H1_R1

open OMA.S_oeis_a242222

/-!
Sun, Notes on primitive roots modulo primes, Conjecture 3.10(i) and
Remark 3.10, reports a computation for this range. We sharpen the
finite search by isolating the large least witnesses. The thirteen
exact minima below are kernel checked independently of the search.
Only H2 is left, and it uses just natural number arithmetic.
-/

/-- The thirteen exceptional pairs (p, least q). -/
def H1 : Prop :=
  ∀ t ∈ ([(12517849,211),
      (19608601,193),
      (25938001,193),
      (27274321,197),
      (38320081,211),
      (47752321,233),
      (48060421,191),
      (59035591,193),
      (65982841,251),
      (73892011,191),
      (79568191,191),
      (90085381,197),
      (94293361,191)] : List (ℕ × ℕ)),
    t.1.Prime ∧ t.2.Prime ∧ t.2 ≤ (t.1+1)/2 ∧
    IsPrimitiveRoot (harmonicMod t.1 t.2) (t.1-1) ∧
    ∀ u : ℕ, u.Prime → u < t.2 → ¬ IsPrimitiveRoot (harmonicMod t.1 u) (t.1-1)

/-- A smaller finite search for every other prime in the range.
Here a is the numerator over the common denominator (q-1)!.
The 27 squaring steps suffice up to 10^8. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p < 100000000 → p ∉ [12517849,19608601,25938001,27274321,38320081,47752321,48060421,59035591,65982841,73892011,79568191,90085381,94293361] →
    ∃ q : ℕ, q.Prime ∧ q ≤ min 181 ((p+1)/2) ∧
      let d := (q-1).factorial
      let a := ((List.range (q-1)).map fun i => d / (i+1)).sum
      let pow := fun (x : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 1) (fun _ f k => (f (k/2) ^ 2 * x ^ (k%2)) % p) 27
      a % p ≠ 0 ∧ ∀ r ∈ (p-1).primeFactorsList,
        pow a ((p-1)/r) % p ≠ pow d ((p-1)/r) % p

lemma pow_spec (p x t k : ℕ) (h : k < 2^t) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f j => (f (j/2) ^ 2 * x ^ (j%2)) % p) t k : ℕ) : ZMod p) =
      (x : ZMod p)^k := by
  induction t generalizing k with
  | zero =>
    have hk : k = 0 := by simp at h; omega
    subst k
    simp
  | succ t ih =>
    rw [pow_succ] at h
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ (by omega : k/2 < 2^t)]
    rw [← pow_mul, ← pow_add, show k/2 * 2 + k%2 = k by omega]

lemma rescale {p q : ℕ} (hp : p.Prime) (lt : q < p) :
    let d := (q-1).factorial
    let a := ((List.range (q-1)).map fun i => d / (i+1)).sum
    (a : ZMod p) = (d : ZMod p) * harmonicMod p q ∧ (d : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro d a
  refine ⟨?_, by rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]; omega⟩
  have he : Finset.Ioo 0 q = (Finset.range (q-1)).image (fun i => i+1) := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨k-1,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩; omega
  have ha : a = ∑ i ∈ Finset.range (q-1), d / (i+1) := by
    simpa only [List.toFinset_range] using
      (List.sum_toFinset (fun i => d / (i+1)) (List.nodup_range (n := q-1))).symm
  rw [ha, Nat.cast_sum, harmonicMod, he, Finset.sum_image (by
    intro i _ j _ e; exact Nat.add_right_cancel e), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := Finset.mem_range.mp hi
  have nd : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [Nat.cast_div (Nat.dvd_factorial (by omega) h) nd, div_eq_mul_inv]

lemma lucas_test (p x : ℕ) (small : p < 100000000) (big : 1 < p)
    (test :
      let pow := Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 1) (fun _ f k => (f (k/2) ^ 2 * x ^ (k%2)) % p) 27
      pow (p-1) % p = 1 % p ∧ ∀ r ∈ (p-1).primeFactorsList,
        pow ((p-1)/r) % p ≠ 1 % p) :
    p.Prime ∧ IsPrimitiveRoot (x : ZMod p) (p-1) := by
  let pow := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 1) (fun _ f k => (f (k/2) ^ 2 * x ^ (k%2)) % p) 27
  have spec (k : ℕ) (hk : k < 2^27) :
      (x : ZMod p)^k = 1 ↔ pow k % p = 1 % p := by
    rw [← pow_spec p x 27 k hk, ← Nat.cast_one (R := ZMod p)]
    exact ZMod.natCast_eq_natCast_iff _ _ _
  have eq := (spec (p-1) (by omega)).mpr test.1
  have ne : ∀ r : ℕ, r.Prime → r ∣ p-1 → (x : ZMod p)^((p-1)/r) ≠ 1 := by
    intro r hr hd
    have := Nat.div_le_self (p-1) r
    exact mt (spec _ (by omega)).mp (test.2 r ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hr,hd⟩))
  exact ⟨lucas_primality _ _ eq ne, IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_of_pow_and_pow_div_prime (by omega) eq ne)⟩

/-- A rejected exponent in one prime-index subgroup suffices to
exclude a candidate, even without knowing its exact order. -/
lemma obstruction {p q : ℕ} (hp : p.Prime) (h : q < p) (big : 5 < p)
    (small : p < 100000000)
    (test :
      let d := (q-1).factorial
      let a := ((List.range (q-1)).map fun i => d / (i+1)).sum
      let pow := fun (x : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 1) (fun _ f k => (f (k/2) ^ 2 * x ^ (k%2)) % p) 27
      ∃ r ∈ (p-1).primeFactorsList, pow a ((p-1)/r) = pow d ((p-1)/r)) :
    ¬ IsPrimitiveRoot (harmonicMod p q) (p-1) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨r,hr,eq⟩ := test
  have pr := ((Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).mp hr).1
  have hlt : (p-1)/r < p-1 := Nat.div_lt_self (by omega) pr.one_lt
  have hpos : 0 < (p-1)/r := Nat.div_pos
    (Nat.le_of_dvd (by omega) ((Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).mp hr).2) pr.pos
  have eq' := congrArg (fun n : ℕ => (n : ZMod p)) eq
  dsimp only at eq'
  rw [pow_spec _ _ _ _ (by omega), pow_spec _ _ _ _ (by omega), (rescale hp h).1, mul_pow] at eq'
  have root := mul_left_cancel₀ (pow_ne_zero ((p-1)/r) (rescale hp h).2)
    (eq'.trans (mul_one _).symm)
  intro prim
  exact hlt.not_ge (Nat.le_of_dvd hpos (prim.dvd_of_pow_eq_one _ root))

lemma certificate (p q x : ℕ) (big : 5 < p) (small : p < 100000000)
    (hq : q.Prime) (limit : q ≤ (p+1)/2)
    (lucas :
      let pow := Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 1) (fun _ f k => (f (k/2) ^ 2 * x ^ (k%2)) % p) 27
      pow (p-1) % p = 1 % p ∧ ∀ r ∈ (p-1).primeFactorsList,
        pow ((p-1)/r) % p ≠ 1 % p)
    (eq :
      let d := (q-1).factorial
      ((List.range (q-1)).map fun i => d / (i+1)).sum ≡ d*x [MOD p])
    (fail : ∀ u ∈ List.range q, Nat.Prime u →
      let d := (u-1).factorial
      let a := ((List.range (u-1)).map fun i => d / (i+1)).sum
      let pow := fun (z : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun _ => 1) (fun _ f k => (f (k/2) ^ 2 * z ^ (k%2)) % p) 27
      ∃ r ∈ (p-1).primeFactorsList, pow a ((p-1)/r) = pow d ((p-1)/r)) :
    p.Prime ∧ q.Prime ∧ q ≤ (p+1)/2 ∧ IsPrimitiveRoot (harmonicMod p q) (p-1) ∧
      ∀ u : ℕ, u.Prime → u < q → ¬ IsPrimitiveRoot (harmonicMod p u) (p-1) := by
  obtain ⟨hp,hx⟩ := lucas_test p x small (by omega) lucas
  let : Fact p.Prime := ⟨hp⟩
  have scale := rescale (q := q) hp (by omega)
  have he : harmonicMod p q = (x : ZMod p) := by
    apply mul_left_cancel₀ scale.2
    rw [← scale.1]
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
    rw [Nat.cast_mul] at hh
    exact hh
  refine ⟨hp,hq,limit,he.symm ▸ hx,?_⟩
  intro u hu lt
  exact obstruction hp (by omega) big small (fail u (List.mem_range.mpr lt) hu)

set_option maxRecDepth 6000 in
lemma least_12517849 :
    Nat.Prime 12517849 ∧ Nat.Prime 211 ∧ 211 ≤ (12517849+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 12517849 211) (12517849-1) ∧
    ∀ u : ℕ, u.Prime → u < 211 → ¬ IsPrimitiveRoot (harmonicMod 12517849 u) (12517849-1) := by
  apply certificate 12517849 211 1074737 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_19608601 :
    Nat.Prime 19608601 ∧ Nat.Prime 193 ∧ 193 ≤ (19608601+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 19608601 193) (19608601-1) ∧
    ∀ u : ℕ, u.Prime → u < 193 → ¬ IsPrimitiveRoot (harmonicMod 19608601 u) (19608601-1) := by
  apply certificate 19608601 193 6990660 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_25938001 :
    Nat.Prime 25938001 ∧ Nat.Prime 193 ∧ 193 ≤ (25938001+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 25938001 193) (25938001-1) ∧
    ∀ u : ℕ, u.Prime → u < 193 → ¬ IsPrimitiveRoot (harmonicMod 25938001 u) (25938001-1) := by
  apply certificate 25938001 193 21786582 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_27274321 :
    Nat.Prime 27274321 ∧ Nat.Prime 197 ∧ 197 ≤ (27274321+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 27274321 197) (27274321-1) ∧
    ∀ u : ℕ, u.Prime → u < 197 → ¬ IsPrimitiveRoot (harmonicMod 27274321 u) (27274321-1) := by
  apply certificate 27274321 197 12820724 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_38320081 :
    Nat.Prime 38320081 ∧ Nat.Prime 211 ∧ 211 ≤ (38320081+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 38320081 211) (38320081-1) ∧
    ∀ u : ℕ, u.Prime → u < 211 → ¬ IsPrimitiveRoot (harmonicMod 38320081 u) (38320081-1) := by
  apply certificate 38320081 211 12938486 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_47752321 :
    Nat.Prime 47752321 ∧ Nat.Prime 233 ∧ 233 ≤ (47752321+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 47752321 233) (47752321-1) ∧
    ∀ u : ℕ, u.Prime → u < 233 → ¬ IsPrimitiveRoot (harmonicMod 47752321 u) (47752321-1) := by
  apply certificate 47752321 233 7489266 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_48060421 :
    Nat.Prime 48060421 ∧ Nat.Prime 191 ∧ 191 ≤ (48060421+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 48060421 191) (48060421-1) ∧
    ∀ u : ℕ, u.Prime → u < 191 → ¬ IsPrimitiveRoot (harmonicMod 48060421 u) (48060421-1) := by
  apply certificate 48060421 191 11416804 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_59035591 :
    Nat.Prime 59035591 ∧ Nat.Prime 193 ∧ 193 ≤ (59035591+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 59035591 193) (59035591-1) ∧
    ∀ u : ℕ, u.Prime → u < 193 → ¬ IsPrimitiveRoot (harmonicMod 59035591 u) (59035591-1) := by
  apply certificate 59035591 193 41258113 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_65982841 :
    Nat.Prime 65982841 ∧ Nat.Prime 251 ∧ 251 ≤ (65982841+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 65982841 251) (65982841-1) ∧
    ∀ u : ℕ, u.Prime → u < 251 → ¬ IsPrimitiveRoot (harmonicMod 65982841 u) (65982841-1) := by
  apply certificate 65982841 251 23980263 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_73892011 :
    Nat.Prime 73892011 ∧ Nat.Prime 191 ∧ 191 ≤ (73892011+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 73892011 191) (73892011-1) ∧
    ∀ u : ℕ, u.Prime → u < 191 → ¬ IsPrimitiveRoot (harmonicMod 73892011 u) (73892011-1) := by
  apply certificate 73892011 191 69677624 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_79568191 :
    Nat.Prime 79568191 ∧ Nat.Prime 191 ∧ 191 ≤ (79568191+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 79568191 191) (79568191-1) ∧
    ∀ u : ℕ, u.Prime → u < 191 → ¬ IsPrimitiveRoot (harmonicMod 79568191 u) (79568191-1) := by
  apply certificate 79568191 191 60584870 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_90085381 :
    Nat.Prime 90085381 ∧ Nat.Prime 197 ∧ 197 ≤ (90085381+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 90085381 197) (90085381-1) ∧
    ∀ u : ℕ, u.Prime → u < 197 → ¬ IsPrimitiveRoot (harmonicMod 90085381 u) (90085381-1) := by
  apply certificate 90085381 197 69550515 <;> decide +kernel

set_option maxRecDepth 6000 in
lemma least_94293361 :
    Nat.Prime 94293361 ∧ Nat.Prime 191 ∧ 191 ≤ (94293361+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 94293361 191) (94293361-1) ∧
    ∀ u : ℕ, u.Prime → u < 191 → ¬ IsPrimitiveRoot (harmonicMod 94293361 u) (94293361-1) := by
  apply certificate 94293361 191 83708317 <;> decide +kernel

theorem exceptions : H1 := by
  unfold H1
  simp only [List.forall_mem_cons]
  exact ⟨least_12517849,
    least_19608601,
    least_25938001,
    least_27274321,
    least_38320081,
    least_47752321,
    least_48060421,
    least_59035591,
    least_65982841,
    least_73892011,
    least_79568191,
    least_90085381,
    least_94293361,by simp⟩

lemma small_case (check : H2) (p : ℕ) (hp : p.Prime) (big : 5 < p)
    (small : p < 100000000) (outside : p ∉ [12517849,19608601,25938001,27274321,38320081,47752321,48060421,59035591,65982841,73892011,79568191,90085381,94293361]) :
    ∃ q : ℕ, q.Prime ∧ q ≤ min 181 ((p+1)/2) ∧ IsPrimitiveRoot (harmonicMod p q) (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq,limit,nz,test⟩ := check p hp big small outside
  have le := (le_min_iff.mp limit).2
  have scale := rescale (q := q) hp (by omega)
  refine ⟨q,hq,limit,IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  have hn : harmonicMod p q ≠ 0 := by
    intro zero
    have bad := scale.1
    rw [zero, mul_zero, ZMod.natCast_eq_zero_iff] at bad
    exact nz (Nat.mod_eq_zero_of_dvd bad)
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hn)
  intro r hr hd eq
  apply test r ((Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).mpr ⟨hr,hd⟩)
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  have := Nat.div_le_self (p-1) r
  rw [pow_spec _ _ _ _ (by omega), pow_spec _ _ _ _ (by omega), scale.1, mul_pow, eq, mul_one]

theorem main : H1 → H2 → OMA.R_oeis_a242222_R1.H1 := by
  intro exc check p hp big small
  by_cases mem : p ∈ [12517849,19608601,25938001,27274321,38320081,47752321,48060421,59035591,65982841,73892011,79568191,90085381,94293361]
  · change p ∈ ([(12517849,211),
      (19608601,193),
      (25938001,193),
      (27274321,197),
      (38320081,211),
      (47752321,233),
      (48060421,191),
      (59035591,193),
      (65982841,251),
      (73892011,191),
      (79568191,191),
      (90085381,197),
      (94293361,191)] : List (ℕ × ℕ)).map Prod.fst at mem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    have h := exc t ht
    exact ⟨t.2,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · obtain ⟨q,hq,limit,ok⟩ := small_case check p hp big small mem
    exact ⟨q,hq,(le_min_iff.mp limit).2,ok⟩

-- The remaining bound of 181 cannot be lowered either.
set_option maxRecDepth 6000 in
lemma least_50780311 :
    Nat.Prime 50780311 ∧ Nat.Prime 181 ∧ 181 ≤ (50780311+1)/2 ∧
    IsPrimitiveRoot (harmonicMod 50780311 181) (50780311-1) ∧
    ∀ u : ℕ, u.Prime → u < 181 → ¬ IsPrimitiveRoot (harmonicMod 50780311 u) (50780311-1) := by
  apply certificate 50780311 181 42483537 <;> decide +kernel

theorem lower_bound (B : ℕ) (h : ∀ p : ℕ, p.Prime → 5 < p → p < 100000000 →
    ∃ q : ℕ, q.Prime ∧ q ≤ min B ((p+1)/2) ∧ IsPrimitiveRoot (harmonicMod p q) (p-1)) :
    251 ≤ B := by
  obtain ⟨q,hq,lim,ok⟩ := h 65982841 least_65982841.1 (by decide) (by decide)
  have low : 251 ≤ q := le_of_not_gt fun lt => least_65982841.2.2.2.2 q hq lt ok
  exact low.trans (le_min_iff.mp lim).1

/-- The lower bound is unconditional. The matching upper bound still
requires the finite natural-number check H2. -/
theorem sharp (check : H2) :
    IsLeast {B : ℕ | ∀ p : ℕ, p.Prime → 5 < p → p < 100000000 →
      ∃ q : ℕ, q.Prime ∧ q ≤ min B ((p+1)/2) ∧ IsPrimitiveRoot (harmonicMod p q) (p-1)} 251 := by
  refine ⟨?_, fun B h => lower_bound B h⟩
  intro p hp big small
  by_cases mem : p ∈ [12517849,19608601,25938001,27274321,38320081,47752321,48060421,59035591,65982841,73892011,79568191,90085381,94293361]
  · let L : List (ℕ × ℕ) := [(12517849,211),
      (19608601,193),
      (25938001,193),
      (27274321,197),
      (38320081,211),
      (47752321,233),
      (48060421,191),
      (59035591,193),
      (65982841,251),
      (73892011,191),
      (79568191,191),
      (90085381,197),
      (94293361,191)]
    change p ∈ L.map Prod.fst at mem
    have bound : ∀ t ∈ L, t.2 ≤ 251 := by unfold L; decide
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    have h := exceptions t ht
    exact ⟨t.2,h.2.1,le_min (bound _ ht) h.2.2.1,h.2.2.2.1⟩
  · obtain ⟨q,hq,limit,ok⟩ := small_case check p hp big small mem
    exact ⟨q,hq,by omega,ok⟩



end OMA.R_oeis_a242222_R1_H1_R1
