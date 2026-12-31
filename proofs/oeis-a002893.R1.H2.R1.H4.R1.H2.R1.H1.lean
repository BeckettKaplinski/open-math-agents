import OMAReductions.R_oeis_a002893_R1_H2_R1_H4_R1_H2_R1

-- Credit: @BAIPIAOKER (OpenAI Codex)
-- Credit: @damred for the preceding cluster certificate and verifier, adapted here.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397126
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/54766ae9b5af834e72a673091127045565769d47/proofs/oeis-a002893.R1.H2.R1.H4.R1.H1.R1.H1.lean
-- Source: https://oeis.org/A002893
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285704
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396746
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397020

/-!
# Irreducibility of Sun's polynomials in every even degree from 10002 to 11000

This includes the degrees permitted as exceptions in the statement.
We adapt the monic reciprocal and lifting argument in @damred's preceding
odd-degree proof, with the binary bound of @teamwong111 and the Lucas
methods credited there. All numerical certificates here are new.

Write n = a*p + b. With 2*b < p, first reduce the reciprocal P_n modulo
P_a at precision p^2. Lucas forces a common p. For a > 1 the integer witness packs
the inverse of the normalized remainder in F_p[X]/(P_a), in descending
coefficient order. For a = 1 the evaluation includes two denominator products.
The test multiplies back to p modulo p^2, avoiding
any division by a nonunit in a quotient ring.

If a factor of degree below p met the P_a cluster, its complement would
meet the same cluster by multiplicity p. The lifted identity excludes this,
so the small factor has degree at most b. Iterate until the largest power
of two dividing n is greater than the remaining bound. No additional root tests
are needed for this even interval.
-/
open Polynomial Finset
namespace SunEven11000

/-! A lifting obstruction for a whole cluster of modular factors at once.

If a monic polynomial P reduces to F^p G and F divides UP - p modulo p²,
no irreducible factor of F modulo p can divide both factors in P = A B.
An A of degree less than p must then be supported entirely on G. -/

noncomputable def red (p : ℕ) (A : ℤ[X]) := A.map (Int.castRingHom (ZMod p))

@[simp] lemma red_mul (p : ℕ) (A B : ℤ[X]) :
    red p (A * B) = red p A * red p B := Polynomial.map_mul _
@[simp] lemma red_add (p : ℕ) (A B : ℤ[X]) :
    red p (A + B) = red p A + red p B := Polynomial.map_add _
@[simp] lemma red_sub (p : ℕ) (A B : ℤ[X]) :
    red p (A - B) = red p A - red p B := Polynomial.map_sub _
@[simp] lemma red_one (p : ℕ) : red p 1 = 1 := Polynomial.map_one _
@[simp] lemma red_p (p : ℕ) : red p (C (p : ℤ)) = 0 := by
  simp [red]

lemma red_surj (p : ℕ) : Function.Surjective (red p) := by
  exact Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective

lemma red_zero {p : ℕ} {P : ℤ[X]} (h : red p P = 0) : C (p : ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have he := congrArg (fun A => Polynomial.coeff A i) h
  simp only [red, coeff_map, Int.coe_castRingHom, coeff_zero] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he

lemma red_factor {p : ℕ} {F P : ℤ[X]} (h : red p F ∣ red p P) :
    ∃ U V : ℤ[X], P = F * U + C (p : ℤ) * V := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨U, rfl⟩ := red_surj p u
  obtain ⟨V, hV⟩ := red_zero (p:=p) (P:=P - F*U) (by simp [hu])
  exact ⟨U, V, by rw [← hV]; ring⟩

lemma red_prod {p : ℕ} {R A B : ℤ[X]} (hA : red p R ∣ red p A)
    (hB : red p R ∣ red p B) :
    ∃ S T W : ℤ[X], A*B = R^2*S + C (p : ℤ)*R*T + C (p : ℤ)^2*W := by
  obtain ⟨a, a', rfl⟩ := red_factor hA
  obtain ⟨b, b', rfl⟩ := red_factor hB
  exact ⟨a*b, a*b'+a'*b, a'*b', by ring⟩

lemma lifted {p : ℕ} (hp : p.Prime) {A B F U : ℤ[X]}
    (hF : red p F ≠ 0) (hd : red p F ^ 2 ∣ red p (A*B))
    (h : red (p^2) F ∣ red (p^2) (U * (A*B) - C (p : ℤ))) :
    ∀ R : ℤ[X], red p R ≠ 0 → red p R ∣ red p F → red p R ∣ red p A →
    red p R ∣ red p B → IsUnit (red p R) := by
  let : Fact p.Prime := ⟨hp⟩
  let c : ℤ[X] := C (p : ℤ)
  have hc : c ≠ 0 := by simp [c, hp.ne_zero]
  have hc0 : red p c = 0 := red_p p
  obtain ⟨Q, W, hQ⟩ := red_factor h
  rw [Nat.cast_pow, map_pow] at hQ
  change U * (A*B) - c = F*Q + c^2*W at hQ
  have hfq : red p F ∣ red p Q := by
    have e := congrArg (red p) hQ
    rw [red_sub, hc0, sub_zero, red_mul, red_add, red_mul p F Q, red_mul p (c^2) W,
      pow_two c, red_mul p c c, hc0, mul_zero, zero_mul, add_zero] at e
    have d := dvd_mul_of_dvd_right hd (red p U)
    rw [e, pow_two] at d
    exact (mul_dvd_mul_iff_left hF).mp d
  intro R hr hrf hra hrb
  obtain ⟨a,b,c',he⟩ := red_prod hra hrb
  obtain ⟨a',b',d',he'⟩ := red_prod hrf (hrf.trans hfq)
  change A*B = R^2*a + c*R*b + c^2*c' at he
  change F*Q = R^2*a' + c*R*b' + c^2*d' at he'
  have e : c = R^2*(U*a-a') + c*R*(U*b-b') + c^2*(U*c'-d'-W) := by
    rw [he, he'] at hQ
    linear_combination -hQ
  have ez := congrArg (red p) e
  rw [red_add, red_add, red_mul, red_mul, red_mul, red_mul, pow_two R, pow_two c,
      red_mul, red_mul, hc0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at ez
  obtain ⟨D,hD⟩ := red_zero (p:=p) (P:=U*a-a') ((mul_eq_zero.mp ez.symm).resolve_left (mul_ne_zero hr hr))
  change U*a-a' = c*D at hD
  have one : (1:ℤ[X]) = R*(R*D + (U*b-b')) + c*(U*c'-d'-W) := by
    apply mul_left_cancel₀ hc
    rw [mul_one]
    rw [hD] at e
    linear_combination e
  apply isUnit_of_dvd_one
  refine ⟨red p (R*D+(U*b-b')), ?_⟩
  have eo := congrArg (red p) one
  rw [red_one, red_add, red_mul, red_mul, hc0, zero_mul, add_zero] at eo
  exact eo

theorem cluster_support {p : ℕ} (hp : p.Prime) {A P F U G : ℤ[X]}
    (ha : A.Monic) (hf : F.Monic)
    (hdiv : A ∣ P) (hsmall : A.natDegree < p)
    (hfac : red p P = red p F ^ p * red p G)
    (hcert : red (p^2) F ∣ red (p^2) (U * P - C (p : ℤ))) :
    red p A ∣ red p G := by
  let : Fact p.Prime := ⟨hp⟩
  have ha0 : red p A ≠ 0 := (ha.map _).ne_zero
  have hf0 : red p F ≠ 0 := (hf.map _).ne_zero
  obtain ⟨B,rfl⟩ := hdiv
  have hd : red p F ^ 2 ∣ red p (A*B) := by
    rw [hfac]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hp.two_le) _
  have cop : IsCoprime (red p A) (red p F) := by
    apply isCoprime_of_prime_dvd (fun h => ha0 h.1)
    intro r hr hrA hrF
    obtain ⟨R, rfl⟩ := red_surj p r
    have hrB : red p R ∣ red p B := by
      by_contra hb
      have hpow : red p R ^ p ∣ red p A * red p B := by
        rw [← red_mul, hfac]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hrF _) _
      have ht := natDegree_le_of_dvd (hr.pow_dvd_of_dvd_mul_right p hb hpow) ha0
      have hrp := Irreducible.natDegree_pos hr.irreducible
      rw [natDegree_pow] at ht
      have ha' : (red p A).natDegree = A.natDegree := ha.natDegree_map _
      rw [ha'] at ht
      nlinarith
    exact hr.not_isUnit (lifted hp hf0 hd hcert R hr.ne_zero hrF hrA hrB)
  have hdiv' : red p A ∣ red p F ^ p * red p G := by
    rw [← hfac, red_mul]
    exact dvd_mul_right _ _
  exact (cop.pow_right (n:=p)).dvd_of_dvd_mul_left hdiv'

def wt (n k : ℕ) := n.choose k ^ 2 * k.centralBinom

noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n+1), C (wt n (n-j) : ℤ) * X^j

theorem Pdesc (n : ℕ) :
    P n = ∑ k ∈ range (n+1), C (wt n k : ℤ) * X^(n-k) := by
  rw [P, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp only [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self (by omega : k ≤ n)]

theorem Pmd (n : ℕ) : (P n).Monic ∧ (P n).natDegree = n := by
  have hc (i : ℕ) : (P n).coeff i = if i ≤ n then (wt n (n-i) : ℤ) else 0 := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hd : (P n).natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hc,hi.not_ge]) (by simp [hc,wt])
  exact ⟨by rw [Monic, ← coeff_natDegree, hd, hc]; simp [wt], hd⟩

lemma wt_lucas {a b i j p : ℕ} [Fact p.Prime] (hb : b*2 < p) (hj : j ≤ b) :
    (wt (a*p+b) (i*p+j) : ZMod p) = (wt a i : ZMod p) * wt b j := by
  have bin (u v r s : ℕ) (hr : r < p) (hs : s < p) :
      (((u*p+r).choose (v*p+s) : ℕ) : ZMod p) =
      (u.choose v : ZMod p) * (r.choose s : ZMod p) := by
    have hx := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p:=p) (n:=u*p+r) (k:=v*p+s)
    have hpp := (Fact.out : p.Prime).pos
    rw [Nat.add_comm (u*p), Nat.add_comm (v*p), Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
      Nat.add_mul_div_right _ _ hpp, Nat.add_mul_div_right _ _ hpp,
      Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, zero_add, zero_add, Nat.add_comm r, Nat.add_comm s, Nat.mul_comm (r.choose s)] at hx
    simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  simp only [wt, Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_pow]
  rw [show 2*(i*p+j) = 2*i*p+2*j by ring, bin _ _ _ _ (by omega) (by omega),
    bin _ _ _ _ (by omega) (by omega)]
  ring

lemma blocks {M : Type*} [AddCommMonoid M] (a p : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (a*p), f k = ∑ i ∈ range a, ∑ j ∈ range p, f (i*p+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma lucas_product {a b p : ℕ} [Fact p.Prime] (hb : b*2 < p) :
    red p (P (a*p+b)) = red p (P a)^p * red p (P b) := by
  let f (n k : ℕ) := C (wt n k : ZMod p) * (X : (ZMod p)[X])^(n-k)
  have hred (n : ℕ) : red p (P n) = ∑ k ∈ range (n+1), f n k := by
    simp [red, Pdesc, f, Polynomial.map_sum]
  have hp := (Fact.out : p.Prime).pos
  have hsum : ∑ k ∈ range (a*p+b+1), f (a*p+b) k =
      ∑ k ∈ range ((a+1)*p), f (a*p+b) k := by
    apply sum_subset (range_mono (by rw [Nat.succ_mul]; omega))
    intro k _ h
    simp only [mem_range] at h
    simp [f, wt, Nat.choose_eq_zero_of_lt (by omega : a*p+b<k)]
  rw [hred, hred, hred, hsum, blocks, ← frobenius_def, map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (b+1), f (a*p+b) (i*p+j) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j hj hj'
      simp only [mem_range] at hj hj'
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (p:=p) (n:=a*p+b) (k:=i*p+j)
      rw [Nat.add_comm (a*p), Nat.add_comm (i*p), Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : b < p), Nat.mod_eq_of_lt hj,
        Nat.choose_eq_zero_of_lt (by omega : b < j), zero_mul] at h
      rw [Nat.add_comm b, Nat.add_comm j] at h
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [Nat.cast_zero] at hz
      simp only [f, wt, Nat.cast_mul, Nat.cast_pow, hz, zero_pow (by decide : 2 ≠ 0), zero_mul, map_zero]
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have he : a*p+b-(i*p+j) = (a-i)*p + (b-j) := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right p (show i ≤ a by omega)
        omega
      rw [frobenius_def]
      simp only [f, wt_lucas hb (by omega : j ≤ b), he, pow_add, mul_pow, ← map_pow,
        ZMod.pow_card, ← pow_mul, map_mul]
      ring
end SunEven11000

namespace SunEven11000

/-! The descending coefficient vector can be built with one exact division per
entry. This avoids unfolding the two-dimensional Pascal recursion in the kernel. -/

def coeffList (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, x => [x]
  | l+1, k, x => x :: coeffList n l (k+1) (x * ((n-k)^2 * (4*k+2)) / (k+1)^3)

def row (n : ℕ) := coeffList n n 0 1

lemma coeffList_len (n l k x : ℕ) : (coeffList n l k x).length = l+1 := by
  induction l generalizing k x with
  | zero => rfl
  | succ l ih => simp only [coeffList, List.length_cons, ih]

lemma row_len (n : ℕ) : (row n).length = n+1 := coeffList_len _ _ _ _

lemma wt_rec (n k : ℕ) : wt n k * ((n-k)^2 * (4*k+2)) / (k+1)^3 = wt n (k+1) := by
  have he : wt n k * ((n-k)^2 * (4*k+2)) = wt n (k+1) * (k+1)^3 := by
    unfold wt
    calc
      _ = (n.choose k * (n-k))^2 * (2*(2*k+1)*k.centralBinom) := by ring
      _ = _ := by
        rw [← Nat.choose_succ_right_eq, ← Nat.succ_mul_centralBinom_succ]
        ring
  rw [he, Nat.mul_div_cancel _ (by positivity)]

noncomputable def word (m : ℕ) : List ℕ → (ZMod m)[X]
  | [] => 0
  | x :: xs => C (x : ZMod m) * X^xs.length + word m xs

lemma coeffList_sound (n m l k : ℕ) (hk : k+l=n) :
    word m (coeffList n l k (wt n k)) =
    ∑ i ∈ range (l+1), C (wt n (n-i) : ZMod m) * X^i := by
  induction l generalizing k with
  | zero =>
    have : k = n := by omega
    subst k
    simp [word, coeffList]
  | succ l ih =>
    rw [coeffList, wt_rec, word, coeffList_len, ih _ (by omega), sum_range_succ _ (l+1),
      show n-(l+1)=k by omega, add_comm]

lemma row_sound (n m : ℕ) : word m (row n) = red m (P n) := by
  have ht := coeffList_sound n m n 0 (zero_add _)
  have hz : wt n 0 = 1 := by simp [wt]
  rw [hz] at ht
  simpa only [row, red, P, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, Int.coe_castRingHom, Int.cast_natCast] using ht

def negRow (m n : ℕ) := (row n).tail.map (fun x => (m - x%m)%m)

lemma negRow_len (m n : ℕ) : (negRow m n).length = n := by simp [negRow, row_len]

lemma negRow_sound {m n : ℕ} (hm : 0 < m) :
    red m (P n) = X^n - word m (negRow m n) := by
  have hneg (xs : List ℕ) :
      word m (xs.map (fun x => (m-x%m)%m)) = - word m xs := by
    induction xs with
    | nil => simp [word]
    | cons x xs ih =>
      have hx := (Nat.mod_lt x hm).le
      simp only [word, List.map_cons, List.length_map, ZMod.natCast_mod, Nat.cast_sub hx,
        ZMod.natCast_self, zero_sub, map_neg, ih]
      ring
  have hr : row n = 1 :: (row n).tail := by
    cases n with
    | zero => rfl
    | succ k => rfl
  rw [← row_sound, negRow, hneg]
  conv_lhs => rw [hr, word]
  simp [row_len]

/-! Packed arithmetic. Values are carried in base B, with one digit per coefficient.
Before each shift only the highest digit is reduced modulo m; all other operations
are done by integer multiplication and addition on entire coefficient vectors.
The budget invariant below rules out all cross-digit carries. -/

def digits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, j => if j = xs.length then x else digits xs j

def pack (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x * b^xs.length + pack b xs

def num (b a : ℕ) (r : ℕ → ℕ) := ∑ i ∈ range a, r i * b^i
noncomputable def vec (m a : ℕ) (r : ℕ → ℕ) :=
  ∑ i ∈ range a, C (r i : ZMod m) * X^i

lemma pack_digits (b : ℕ) (xs : List ℕ) : pack b xs = num b xs.length (digits xs) := by
  induction xs with
  | nil => simp [pack, num]
  | cons x xs ih =>
    rw [pack, ih, List.length_cons, num, num, sum_range_succ, digits, if_pos rfl, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [digits, if_neg (mem_range.mp hi).ne]

lemma word_digits (m : ℕ) (xs : List ℕ) : word m xs = vec m xs.length (digits xs) := by
  induction xs with
  | nil => simp [word, vec]
  | cons x xs ih =>
    rw [word, ih, List.length_cons, vec, vec, sum_range_succ, digits, if_pos rfl, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [digits, if_neg (mem_range.mp hi).ne]

lemma negRow_small {m a : ℕ} (hm : 0 < m) (i : ℕ) : digits (negRow m a) i ≤ m := by
  unfold negRow
  generalize (row a).tail = xs
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    rw [List.map_cons, digits]
    split
    · exact (Nat.mod_lt _ hm).le
    · exact ih

end SunEven11000

namespace SunEven11000

lemma num_succ (b k : ℕ) (r : ℕ → ℕ) :
    num b (k+1) r = num b k r + r k * b^k := sum_range_succ _ _

lemma vec_succ (m k : ℕ) (r : ℕ → ℕ) :
    vec m (k+1) r = vec m k r + C (r k : ZMod m) * X^k := sum_range_succ _ _

lemma num_lt {b k : ℕ} {r : ℕ → ℕ} (hr : ∀ i < k, r i < b) :
    num b k r < b^k := by
  induction k with
  | zero => simp [num]
  | succ k ih =>
    rw [num_succ, pow_succ']
    calc
      _ < b^k + r k*b^k := Nat.add_lt_add_right (ih (fun i hi => hr i (by omega))) _
      _ = (r k+1)*b^k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hr k (by omega))

def shift (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => r i

lemma shift_num (b k : ℕ) (r : ℕ → ℕ) :
    num b (k+1) (shift r) = num b k r * b := by
  rw [num, num, sum_range_succ', sum_mul]
  simp [shift, pow_succ, mul_assoc]

lemma shift_vec (m k : ℕ) (r : ℕ → ℕ) :
    vec m (k+1) (shift r) = vec m k r * X := by
  rw [vec, vec, sum_range_succ', sum_mul]
  simp [shift, pow_succ, mul_assoc]

def nextVec (m k : ℕ) (f z r : ℕ → ℕ) (x i : ℕ) :=
  shift r i + x%m * z i + (r k % m) * f i

def step (m b u f z r x : ℕ) := r%u * b + (x%m)*z + (r/u%m)*f

lemma next_num {m b k : ℕ} {f z r : ℕ → ℕ} (x : ℕ) (hr : ∀ i < k+1, r i < b) :
    step m b (b^k) (num b (k+1) f) (num b (k+1) z) (num b (k+1) r) x =
    num b (k+1) (nextVec m k f z r x) := by
  have hn := num_lt (k:=k) (r:=r) (b:=b) (fun i hi => hr i (by omega))
  have hb : 0 < b^k := by omega
  have e : num b (k+1) r % b^k = num b k r := by
    rw [num_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  have d : num b (k+1) r / b^k = r k := by
    rw [num_succ, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hn, zero_add]
  rw [step, e, d, ← shift_num]
  simp only [num, nextVec, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma next_vec (m k : ℕ) (f z r : ℕ → ℕ) (x : ℕ) :
    vec m (k+1) (nextVec m k f z r x) =
    vec m (k+1) r * X + C (x : ZMod m) * vec m (k+1) z -
      C (r k : ZMod m) * (X^(k+1)-vec m (k+1) f) := by
  have he : vec m (k+1) (nextVec m k f z r x) =
      vec m (k+1) (shift r) + C (x : ZMod m) * vec m (k+1) z +
        C (r k : ZMod m) * vec m (k+1) f := by
    simp only [vec, nextVec, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, map_add,
      map_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [he, shift_vec, vec_succ m k r, pow_succ]
  ring

def run (m b u f z : ℕ) (cs : List ℕ) : ℕ :=
  cs.foldl (step m b u f z) 0

lemma fold_sound {m b k d : ℕ} {f z : ℕ → ℕ}
    (hm : 0 < m) (hf : ∀ i < k+1, f i ≤ m) (hz : ∀ i < k+1, z i ≤ d) (cs : List ℕ)
    (r : ℕ → ℕ) (w : ℕ) (hr : ∀ i < k+1, r i ≤ w)
    (hb : w + cs.length*(m*d+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < k+1, t i ≤ w + cs.length*(m*d+m*m)) ∧
      cs.foldl (step m b (b^k) (num b (k+1) f) (num b (k+1) z)) (num b (k+1) r) =
        num b (k+1) t ∧
      X^(k+1)-vec m (k+1) f ∣ vec m (k+1) r * X^cs.length +
        word m cs * vec m (k+1) z - vec m (k+1) t := by
  induction cs generalizing r w with
  | nil => exact ⟨r, by simpa using hr, rfl, by simp [word]⟩
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm (xs.length * _), ← add_assoc] at hb ⊢
    have hr' : ∀ i < k+1, nextVec m k f z r x i ≤ w + (m*d+m*m) := by
      intro i hi
      have hs : shift r i ≤ w := by
        cases i with
        | zero => exact Nat.zero_le _
        | succ i => exact hr i (by omega)
      have hd : x%m ≤ m := (Nat.mod_lt _ hm).le
      have he : r k%m ≤ m := (Nat.mod_lt _ hm).le
      unfold nextVec
      rw [add_assoc]
      exact Nat.add_le_add hs (Nat.add_le_add (Nat.mul_le_mul hd (hz _ hi)) (Nat.mul_le_mul he (hf _ hi)))
    obtain ⟨t, ht, hnum, Q, hQ⟩ := ih _ _ hr' hb
    refine ⟨t, ht, ?_, Q + C (r k : ZMod m) * X^xs.length, ?_⟩
    · rw [List.foldl_cons, next_num x (fun i hi => lt_of_le_of_lt (hr i hi) (by omega))]
      exact hnum
    · rw [next_vec] at hQ
      rw [word, pow_succ]
      linear_combination hQ

end SunEven11000

namespace SunEven11000

def reduceRow (m b a z : ℕ) (cs : List ℕ) :=
  run m b (b^(a-1)) (pack b (negRow m a)) z cs

lemma reduceRow_sound {m b a d : ℕ} (hm : 0 < m) (ha : 0 < a)
    {z : ℕ → ℕ} (hz : ∀ i < a, z i ≤ d) (cs : List ℕ)
    (hb : cs.length*(m*d+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < a, t i ≤ cs.length*(m*d+m*m)) ∧
      reduceRow m b a (num b a z) cs = num b a t ∧
      red m (P a) ∣ word m cs * vec m a z - vec m a t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hf : ∀ i < k+1, digits (negRow m (k+1)) i ≤ m := fun i _ => negRow_small hm i
  have H := fold_sound (b:=b) hm hf hz cs (fun _ => 0) 0 (fun _ _ => le_rfl) (by omega)
  rw [reduceRow, run, pack_digits, negRow_len, negRow_sound hm, word_digits, negRow_len]
  simpa [num, vec] using H

def clean (m b p e : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (e % b^(i+1) / b^i % m == if i = 0 then p else 0) && clean m b p e i

lemma clean_at {m b p e a : ℕ} (h : clean m b p e a = true) :
    ∀ i < a, e % b^(i+1) / b^i % m = if i = 0 then p else 0 := by
  induction a with
  | zero => intro i hi; omega
  | succ a ih =>
    rw [clean, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    rcases eq_or_ne i a with rfl | hn
    · exact h.1
    · exact ih h.2 i (by omega)

lemma num_prefix {b a i : ℕ} {r : ℕ → ℕ} (hi : i ≤ a) (hr : ∀ j < i, r j < b) :
    num b a r % b^i = num b i r := by
  induction a, hi using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (num_lt hr)
  | succ a ha ih =>
    rw [num_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (pow_dvd_pow _ ha) (r a)), add_zero, Nat.mod_mod, ih]

lemma clean_sound {m b p a : ℕ} (ha : 0 < a) {r : ℕ → ℕ}
    (hr : ∀ i < a, r i < b) (h : clean m b p (num b a r) a = true) :
    vec m a r = C (p : ZMod m) := by
  have he (i : ℕ) (hi : i < a) : r i % m = if i=0 then p else 0 := by
    have H := clean_at h _ hi
    have hlt := num_lt (k:=i) (r:=r) (b:=b) (fun j hj => hr j (by omega))
    rw [num_prefix (show i+1 ≤ a by omega) (fun j hj => hr j (by omega)),
      num_succ, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add] at H
    exact H
  rw [vec, sum_eq_single_of_mem 0 (mem_range.mpr ha)]
  · have H := he 0 ha
    rw [if_pos rfl] at H
    rw [← ZMod.natCast_mod (r 0), H, pow_zero, mul_one]
  · intro j hj hj0
    have H := he j (mem_range.mp hj)
    rw [if_neg hj0] at H
    rw [← ZMod.natCast_mod (r j), H, Nat.cast_zero, map_zero, zero_mul]

end SunEven11000

namespace SunEven11000

/-! When a=1 we only need the value at -2, where the middle coefficients
vanish modulo p². A division-free recurrence evaluates the two tails after
multiplication by explicit denominators. -/

def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

lemma bin_eq (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => simp [bin]
  | succ k ih => rw [bin, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

def den (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => (k+1)^3 * den (k+1) l

def numer (n x k : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => den k (l+1) * x^(l+1) + (n-k)^2 * (4*k+2) * numer n x (k+1) l

lemma den_eval (n x k l : ℕ) :
    den k l * ∑ j ∈ range (l+1), wt n (k+j) * x^(l-j) = wt n k * numer n x k l := by
  induction l generalizing k with
  | zero => simp [den, numer]
  | succ l ih =>
    have he : wt n k * ((n-k)^2 * (4*k+2)) = wt n (k+1) * (k+1)^3 := by
      unfold wt
      calc
        _ = (n.choose k * (n-k))^2 * (2*(2*k+1)*k.centralBinom) := by ring
        _ = _ := by
          rw [← Nat.choose_succ_right_eq, ← Nat.succ_mul_centralBinom_succ]
          ring
    rw [sum_range_succ', numer, den]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [show (∑ j ∈ range (l+1), wt n (k+(j+1)) * x^(l-j)) =
        ∑ j ∈ range (l+1), wt n (k+1+j) * x^(l-j) by
        exact sum_congr rfl fun j _ => by rw [show k+(j+1)=k+1+j by omega]]
    linear_combination (norm := ring) (k+1)^3 * ih (k+1) - numer n x (k+1) l * he

def tailVal (p b x : ℕ) :=
  den p b * numer (p+b) x 0 b * x^p +
  den 0 b * (bin (p+b) b)^2 * 2 * numer (p+b) x p b

lemma tailVal_sound {p b : ℕ} (hp : p.Prime) (hb : b < p) (x : ℕ) :
    (tailVal p b x : ZMod (p^2)) = (den 0 b : ZMod (p^2)) * den p b *
      (red (p^2) (P (p+b))).eval (x : ZMod (p^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  let n := p+b
  let f (k : ℕ) := wt n k * x^(n-k)
  have he : (red (p^2) (P n)).eval (x : ZMod (p^2)) =
      ∑ k ∈ range (n+1), (f k : ZMod (p^2)) := by
    simp [red, Pdesc, f, Polynomial.map_sum, eval_finsetSum]
  have low : (∑ k ∈ range p, (f k : ZMod (p^2))) =
      (∑ k ∈ range (b+1), (wt n k * x^(b-k) : ℕ) : ℕ) * (x : ZMod (p^2))^p := by
    rw [Nat.cast_sum, sum_mul]
    trans ∑ k ∈ range (b+1), (f k : ZMod (p^2))
    · symm
      apply sum_subset (range_mono (by omega))
      intro k hk hk'
      simp only [mem_range] at hk hk'
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply pow_dvd_pow_of_dvd
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=k)
      rw [show n%p=b by simp [n, Nat.mod_eq_of_lt hb],
          Nat.mod_eq_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : b<k), zero_mul] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      simp only [f, show n-k=b-k+p by unfold n;omega, pow_add, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  have high : (∑ k ∈ range (b+1), (f (p+k) : ZMod (p^2))) =
      ((∑ k ∈ range (b+1), wt n (p+k) * x^(b-k) : ℕ) : ZMod (p^2)) := by
    simp [f,n,Nat.add_sub_add_left]
  have low' := congrArg (Nat.cast (R:=ZMod (p^2))) (den_eval n x 0 b)
  have high' := congrArg (Nat.cast (R:=ZMod (p^2))) (den_eval n x p b)
  have hw : (wt n p : ZMod (p^2)) = (bin (p+b) b : ZMod (p^2))^2 * 2 := by
    have hc := OMA.R_oeis_a002893_R1.PrimePower.centralChoose_cast hp 1
    rw [pow_one] at hc
    rw [wt, Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_pow,
      hc, bin_eq, ← Nat.choose_symm (show b ≤ p+b by omega), Nat.add_sub_cancel]
  rw [show wt n 0 = 1 by simp [wt], Nat.cast_mul, Nat.cast_mul, Nat.cast_one, one_mul] at low'
  rw [Nat.cast_mul, Nat.cast_mul, hw] at high'
  simp only [zero_add] at low'
  rw [he, show n+1=p+(b+1) by unfold n;omega, sum_range_add, low, high]
  unfold tailVal
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

  linear_combination -(den p b : ZMod (p^2)) * (x : ZMod (p^2))^p * low' -
    (den 0 b : ZMod (p^2)) * high'

end SunEven11000

namespace SunEven11000

def primary (p b u : ℕ) :=
  u * tailVal p b (p^2-2) % p^2 == p

lemma primary_sound {p b u : ℕ} (hp : p.Prime) (hb : b < p) (h : primary p b u = true) :
    ∃ U : ℤ[X], red (p^2) (P 1) ∣ red (p^2) (U * P (p+b) - C (p : ℤ)) := by
  -- x is the natural representative of -2 modulo p².
  let x := p^2-2
  have hp2 := hp.two_le
  have hx : (x : ZMod (p^2)) = -2 := by
    rw [show x=p^2-2 by rfl, Nat.cast_sub (by nlinarith : 2 ≤ p^2), ZMod.natCast_self,
      Nat.cast_ofNat, zero_sub]
  have hw : wt 1 1 = 2 := by decide
  have hf : red (p^2) (P 1) = X - C (x : ZMod (p^2)) := by
    rw [hx, P, sum_range_succ, sum_range_one, Nat.sub_zero, hw, Nat.sub_self,
      show wt 1 0=1 by simp [wt]]
    norm_num [red]
    rw [show (2 : ZMod (p^2)) = 1+1 by norm_num, map_add, map_one]
    rw [one_add_one_eq_two]
    ring
  have hc : ((u : ZMod (p^2)) * (den 0 b : ZMod (p^2)) * den p b) *
      (red (p^2) (P (p+b))).eval (x : ZMod (p^2)) = (p : ZMod (p^2)) := by
    rw [primary, beq_iff_eq] at h
    have hh := congrArg (Nat.cast (R:=ZMod (p^2))) h
    rw [ZMod.natCast_mod, Nat.cast_mul, tailVal_sound hp hb] at hh
    simpa only [x, mul_assoc] using hh
  refine ⟨C ((u * den 0 b * den p b : ℕ) : ℤ), ?_⟩
  rw [hf, dvd_iff_isRoot, IsRoot, red_sub, red_mul, eval_sub, eval_mul]
  simp only [red, map_C, Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, Int.cast_mul, eval_C]
  exact sub_eq_zero.mpr hc

end SunEven11000

/- One-step Babbage congruence: from the family block of
reductions/oeis-a002893.R1.H2.R1.H2.R1.lean (see also
reductions/oeis-a002893.R3.lean, @teamwong111), namespace changed. -/

namespace SunEven11000
lemma one_add_X_pow_prime_decomp {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod (p ^ 2))[X],
      (1 + X : (ZMod (p ^ 2))[X]) ^ p = 1 + X ^ p + C (p : ZMod (p ^ 2)) * g ∧
      ∀ i, p ∣ i → g.coeff i = 0 := by
  let g : (ZMod (p ^ 2))[X] :=
    ∑ k ∈ Finset.Ico 1 p, C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k
  refine ⟨g, ?_, ?_⟩
  · rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hp2 := hp.two_le; omega
    rw [hsplit, Finset.sum_insert (by simp [show (0 : ℕ) ≠ p by have := hp.two_le; omega]),
      Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 1 p, X ^ k * (p.choose k : (ZMod (p ^ 2))[X]) =
        ∑ k ∈ Finset.Ico 1 p, C (p : ZMod (p ^ 2)) * (C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      have hd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk'.2
      have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd
      conv_lhs => rw [← hmul]
      rw [← Polynomial.C_eq_natCast, Nat.cast_mul, map_mul]; ring
    rw [hsum_eq]; ring
  · intro i hi
    dsimp [g]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    have hne : i ≠ k := fun h => by
      subst h; exact absurd (Nat.le_of_dvd (by omega) hi) (by omega)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]

lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {U δ : R} (hδ : δ ^ 2 = 0) :
    ∀ m : ℕ, (U + δ) ^ m = U ^ m + (m : R) * U ^ (m - 1) * δ
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := add_pow_of_sq_zero (U := U) hδ (m + 1)
    calc (U + δ) ^ (m + 2)
        = (U + δ) ^ (m + 1) * (U + δ) := pow_succ _ _
      _ = (U ^ (m + 1) + ((m + 1 : ℕ) : R) * U ^ m * δ) * (U + δ) := by rw [ih]; rfl
      _ = U ^ (m + 1) * U + U ^ (m + 1) * δ + ((m + 1 : ℕ) : R) * (U ^ m * U) * δ +
            ((m + 1 : ℕ) : R) * U ^ m * δ ^ 2 := by ring
      _ = U ^ (m + 2) + ((m + 2 : ℕ) : R) * U ^ (m + 1) * δ := by
          rw [hδ, mul_zero, add_zero, ← pow_succ U (m + 1), ← pow_succ U m]
          push_cast; ring

lemma coeff_one_add_X_pow_pow_eq_zero {R : Type*} [CommRing R] {p m i : ℕ}
    (hi : ¬ p ∣ i) : ((1 + X ^ p : R[X]) ^ m).coeff i = 0 := by
  rw [add_comm (1 : R[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)), ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : i ≠ p * j := fun h => hi ⟨j, h⟩
  rw [if_neg hne, mul_zero]

lemma coeff_mul_eq_zero_of_dvd {R : Type*} [CommRing R] {p : ℕ} {f g : R[X]}
    (hf : ∀ i, ¬ p ∣ i → f.coeff i = 0) (hg : ∀ j, p ∣ j → g.coeff j = 0)
    {k : ℕ} (hk : p ∣ k) : (f * g).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = k := by simpa using hx
  by_cases hx1 : p ∣ x.1
  · have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx1).mp (hsum ▸ hk)
    rw [hg x.2 hx2, mul_zero]
  · rw [hf x.1 hx1, zero_mul]

/-- One-step Babbage congruence: `(a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2]` for every prime `p`. -/
theorem choose_mul_prime_modEq_sq {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨g, hg_eq, hg_zero⟩ := one_add_X_pow_prime_decomp hp
  have hp2 : (C (p : ZMod (p ^ 2)) * g : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
    have h0 : (C (p : ZMod (p ^ 2)) : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
      rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
    rw [mul_pow, h0, zero_mul]
  have hpow : (1 + X : (ZMod (p ^ 2))[X]) ^ (a * p) =
      (1 + X ^ p) ^ a +
      (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) * (C (p : ZMod (p ^ 2)) * g) := by
    rw [mul_comm a p, pow_mul, hg_eq]
    exact add_pow_of_sq_zero hp2 a
  have hc := congrArg (fun f => f.coeff (b * p)) hpow
  have hlhs : ((1 + X : (ZMod (p ^ 2))[X]) ^ (a * p)).coeff (b * p) =
      ((a * p).choose (b * p) : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b * p ≤ a * p
    · rw [Finset.sum_eq_single (b * p)]
      · simp
      · intro j _ hjb
        rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjb), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hrhs1 : ((1 + X ^ p : (ZMod (p ^ 2))[X]) ^ a).coeff (b * p) =
      (a.choose b : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b ≤ a
    · rw [Finset.sum_eq_single b]
      · simp [← pow_mul, mul_comm p b]
      · intro j _ hjb
        rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : b * p ≠ p * j := fun h => hjb (Nat.mul_right_cancel hp.pos (by linarith))
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : b * p ≠ p * j := fun h => by
        have := Nat.mul_right_cancel hp.pos (by linarith : j * p = b * p); omega
      rw [if_neg hne, mul_zero]
  have hrhs2 : ((a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
      (C (p : ZMod (p ^ 2)) * g)).coeff (b * p) = 0 := by
    have hrearr : (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
        (C (p : ZMod (p ^ 2)) * g) =
        (C ((a * p : ℕ) : ZMod (p ^ 2)) * (1 + X ^ p) ^ (a - 1)) * g := by
      rw [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]; ring
    rw [hrearr]
    apply coeff_mul_eq_zero_of_dvd (p := p)
    · intro i hi; rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow_pow_eq_zero hi, mul_zero]
    · exact hg_zero
    · exact ⟨b, mul_comm b p⟩
  rw [hlhs, Polynomial.coeff_add, hrhs1, hrhs2, add_zero] at hc
  exact hc
end SunEven11000

namespace SunEven11000

lemma sparse {p : ℕ} (hp : p.Prime) (a : ℕ) :
    red (p^2) (P (a*p)) = (red (p^2) (P a)).comp (X^p) := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n k : ℕ) := C (wt n k : ZMod (p^2)) * (X : (ZMod (p^2))[X])^(n-k)
  have he (n : ℕ) : red (p^2) (P n) = ∑ k ∈ range (n+1), f n k := by
    simp [f, red, Pdesc, Polynomial.map_sum]
  have hsum : ∑ k ∈ range (a*p+1), f (a*p) k =
      ∑ k ∈ range ((a+1)*p), f (a*p) k := by
    apply sum_subset (range_mono (by rw [Nat.succ_mul]; have := hp.pos; omega))
    intro k _ h
    simp only [mem_range] at h
    simp [f, wt, Nat.choose_eq_zero_of_lt (by omega : a*p<k)]
  rw [he, he, hsum, blocks, Polynomial.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · have hc : (wt (a*p) (i*p) : ZMod (p^2)) = (wt a i : ZMod (p^2)) := by
      have e := (choose_mul_prime_modEq_sq hp a i).pow 2
      have u := choose_mul_prime_modEq_sq hp (2*i) i
      rw [mul_assoc] at u
      rw [wt, wt, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.mul u)
    simp only [f, Nat.add_zero, hc, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
      Nat.mul_comm p (a-i), Nat.sub_mul]
  · intro j hj hj0
    rw [mem_range] at hj
    have hc : p ∣ (a*p).choose (i*p+j) := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=a*p) (k:=i*p+j)
      rw [Nat.mul_mod_left, Nat.add_comm (i*p), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hj, Nat.choose_eq_zero_of_lt (by omega : 0<j), zero_mul,
        Nat.add_comm j] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    have hw : (wt (a*p) (i*p+j) : ZMod (p^2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc 2) _)
    simp only [f,hw,map_zero,zero_mul]

/-! Sparsely evaluate P_a(X^p) by inserting runs of p-1 zeros. -/

def inflate (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => List.replicate (p-1) 0 ++ x :: inflate p xs

lemma inflate_len {p : ℕ} (hp : 0 < p) (xs : List ℕ) :
    (inflate p xs).length = p * xs.length := by
  induction xs with
  | nil => simp [inflate]
  | cons x xs ih =>
    simp only [inflate, List.length_append, List.length_replicate, List.length_cons, ih,
      Nat.mul_succ]
    omega

lemma word_inflate {p : ℕ} (hp : 0 < p) (m : ℕ) (xs : List ℕ) :
    word m (inflate p xs) = (word m xs).comp (X^p) := by
  have hw (l : ℕ) (cs : List ℕ) : word m (List.replicate l 0 ++ cs) = word m cs := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  induction xs with
  | nil => simp [inflate, word]
  | cons x xs ih => rw [inflate, hw, word, word, inflate_len hp, ih, add_comp,
      mul_comp, C_comp, pow_comp, X_comp, pow_mul]

def rep (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k+1, r => rep f k (f r)

lemma rep_eq (f : ℕ → ℕ) (n : ℕ) : rep f n = f^[n] := by
  induction n with
  | zero => rfl
  | succ k ih => funext r; rw [rep, ih]; rfl

def skip (f : ℕ → ℕ) (l r : ℕ) :=
  let f2 := fun x => f (f x)
  let f4 := fun x => f2 (f2 x)
  let f8 := fun x => f4 (f4 x)
  let f16 := fun x => f8 (f8 x)
  let f32 := fun x => f16 (f16 x)
  rep f (l%32) (rep f32 (l/32) r)

lemma skip_eq (f : ℕ → ℕ) (l r : ℕ) : skip f l r = f^[l] r := by
  change rep f (l%32) (rep (f^[32]) (l/32) r) = _
  rw [rep_eq, rep_eq, ← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]

def sparseRun (p m b u f z : ℕ) (cs : List ℕ) : ℕ :=
  cs.foldl (fun r x => step m b u f z (skip (fun s => s%u*b+(s/u%m)*f) (p-1) r) x) 0

lemma sparseRun_eq (p m b u f z : ℕ) (cs : List ℕ) :
    sparseRun p m b u f z cs = run m b u f z (inflate p cs) := by
  let t (r : ℕ) := r%u * b + (r/u%m)*f
  have hzero (l r : ℕ) :
      (List.replicate l 0).foldl (step m b u f z) r = t^[l] r := by
    induction l generalizing r with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      rw [show step m b u f z r 0 = t r by simp [step,t]]
      rfl
  unfold sparseRun run
  generalize (0:ℕ) = r
  induction cs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, inflate, List.foldl_append, hzero, List.foldl_cons, skip_eq, ih]

end SunEven11000

namespace SunEven11000

def cert (m a d len : ℕ) (u : List ℕ) (remainder : ℕ → ℕ) : Bool :=
  let w := len*(m*1+m*m)
  let b := w + u.length*(m*w+m*m) + 1
  clean m b d (reduceRow m b a (remainder b) u) a

lemma cert_sound {m a d : ℕ} (hm : 0 < m) (ha : 0 < a) {u cs : List ℕ}
    (h : cert m a d cs.length u (fun b => reduceRow m b a 1 cs) = true) :
    red m (P a) ∣ word m u * word m cs - C (d : ZMod m) := by
  let w := cs.length*(m*1+m*m)
  let b := w + u.length*(m*w+m*m) + 1
  have hw : w < b := by unfold b; omega
  let one : ℕ → ℕ := fun i => if i=0 then 1 else 0
  have hone : ∀ i < a, one i ≤ 1 := by intro i _; unfold one; split <;> omega
  have en : num b a one = 1 := by
    simp [num, one, ha]
  have ev : vec m a one = 1 := by
    simp [vec, one, ha]
  have h1 := reduceRow_sound hm ha hone cs (b:=b) hw
  rw [en, ev, mul_one (word m cs)] at h1
  obtain ⟨r, hr, er, dr⟩ := h1
  have h2 := reduceRow_sound (z:=r) (d:=w) hm ha hr u (b:=b) (by unfold b; omega)
  obtain ⟨s, hs, es, ds⟩ := h2
  change clean m b d (reduceRow m b a (reduceRow m b a 1 cs) u) a = true at h
  rw [er, es] at h
  have vs := clean_sound ha (r:=s) (fun i hi => lt_of_le_of_lt (hs i hi) (by unfold b; omega)) h
  rw [vs] at ds
  convert dvd_add (dvd_mul_of_dvd_right dr (word m u)) ds using 1
  ring

def verify (n p : ℕ) (u : List ℕ) : Bool :=
  let m := p^2
  let a := n/p
  if a=1 then primary p (n%p) (u.headD 0)
  else if n%p=0 then
    cert m a p (p*(a+1)) u (fun b =>
      sparseRun p m b (b^(a-1)) (pack b (negRow m a)) 1 (row a))
  else
    cert m a p (n+1) u (fun b => reduceRow m b a 1 (row n))

lemma verify_sound {n p : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < n/p)
    (h : verify n p u = true) :
    ∃ U : ℤ[X], red (p^2) (P (n/p)) ∣ red (p^2) (U * P n - C (p : ℤ)) := by
  have hn := Nat.div_add_mod n p
  simp only [verify] at h
  split at h
  · rename_i h1
    have H := primary_sound hp (Nat.mod_lt n hp.pos) h
    rw [h1, mul_one] at hn
    rw [h1]
    rw [hn] at H
    exact H
  have hm := pow_pos hp.pos 2
  obtain ⟨U, hU⟩ := red_surj (p^2) (word (p^2) u)
  refine ⟨U, ?_⟩
  rw [red_sub, red_mul, hU, show red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) by simp [red]]
  split at h
  · rename_i hb
    have hlen : (inflate p (row (n/p))).length = p*(n/p+1) := by
      rw [inflate_len hp.pos, row_len]
    have hr (b : ℕ) : sparseRun p (p^2) b (b^(n/p-1)) (pack b (negRow (p^2) (n/p))) 1 (row (n/p)) =
        reduceRow (p^2) b (n/p) 1 (inflate p (row (n/p))) := sparseRun_eq _ _ _ _ _ _ _
    simp only [hr, ← hlen] at h
    have H := cert_sound hm ha h
    rw [word_inflate hp.pos, row_sound, ← sparse hp] at H
    rw [hb, add_zero, Nat.mul_comm p] at hn
    rw [hn] at H
    exact H
  · rw [← row_len] at h
    have H := cert_sound hm ha h
    rw [row_sound] at H
    exact H

end SunEven11000

namespace SunEven11000

/-! When a is small, compute X^p mod P_a just once. Horner evaluation
at that residue then costs a further a(a+1) shifts, instead of ap. -/

def slice (b r : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => r%b^(i+1)/b^i :: slice b r i

lemma slice_len (b r i : ℕ) : (slice b r i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [slice, List.length_cons, ih]

lemma word_slice {b a m : ℕ} {r : ℕ → ℕ} (hr : ∀ i < a, r i < b)
    {i : ℕ} (hi : i ≤ a) : word m (slice b (num b a r) i) = vec m i r := by
  induction i with
  | zero => simp [word, slice, vec]
  | succ i ih =>
    have hlt := num_lt (k:=i) (r:=r) (b:=b) (fun j hj => hr j (by omega))
    rw [slice, word, slice_len, num_prefix hi (fun j hj => hr j (by omega)),
      num_succ, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add,
      ih (by omega), vec_succ, add_comm]

lemma power_rem {m b a p : ℕ} (hm : 1 < m) (ha : 0 < a) (hb : (p+1)*(m*1+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < a, t i ≤ (p+1)*(m*1+m*m)) ∧
      skip (fun r => r%b^(a-1)*b+(r/b^(a-1)%m)*pack b (negRow m a)) p 1 = num b a t ∧
      red m (P a) ∣ X^p - vec m a t := by
  let one : ℕ → ℕ := fun i => if i=0 then 1 else 0
  have hone : ∀ i < a, one i ≤ 1 := by intro i _; unfold one; split <;> omega
  have en : num b a one = 1 := by simp [num, one, ha]
  have ev : vec m a one = 1 := by simp [vec, one, ha]
  let f := pack b (negRow m a)
  let u := b^(a-1)
  let step0 (r : ℕ) := r%u * b + (r/u%m)*f
  have hzero (l r : ℕ) :
      (List.replicate l 0).foldl (step m b u f 1) r = step0^[l] r := by
    induction l generalizing r with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      rw [show step m b u f 1 r 0 = step0 r by simp [step,step0]]
      rfl
  have hw (l : ℕ) : word m (List.replicate l 0) = 0 := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  have hh : step m b u f 1 0 1 = 1 := by simp [step,Nat.mod_eq_of_lt hm]
  have h := reduceRow_sound (show 0 < m by omega) ha hone (1::List.replicate p 0) (b:=b)
    (by simpa only [List.length_cons, List.length_replicate] using hb)
  rw [en, ev, List.length_cons, List.length_replicate, word, hw,
    List.length_replicate, Nat.cast_one, map_one, one_mul, add_zero, mul_one, mul_one] at h
  have he : reduceRow m b a 1 (1::List.replicate p 0) = step0^[p] 1 := by
    rw [reduceRow, run, List.foldl_cons, hh, hzero]
  rw [he] at h
  rw [skip_eq]
  simpa only [step0, u, f, mul_one] using h

def constAdd (r : ℕ → ℕ) (c i : ℕ) := r i + if i=0 then c else 0

lemma num_const {b a : ℕ} (ha : 0 < a) (r : ℕ → ℕ) (c : ℕ) :
    num b a (constAdd r c) = num b a r + c := by
  simp [num, constAdd, add_mul, sum_add_distrib, ha]

lemma vec_const {m a : ℕ} (ha : 0 < a) (r : ℕ → ℕ) (c : ℕ) :
    vec m a (constAdd r (c%m)) = vec m a r + C (c : ZMod m) := by
  simp [vec, constAdd, Nat.cast_add, map_add, add_mul, sum_add_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr ha)]
  · simp
  · intro j _ hj; simp [hj]

def horner (m b a t r x : ℕ) := reduceRow m b a t (slice b r a) + x%m

lemma horner_sound {m b a p w : ℕ} {t : ℕ → ℕ} (hm : 0 < m) (ha : 0 < a)
    (ht : ∀ i < a, t i ≤ w) (hd : red m (P a) ∣ X^p - vec m a t)
    (hb : a*(m*w+m*m)+m < b) (cs : List ℕ)
    (r : ℕ → ℕ) (hr : ∀ i < a, r i ≤ a*(m*w+m*m)+m) :
    ∃ s : ℕ → ℕ, (∀ i < a, s i ≤ a*(m*w+m*m)+m) ∧
      cs.foldl (horner m b a (num b a t)) (num b a r) = num b a s ∧
      red m (P a) ∣ vec m a r * (X^p)^cs.length + (word m cs).comp (X^p) - vec m a s := by
  induction cs generalizing r with
  | nil => exact ⟨r, hr, rfl, by simp [word]⟩
  | cons x xs ih =>
    have h1 := reduceRow_sound hm ha ht (slice b (num b a r) a) (b:=b)
      (by rw [slice_len]; omega)
    rw [slice_len, word_slice (fun i hi => (hr i hi).trans_lt hb) le_rfl] at h1
    obtain ⟨s,hs,es,ds⟩ := h1
    let s' := constAdd s (x%m)
    have hs' : ∀ i < a, s' i ≤ a*(m*w+m*m)+m := by
      intro i hi
      exact Nat.add_le_add (hs i hi) (by split; exact (Nat.mod_lt x hm).le; omega)
    have en : horner m b a (num b a t) (num b a r) x = num b a s' := by
      rw [horner, es, num_const ha]
    have hstep : red m (P a) ∣ vec m a r * X^p + C (x : ZMod m) - vec m a s' := by
      rw [vec_const ha]
      convert dvd_add (dvd_mul_of_dvd_right hd (vec m a r)) ds using 1
      ring
    obtain ⟨u,hu,eu,du⟩ := ih _ hs'
    refine ⟨u,hu,?_,?_⟩
    · rw [List.foldl_cons, en, eu]
    · rw [word, add_comp, mul_comp, C_comp, pow_comp, X_comp, List.length_cons, pow_succ]
      convert dvd_add (dvd_mul_of_dvd_left hstep ((X^p)^xs.length)) du using 1
      ring

end SunEven11000

namespace SunEven11000

def firstWeight (m p : ℕ) := (p+1)*(m*1+m*m)

def nextWeight (m a p : ℕ) := a*(m*firstWeight m p+m*m)+m

def radix (m a p len : ℕ) :=
  firstWeight m p + nextWeight m a p + len*(m*nextWeight m a p+m*m)+1

def shortEval (m b a p : ℕ) :=
  let f := pack b (negRow m a)
  let t := skip (fun r => r%b^(a-1)*b+(r/b^(a-1)%m)*f) p 1
  (row a).foldl (horner m b a t) 0

def shortCheck (a p : ℕ) (u : List ℕ) : Bool :=
  let m := p^2
  let b := radix m a p u.length
  clean m b p (reduceRow m b a (shortEval m b a p) u) a

lemma shortEval_sound {a p : ℕ} (hp : p.Prime) (ha : 0 < a) {b : ℕ}
    (hb : firstWeight (p^2) p < b) (hb' : nextWeight (p^2) a p < b) :
    ∃ r : ℕ → ℕ, (∀ i < a, r i ≤ nextWeight (p^2) a p) ∧
      shortEval (p^2) b a p = num b a r ∧
      red (p^2) (P a) ∣ red (p^2) (P (a*p)) - vec (p^2) a r := by
  have hm : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  obtain ⟨t,ht,et,dt⟩ := power_rem hm ha hb
  have h := horner_sound (show 0<p^2 by omega) ha ht dt hb' (row a) (fun _ => 0)
    (fun _ _ => Nat.zero_le _)
  rw [row_sound, ← sparse hp] at h
  simp only [show vec (p^2) a (fun _ => 0) = 0 by simp [vec], zero_mul, zero_add,
    show num b a (fun _ => 0) = 0 by simp [num]] at h
  unfold shortEval
  simp only [et]
  exact h

lemma shortCheck_sound {p a : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : shortCheck a p u = true) :
    ∃ U : ℤ[X], red (p^2) (P a) ∣ red (p^2) (U * P (a*p) - C (p : ℤ)) := by
  let m := p^2
  let b := radix m a p u.length
  have hm := pow_pos hp.pos 2
  have hb : firstWeight (p^2) p < b := by unfold b m radix; omega
  have hb' : nextWeight (p^2) a p < b := by unfold b m radix; omega
  obtain ⟨r, hr, er, dr⟩ := shortEval_sound hp ha hb hb'
  have h2 := reduceRow_sound hm ha hr u (b:=b) (by unfold b m radix; omega)
  obtain ⟨s, hs, es, ds⟩ := h2
  change clean (p^2) b p (reduceRow (p^2) b a (shortEval (p^2) b a p) u) a = true at h
  rw [er, es] at h
  have vs := clean_sound ha (r:=s) (fun i hi => (hs i hi).trans_lt (by unfold b m radix; omega)) h
  rw [vs] at ds
  obtain ⟨U, hU⟩ := red_surj (p^2) (word (p^2) u)
  refine ⟨U, ?_⟩
  rw [red_sub, red_mul, hU, show red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) by simp [red]]
  convert dvd_add (dvd_mul_of_dvd_right dr (word (p^2) u)) ds using 1
  ring

end SunEven11000

namespace SunEven11000

/-! A certificate for degree n with p ∣ n transports to np by composition
with X^p. Remove repeated powers of p before checking the numerical data. -/

def Carries (p n : ℕ) : Prop :=
  ∃ U : ℤ[X], red (p^2) (P (n/p)) ∣ red (p^2) (U * P n - C (p : ℤ))

lemma transport {p n : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (h : Carries p n) : Carries p (n*p) := by
  obtain ⟨U,Q,hQ⟩ := h
  obtain ⟨V,hV⟩ := red_surj (p^2) ((red (p^2) U).comp (X^p))
  have hc : red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) := by simp [red]
  rw [red_sub, red_mul, hc] at hQ
  have H := congrArg (fun f : (ZMod (p^2))[X] => f.comp (X^p)) hQ
  simp only [sub_comp, mul_comp, C_comp] at H
  rw [← sparse hp (n / p), Nat.div_mul_cancel hn] at H
  refine ⟨V, Q.comp (X^p), ?_⟩
  rw [red_sub, red_mul, hc, hV, sparse hp n, Nat.mul_div_cancel _ hp.pos]
  exact H

def shrink (p n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => if n%(p*p)=0 then shrink p (n/p) k else n

lemma shrink_sound {p n : ℕ} (hp : p.Prime) (k : ℕ) (h : Carries p (shrink p n k)) :
    Carries p n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [shrink] at h
    split at h
    · rename_i h0
      obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero h0
      have he : n=(a*p)*p := by rw [ha]; ring
      rw [he, Nat.mul_div_cancel _ hp.pos] at h
      rw [he]
      exact transport hp (dvd_mul_left _ _) (ih h)
    · exact h

/- The scalar z packs the coefficients of U as base-p digits, with the
highest-degree coefficient stored in the least significant digit. -/
def unpack (p z : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => z%p :: unpack p (z/p) k

def route (v p : ℕ) (u : List ℕ) : Bool :=
  if v%p=0 ∧ 1 < v/p ∧ 5*(v/p)^2 < v then shortCheck (v/p) p u
  else verify v p u

lemma route_sound {p v : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < v/p)
    (h : route v p u = true) : Carries p v := by
  unfold route at h
  split at h
  · rename_i hf
    have H := shortCheck_sound hp ha h
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hf.1)] at H
    exact H
  · exact verify_sound hp ha h

def quick (n p z : ℕ) : Bool :=
  let v := shrink p n 14
  decide (0 < v/p) && route v p (unpack p z (v/p))

lemma quick_sound {n p z : ℕ} (hp : p.Prime) (h : quick n p z = true) :
    Carries p n := by
  simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at h
  exact shrink_sound hp 14 (route_sound hp h.1 h.2)

end SunEven11000

/- Binary lower bound and reciprocal transfer: from
reductions/oeis-a002893.R3.lean (@teamwong111), namespace changed.
This source also credits the mathematics.distributed.systems project,
OeisA002893.lean, Copyright (c) 2026, released under the Apache 2.0 license:
https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean -/

namespace SunEven11000.Binary

lemma val_central_succ (n : ℕ) :
    padicValNat 2 (n+1) + padicValNat 2 (n+1).centralBinom =
      1 + padicValNat 2 n.centralBinom := by
  have hr := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ n)
  have ho : padicValNat 2 (2*n+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simpa only [padicValNat.mul (Nat.succ_ne_zero _) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (show 2 * (2*n+1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by decide : 2 ≠ 0) (show 2*n+1 ≠ 0 by omega), padicValNat_self,
    ho, add_zero] using hr

lemma val_central_bound {k n : ℕ} (h : k ≤ n) :
    padicValNat 2 n.centralBinom + k ≤ padicValNat 2 k.centralBinom + n := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ m h ih =>
    have := val_central_succ m
    omega

end SunEven11000.Binary
open Polynomial Finset

namespace SunEven11000.Binary

lemma central_digit_sum (n : ℕ) :
    padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := n) (n := n)
  have hd : (Nat.digits 2 (2*n)).sum = (Nat.digits 2 n).sum := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
      simp
  rw [Nat.centralBinom_eq_two_mul_choose]
  rw [← two_mul n, hd] at h
  simpa using h

lemma val_central_twice (n : ℕ) : padicValNat 2 (2*n).centralBinom = padicValNat 2 n.centralBinom := by
  rw [central_digit_sum, central_digit_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
    simp

lemma val_central_twice_add_one (n : ℕ) :
    padicValNat 2 (2*n+1).centralBinom = 1 + padicValNat 2 n.centralBinom := by
  have h := val_central_succ (2*n)
  rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*n+1), zero_add, val_central_twice] at h
  exact h

lemma val_central_weight (r : ℕ) {n k : ℕ} (hk : k < n) (hd : 2^r ∣ n) :
    2^r * padicValNat 2 n.centralBinom + k ≤
      2^r * padicValNat 2 k.centralBinom + n := by
  induction r generalizing n k with
  | zero =>
    simpa using val_central_bound hk.le
  | succ r ih =>
    obtain ⟨t, ht⟩ := hd
    let m := 2^r * t
    have hn : n = 2*m := by rw [ht, pow_succ' 2 r, mul_assoc]
    have hm : 2^r ∣ m := ⟨t, rfl⟩
    rw [hn] at hk ⊢
    let l := k/2
    have hl : l < m := by dsimp [l]; omega
    have hi := ih hl hm
    have hcases : k = 2*l ∨ k = 2*l+1 := by dsimp [l]; omega
    rw [pow_succ' 2 r, val_central_twice]
    have hp : 0 < 2^r := by positivity
    rcases hcases with he | ho
    · rw [he, val_central_twice]
      nlinarith only [hi]
    · rw [ho, val_central_twice_add_one]
      nlinarith only [hi, hp]

lemma val_central_gap {n k d r : ℕ} (hk : k < n) (hd : 2^r ∣ n) (hlt : d < 2^r) :
    d * padicValNat 2 n.centralBinom < d * padicValNat 2 k.centralBinom + (n-k) := by
  have h := val_central_weight r hk hd
  by_cases hc : padicValNat 2 n.centralBinom ≤ padicValNat 2 k.centralBinom
  · have := Nat.mul_le_mul_left d hc
    omega
  · let e := padicValNat 2 n.centralBinom - padicValNat 2 k.centralBinom
    have he : e + padicValNat 2 k.centralBinom = padicValNat 2 n.centralBinom := by dsimp [e]; omega
    have he0 : 0 < e := by dsimp [e]; omega
    rw [← he, mul_add] at h ⊢
    have := Nat.mul_lt_mul_of_pos_right hlt he0
    omega

/-- Expand the power of a sum. The strict valuation gain from each chosen
term adds up to a full extra factor of two in every product. -/
lemma sum_power_dvd {R : Type*} [CommRing R] {a : R} {d s : ℕ} (hd : 0 < d)
    (ha : (2 : R) ∣ a^d) (t : Finset ℕ) (c : ℕ → R) (v : ℕ → ℕ)
    (hc : ∀ j ∈ t, (2 : R)^(v j) ∣ c j)
    (hv : ∀ j ∈ t, d*s < d*v j + j) :
    (2 : R)^(d*s+1) ∣ (∑ j ∈ t, c j * a^j)^d := by
  classical
  rw [Finset.sum_pow']
  apply Finset.dvd_sum
  intro p hp
  have hp' (i : Fin d) := Fintype.mem_piFinset.mp hp i
  let V := ∑ i : Fin d, v (p i)
  let J := ∑ i : Fin d, p i
  have hE : d*(d*s+1) ≤ d*V + J := by
    have he := Finset.sum_le_sum (s := (univ : Finset (Fin d)))
      (fun i _ => Nat.succ_le_iff.mpr (hv (p i) (hp' i)))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum, V, J] using he
  have hbound : d*s+1 ≤ V+J/d := by
    by_cases hh : d*s+1 ≤ V
    · exact hh.trans (Nat.le_add_right _ _)
    · let e := d*s+1-V
      have hsum : e+V=d*s+1 := by dsimp [e]; omega
      rw [← hsum, mul_add] at hE
      have hdiv : e ≤ J/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
      omega
  have hC : (2 : R)^V ∣ ∏ i : Fin d, c (p i) := by
    simpa only [V, prod_pow_eq_pow_sum] using
      (Finset.prod_dvd_prod_of_dvd (s := (univ : Finset (Fin d)))
        (fun i => (2 : R)^(v (p i))) (fun i => c (p i)) (fun i _ => hc _ (hp' i)))
  have hA : (2 : R)^(J/d) ∣ a^J := by
    have h1 := pow_dvd_pow_of_dvd ha (J/d)
    rw [← pow_mul] at h1
    exact h1.trans (pow_dvd_pow a (Nat.mul_div_le J d))
  apply (pow_dvd_pow (2 : R) hbound).trans
  rw [pow_add, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact mul_dvd_mul hC hA

lemma root_power {q : ℤ[X]} {d : ℕ}
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    (2 : AdjoinRoot q) ∣ (AdjoinRoot.root q)^d := by
  have h : C (2 : ℤ) ∣ X^d-q := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have hz : (X^d-q).map (Int.castRingHom (ZMod 2)) = 0 := by simp [hmod]
    simpa using congrArg (fun f : (ZMod 2)[X] => f.coeff i) hz
  simpa [map_ofNat] using map_dvd (AdjoinRoot.mk q) h

lemma scalar_dvd {q : ℤ[X]} (hm : q.Monic) (hd : 0 < q.natDegree) {a b : ℤ}
    (h : (a : AdjoinRoot q) ∣ (b : AdjoinRoot q)) : a ∣ b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨((AdjoinRoot.modByMonicHom hm) w).coeff 0, ?_⟩
  have hr : (AdjoinRoot.mk q) (C b) = a • w := by simpa [zsmul_eq_mul] using hw
  have hr' := congrArg (fun z => ((AdjoinRoot.modByMonicHom hm) z).coeff 0) hr
  have hb : (C b : ℤ[X]) %ₘ q = C b := (modByMonic_eq_self_iff hm).mpr
    (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hd))
  simp only [AdjoinRoot.modByMonicHom_mk, hb, coeff_C_zero, map_smul, coeff_smul] at hr'
  simpa [zsmul_eq_mul] using hr'

/-- A monic factor reducing to X^d cannot have positive degree below the
largest power of two dividing the degree of the original polynomial. -/
lemma small_degree_not_dvd {n r d : ℕ} (hd : 2^r ∣ n) (hdpos : 0 < d) (hlt : d < 2^r)
    {q : ℤ[X]} (hm : q.Monic) (hdeg : q.natDegree = d)
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    ¬ q ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  intro h
  let s := padicValNat 2 n.centralBinom
  let a := AdjoinRoot.root q
  let c (j : ℕ) : AdjoinRoot q := ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : AdjoinRoot q)
  let v (j : ℕ) := padicValNat 2 (n-j).centralBinom
  let terms := (range (n+1)).erase 0
  have hw (j : ℕ) (hj : j ∈ terms) : d*s < d*v j+j := by
    have hjn : j ≤ n := by simpa using (mem_of_mem_erase hj : j ∈ range (n+1))
    have hjpos : j ≠ 0 := ne_of_mem_erase hj
    have hv := val_central_gap (k := n-j) (n := n) (by omega) hd hlt
    simpa only [s, v, Nat.sub_sub_self hjn] using hv
  have hc (j : ℕ) (_ : j ∈ terms) : (2 : AdjoinRoot q)^(v j) ∣ c j := by
    have hB : (2 : AdjoinRoot q) ^ padicValNat 2 (n-j).centralBinom ∣
        ((n-j).centralBinom : AdjoinRoot q) := by
      exact_mod_cast (map_dvd (Nat.castRingHom (AdjoinRoot q)) (pow_padicValNat_dvd (p:=2) (n:=(n-j).centralBinom)))
    simpa [c, v] using dvd_mul_of_dvd_right hB ((n.choose (n-j):AdjoinRoot q)^2)
  have hrest := sum_power_dvd hdpos (root_power hmod) terms c v hc hw
  have hsum : ∑ j ∈ range (n+1), c j * a^j = 0 := by
    simpa [c, a] using (AdjoinRoot.mk_eq_zero (f := q)).mpr h
  have hadd := sum_erase_add (range (n+1)) (fun j => c j * a^j) (by simp : 0 ∈ range (n+1))
  rw [hsum] at hadd
  have hrest' : ∑ j ∈ terms, c j * a^j = -(n.centralBinom : AdjoinRoot q) := by
    simpa only [terms, c, Nat.sub_zero, Nat.choose_self, one_pow, one_mul, pow_zero, mul_one]
      using eq_neg_of_add_eq_zero_left hadd
  change (2 : AdjoinRoot q)^(d*s+1) ∣ (∑ j ∈ terms, c j * a^j)^d at hrest
  rw [hrest', neg_pow, IsUnit.dvd_mul_left (IsUnit.pow d isUnit_neg_one)] at hrest
  have hi : ((2^(d*s+1) : ℕ) : ℤ) ∣ (n.centralBinom^d : ℕ) := by
    apply scalar_dvd hm (by omega)
    simpa using hrest
  have hn : 2^(padicValNat 2 (n.centralBinom^d)+1) ∣ n.centralBinom^d := by
    rw [padicValNat.pow]
    exact_mod_cast hi
  exact pow_succ_padicValNat_not_dvd (p := 2) (pow_ne_zero d (Nat.centralBinom_ne_zero n)) hn

end SunEven11000.Binary

open Polynomial Finset
namespace SunEven11000.Binary

lemma lift_reverse_factor {F : ℤ[X]} {G q : ℚ[X]} {n : ℕ}
    (hF : F.Monic) (hfr : F.map (algebraMap ℤ ℚ) = G.reverse)
    (h2 : F.map (Int.castRingHom (ZMod 2)) = X ^ n)
    (hG : G.coeff 0 ≠ 0) (hdvd : q ∣ G) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧ P ∣ F := by
  obtain ⟨s, hs⟩ := hdvd
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hs, mul_coeff_zero] at hG
    exact left_ne_zero_of_mul hG
  have hrev : q.reverse ∣ F.map (algebraMap ℤ ℚ) :=
    ⟨s.reverse, by rw [hfr, hs, reverse_mul_of_domain]⟩
  have hqn : q.reverse ≠ 0 := ne_zero_of_dvd_ne_zero (hF.map _).ne_zero hrev
  let u := q.reverse * C q.reverse.leadingCoeff⁻¹
  have um : u.Monic := monic_mul_leadingCoeff_inv hqn
  have ua : Associated u q.reverse :=
    (associated_mul_isUnit_left_iff (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)).isUnit)).mpr (Associated.refl _)
  have ud : u ∣ F.map (algebraMap ℤ ℚ) := ua.dvd_iff_dvd_left.mpr hrev
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF ud
  rw [um.leadingCoeff, C_1, mul_one] at hP
  have pm : P.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (hP ▸ um)
  have pd : P ∣ F := hF.dvd_of_fraction_map_dvd_fraction_map pm (hP ▸ ud)
  have hd : P.natDegree = q.natDegree := by
    rw [← pm.natDegree_map (algebraMap ℤ ℚ), hP]
    dsimp only [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)), reverse_natDegree,
      natTrailingDegree_eq_zero.mpr (.inr hq0), Nat.sub_zero]
  refine ⟨P, pm, hd, ?_, pd⟩
  have div := map_dvd (Int.castRingHom (ZMod 2)) pd
  rw [h2] at div
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow (prime_X (R := ZMod 2)) n).mp div
  have eq := eq_of_monic_of_associated (pm.map _) (monic_X_pow k) hassoc
  have hk := congrArg natDegree eq
  rw [pm.natDegree_map, natDegree_X_pow, hd] at hk
  rwa [hk]

lemma reverse_factor (n : ℕ) {q : ℚ[X]}
    (hq : q ∣ ∑ k ∈ range (n+1), C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℚ) * X^k) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧
      P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  let A (k : ℕ) := n.choose k ^ 2 * k.centralBinom
  let F : ℤ[X] := ∑ j ∈ range (n+1), C (A (n-j) : ℤ) * X^j
  let G : ℚ[X] := ∑ k ∈ range (n+1), C (A k : ℚ) * X^k
  have hcf (k : ℕ) : F.coeff k = if k ≤ n then (A (n-k) : ℤ) else 0 := by
    dsimp only [F]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hcg (k : ℕ) : G.coeff k = if k ≤ n then (A k : ℚ) else 0 := by
    dsimp only [G]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hz : A 0 = 1 := by simp [A]
  have hdF : F.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcf,hi.not_ge]) (by simp [hcf,hz])
  have hdG : G.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcg,hi.not_ge])
    (by simpa [hcg,A] using (Nat.centralBinom_pos n).ne')
  have hm : F.Monic := by rw [Monic, ← coeff_natDegree, hdF, hcf]; simp [hz]
  have hr : F.map (algebraMap ℤ ℚ) = G.reverse := by
    ext k
    rw [coeff_map, hcf, coeff_reverse, hdG]
    by_cases hk : k ≤ n
    · rw [if_pos hk, revAt_le hk, hcg, if_pos (Nat.sub_le _ _)]
      simp
    · rw [if_neg hk, revAt_eq_self_of_lt (by omega), hcg, if_neg hk, map_zero]
  have hmod : F.map (Int.castRingHom (ZMod 2)) = X ^ n := by
    ext k
    rw [coeff_map, hcf, coeff_X_pow]
    by_cases hk : k = n
    · subst k; simp [hz]
    by_cases hkn : k ≤ n
    · have hd : 2 ∣ A (n-k) :=
        dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega)) _
      simpa [hk, hkn] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    · simp [hk, hkn]
  exact lift_reverse_factor hm hr hmod (by simp [hcg,hz]) hq

end SunEven11000.Binary
open Polynomial Finset OMA.S_oeis_a002893

namespace SunEven11000

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

end SunEven11000

namespace SunEven11000

/- Trial division up to 104 suffices for the primes used here. -/
def primeCheck (p : ℕ) :=
  if p ≤ 104 then decide p.Prime
  else decide (p < 105^2 ∧ p.Coprime (Nat.factorial 104))

lemma primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlo
    rw [decide_eq_true_eq] at h
    obtain ⟨hhi,hc⟩ := h
    by_contra hn
    have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have he := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    nlinarith

end SunEven11000

namespace SunEven11000

lemma lucas (n p : ℕ) [Fact p.Prime] (hb : n%p*2 < p) :
    red p (P n) = red p (P (n/p))^p * red p (P (n%p)) := by
  have he := lucas_product (a:=n/p) hb
  rw [Nat.mul_comm (n/p) p, Nat.div_add_mod] at he
  exact he


abbrev Chain := List (ℕ × ℕ)

def accepts (n r : ℕ) : ℕ → Chain → Bool
  | d, [] => decide (2^r ∣ n ∧ d < 2^r)
  | d, (p,u)::tail =>
      decide (primeCheck p = true ∧ d < p ∧ n%p*2 < p) &&
        quick n p u && accepts n r (n%p) tail

lemma excludes {n d : ℕ} {e : ℕ} {chain : Chain} {A : ℤ[X]} (hm : A.Monic)
    (hdiv : A ∣ P n) (hmod : red 2 A = X^A.natDegree) (hpos : 0 < A.natDegree)
    (hdeg : A.natDegree ≤ d) (h : accepts n e d chain = true) : False := by
  induction chain generalizing d with

  | nil =>
    simp only [accepts, decide_eq_true_eq] at h
    exact Binary.small_degree_not_dvd h.1 hpos (hdeg.trans_lt h.2) hm rfl hmod hdiv
  | cons edge tail ih =>
    obtain ⟨p,u⟩ := edge
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hd,hb⟩,hv⟩,ht⟩ := h
    have hp := primeCheck_sound hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨U,hU⟩ := quick_sound hp hv
    have H := cluster_support hp hm (Pmd (n/p)).1 hdiv (hdeg.trans_lt hd) (lucas n p hb) hU
    have hG := (Pmd (n%p)).1
    have hi := natDegree_le_of_dvd H (show red p (P (n%p)) ≠ 0 from (hG.map _).ne_zero)
    rw [red, hm.natDegree_map, red, hG.natDegree_map, (Pmd _).2] at hi
    exact ih hi ht

lemma checked {n : ℕ} (e : ℕ) (chain : Chain)
    (h : (decide (0 < n) && accepts n e (n/2) chain) = true) : Irreducible (g n) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hdeg := g_natDegree n
  have hp : 0 < (g n).natDegree := by omega
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hp)
    (not_isUnit_of_natDegree_pos _ hp)).mpr
  intro f _hf hfdeg hfdiv
  rw [mem_Ioc, hdeg] at hfdeg
  obtain ⟨A, hm, ha, hmod, hdiv⟩ := Binary.reverse_factor n hfdiv
  rw [← ha] at hfdeg hmod
  exact excludes hm (n:=n) hdiv hmod hfdeg.1 hfdeg.2 h.2

end SunEven11000

namespace SunEven11000


def allValid : ℕ → List (ℕ × Chain) → Bool
  | _, [] => true
  | l, (e,ps)::ts => accepts l e (l/2) ps && allValid (l+2) ts

abbrev Scope (l u : ℕ) : Prop :=
  ∀ n : ℕ, l ≤ n → n < u → n % 2 = 0 → Irreducible (g n)

lemma certify (l : ℕ) (ts : List (ℕ × Chain)) (h : allValid l ts = true)
    (hlo : l % 2 = 0) (hp : 0 < l) : Scope l (l + 2*ts.length) := by
  intro n hl hu hn
  induction ts generalizing l with
  | nil => simp at hu; omega
  | cons t ts ih =>
    obtain ⟨e, ps⟩ := t
    rw [allValid, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl | hlt
    · exact checked e ps (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hp, h.1⟩)
    · rw [List.length_cons] at hu
      exact ih (l+2) h.2 (by omega) (by omega) (by omega) (by omega)

lemma append {l m u : ℕ} (a : Scope l m) (b : Scope m u) : Scope l u := by
  intro n hl hu hn
  rcases lt_or_ge n m with hm | hm
  · exact a n hl hm hn
  · exact b n hm hu hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10002 : Scope 10002 10010 :=
  certify 10002 [
    (1, [(9973,4959),(1667,6671621926014367003)]),
    (2, [(9973,3769),(61,54080285586410094619252424370226312976769593372718423655433223632434317426863226409297040643332365887140567442955298855703593791135597560383924559819572595333269549281782179937251045908230632243955145072882529015240614570871298673468967938954125523174466982628870886610330078029772161654051963)]),
    (1, [(9973,6982),(5003,1511052)]),
    (3, [(10007,9173)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10010 : Scope 10010 10018 :=
  certify 10010 [
    (1, [(10009,834)]),
    (2, [(10009,4863)]),
    (1, [(10009,4339),(1669,10949271275448467448)]),
    (5, [(10009,8007)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10018 : Scope 10018 10026 :=
  certify 10018 [
    (1, [(10009,2568),(5009,547186)]),
    (2, [(10009,7709),(167,22010413438394265518386933514475684193758752111409520281488262299935272794121387481215817066289544404664997309094358169513819478770443)]),
    (1, [(10009,9617),(5011,12970462)]),
    (3, [(10009,7889),(179,269557917979777951959760190378654137841113987763002382680437662855967239052893248110151336639029920277200661724348824897366111)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10026 : Scope 10026 10034 :=
  certify 10026 [
    (1, [(10009,7585),(557,465569320618623386351356271176254238340308237073)]),
    (2, [(10009,3944),(109,8400889116296956601461397165384561093993030141754908749228967627482400473071579413521690620172043713479547584202406576025635357006628420698554427417713085167934764851601279860963547400010)]),
    (1, [(10009,670),(59,9020512338699834900814422183783540208054161934142100355725073830864081502753678454885360952264388759699336854021751226551887960748064059361075027675972242563011921925962959699844846392823696248488014572663218414570748645105188087841712468275707806016815475748221431052139956256191597378873862284831666)]),
    (4, [(10009,2640),(1433,12116929274785676050383)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10034 : Scope 10034 10042 :=
  certify 10034 [
    (1, [(10009,323),(173,22741455534080456880233015401981410852204952016997087417530074345413310591536158014534340100962714446268588630848094647480807309)]),
    (2, [(10009,5409),(193,70560273179146016900368694331386915829869918354176693372588531512699457882742883448127356780706503284428496947621739782)]),
    (1, [(10037,4182)]),
    (3, [(10039,5856)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10042 : Scope 10042 10050 :=
  certify 10042 [
    (1, [(10039,4017),(5021,21975596)]),
    (2, [(10039,6225),(3347,2453132691)]),
    (1, [(10039,3011),(5023,7932781)]),
    (6, [(10039,5304)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10050 : Scope 10050 10058 :=
  certify 10050 [
    (1, [(10039,5775),(773,31731980278774407714474902619463149185)]),
    (2, [(10039,6722),(359,35746455486968654476149399183293380087124871017168435918332193540664877)]),
    (1, [(10039,7701),(457,18921873982413782405135637462595114369159183265214964396350)]),
    (3, [(10039,2467),(419,6818750857718872741668433087060238991588991415525281983953098)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10058 : Scope 10058 10066 :=
  certify 10058 [
    (1, [(10039,3513),(107,49173680717573132000067884562539929637508101693073432295447337782271267540312883528507854754931527323810402005430112364114908087717860195757415510061530631461680823356406410515765900226469443)]),
    (2, [(10039,1263),(503,31798610601258918826347515781822658723624445864629652)]),
    (1, [(10061,4192)]),
    (4, [(10061,14)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10066 : Scope 10066 10074 :=
  certify 10066 [
    (1, [(10061,9760),(719,4011634340609899424314418779402168750471)]),
    (2, [(10067,9228)]),
    (1, [(10069,839)]),
    (3, [(10069,6884)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10074 : Scope 10074 10082 :=
  certify 10074 [
    (1, [(10069,1879),(73,64078266384162846821137372276597692387408196283392744608958441196727467084388168563748614045394418180425842695271902633437184657782580521023490599611669126015151000531849995798117917112370437002668491307507667817268574558734306374384890044071483957881040579)]),
    (2, [(10069,1568),(229,1626208132324053999941422182174203545962673309650309236066048232301992743761381256388200411993388732998)]),
    (1, [(10069,5508),(5039,798650)]),
    (5, [(10079,9239)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10082 : Scope 10082 10090 :=
  certify 10082 [
    (1, [(10079,1189),(71,4108)]),
    (2, [(10079,1132),(2521,4257074369728)]),
    (1, [(10079,5144),(41,3685408078)]),
    (3, [(10079,1866),(97,114375112309117210078980413178165739408741431623903312291824148269681667486222968332286665093229654567908456349948199151552961611763432494919612945164855881780214354210101490047030322596876917106415069544749)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10090 : Scope 10090 10098 :=
  certify 10090 [
    (1, [(10079,10037),(1009,252256222702311510739529002543)]),
    (2, [(10091,9250)]),
    (1, [(10093,841)]),
    (4, [(10093,3500)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10098 : Scope 10098 10106 :=
  certify 10098 [
    (1, [(10093,8764),(439,5402593770367074395862467850665398451878810825457388434685863)]),
    (2, [(10099,5891)]),
    (1, [(10099,4478),(5051,21438563)]),
    (3, [(10103,9261)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10106 : Scope 10106 10114 :=
  certify 10106 [
    (1, [(10103,4991),(163,74391584994711988522599156949975123067893394839408200104450616755932116765900001786838686240427204556662088303237809752743370595506274291)]),
    (2, [(10103,6273),(19,569326071508433048474490449196100876)]),
    (1, [(10103,4863),(337,3793581574873615309008323301662433970571964850256321345788971140235650559688)]),
    (7, [(10111,5898)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10114 : Scope 10114 10122 :=
  certify 10114 [
    (1, [(10111,6393),(389,3469553105216963060312930627931220112413948311260348914156358221046)]),
    (2, [(10111,5407),(281,3794640372802713229975143234332212897585643154421223240306299108642902200426495697117901)]),
    (1, [(10111,5739),(5059,9617141)]),
    (3, [(10111,1219),(3371,27794045522)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10122 : Scope 10122 10130 :=
  certify 10122 [
    (1, [(10111,6503),(241,5121510448109390662584396895551752644992221147825461093175399578360925825097608174922432119483451357)]),
    (2, [(10111,1002),(2531,23559212680358)]),
    (1, [(10111,8062),(83,248870110884952410104550551713287200039532577713439469293470683378578339847475369456955896426408522785857734157404550764942249609259355706439031172589953225745466012983243521438920220977756241003382089253107041350165205597805297150622)]),
    (4, [(10111,6800),(211,1365412552369652271773021904896837787418878085382946083157500344043925857460120694618728416686216997502854216232)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10130 : Scope 10130 10138 :=
  certify 10130 [
    (1, [(10111,1204),(1013,472619140044050880514284841841)]),
    (2, [(10111,1808),(149,1275258003874255399328090489651391472592021656855451461725011638560466284843330664791819175954027358222197432975835929928242418409411763606710400716)]),
    (1, [(10133,4222)]),
    (3, [(10133,133)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10138 : Scope 10138 10146 :=
  certify 10138 [
    (1, [(10133,3704),(137,35383690407649001979334969153761762648289271979244573318674594411542928154261295922549263701233037061821790712286215346178677643855357003839578181955719665706)]),
    (2, [(10139,9294)]),
    (1, [(10141,845)]),
    (5, [(10141,6268)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10146 : Scope 10146 10154 :=
  certify 10146 [
    (1, [(10141,9287),(89,1610084045625316322110936898961864659007286029183597112678760026717253484580876785099919165885709234735075668744024949843104963322649092741060147539063305242748744816843571890381014872886198557213752287044743099430498588029)]),
    (2, [(10141,8625),(59,24858652732052849187706877867219148575853410000968016509761853828605438270273100908394960954871280199425933219113487384575430827173381949743197268968800257258446766275536918955530909747098873304395344518550705467237055910335602451141881918766133405490240395579504975525070291513031472175282106666075550855)]),
    (1, [(10141,4423),(199,1730270829990788496390890133335697883216649558429860576345292619350451834390180054795166001884347918902536551344399940)]),
    (3, [(10151,9305)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10154 : Scope 10154 10162 :=
  certify 10154 [
    (1, [(10151,9663),(5077,10423528)]),
    (2, [(10151,4206),(2539,35291324218555)]),
    (1, [(10151,121),(1693,11594911848082529664)]),
    (4, [(10159,5926)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10162 : Scope 10162 10170 :=
  certify 10162 [
    (1, [(10159,3205),(5081,402776)]),
    (2, [(10163,9316)]),
    (1, [(10163,321),(107,3396032686027397527728310752307179066668631214924973311998132401959596928315256074866715904587378621513457915866907999729346145495830653610482688821498488659479723463632929200969341624645947160)]),
    (3, [(10163,7742)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10170 : Scope 10170 10178 :=
  certify 10170 [
    (1, [(10169,4237)]),
    (2, [(10169,5457)]),
    (1, [(10169,9989),(5087,738782)]),
    (6, [(10169,3631)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10178 : Scope 10178 10186 :=
  certify 10178 [
    (1, [(10177,848)]),
    (2, [(10177,998)]),
    (1, [(10181,4242)]),
    (3, [(10181,6029)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10186 : Scope 10186 10194 :=
  certify 10186 [
    (1, [(10181,8305),(463,31759710040197087495067077019406824075905026329605895554992)]),
    (2, [(10181,7937),(283,18058570269677822452175469614680894461968164910917772543911252420280687228011543861868754)]),
    (1, [(10181,6157),(1019,1109089317110266046334164424398)]),
    (4, [(10181,2167)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10194 : Scope 10194 10202 :=
  certify 10194 [
    (1, [(10193,4247)]),
    (2, [(10193,4081)]),
    (1, [(10193,4672),(5099,24064450)]),
    (3, [(10193,1787)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10202 : Scope 10202 10210 :=
  certify 10202 [
    (1, [(10193,69),(5101,701693)]),
    (2, [(10193,5466),(2551,13081269877924)]),
    (1, [(10193,6573),(157,5638638040952441702233195219798766373036771667716028540204048912732166084619247345289232793583142475980130699568469659081353191020626986206569)]),
    (5, [(10193,7587)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10210 : Scope 10210 10218 :=
  certify 10210 [
    (1, [(10193,7137),(1021,697311707048333277200397554829)]),
    (2, [(10211,9360)]),
    (1, [(10211,3464),(5107,1175402)]),
    (3, [(10211,6696)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10218 : Scope 10218 10226 :=
  certify 10218 [
    (1, [(10211,3865),(131,696310785353030521240661588243122598774560855159894765287964769246058824873818352854064003958436699129200053183052996323175797338524666434769573507726122964002099966)]),
    (2, [(10211,9726),(73,492122970485264315434770934889337236290953400638699907125156352507749404151285935476662041366611610920649060322376396226639531348035140153695806872611763322805788872108521815008367864697979403652482645843290511902711831945323455352314034166400910830344472589181)]),
    (1, [(10211,1274),(269,191039646794260933142070742554944482972033935506195698784058225798894471952174979857849767499)]),
    (4, [(10223,9371)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10226 : Scope 10226 10234 :=
  certify 10226 [
    (1, [(10223,468),(5113,19667739)]),
    (2, [(10223,8022),(2557,40040302248879)]),
    (1, [(10223,6887),(193,2642603311897731531522300564578365427515037537249303941331153463309848758770985541647356626785514082658006745122930431689)]),
    (3, [(10223,4004),(1279,1856908028927277712575939)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10234 : Scope 10234 10242 :=
  certify 10234 [
    (1, [(10223,4476),(379,2825324530729229111768935563630846802143314879878471375036210123100937)]),
    (2, [(10223,8347),(853,83144876991667429056464041081948762)]),
    (1, [(10223,5172),(5119,23626888)]),
    (11, [(10223,3034)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10242 : Scope 10242 10250 :=
  certify 10242 [
    (1, [(10223,1565),(569,28728243446620428892704331896392666294126567154884)]),
    (2, [(10243,5975)]),
    (1, [(10243,3627),(109,48393194468229886730648659259119500779506032055364882836164540306481648494818385302647009378862175909123333553993599988694153414700880265407921016914281935154850179608884417665829935357018618)]),
    (3, [(10247,9393)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10250 : Scope 10250 10258 :=
  certify 10250 [
    (1, [(10247,9436),(277,1848377816666555083414336029234376525125881209396830114392431780261445582673370161340972478)]),
    (2, [(10247,6349),(233,88869846472938659542193584587042717326142679730447997444074183300120066276606526305623799392459994406973)]),
    (1, [(10253,4272)]),
    (4, [(10253,6504)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10258 : Scope 10258 10266 :=
  certify 10258 [
    (1, [(10253,3543),(223,206393421462840078302762247398369036921474843321929624813930697488606369054348030426254145128408944416013922)]),
    (2, [(10259,9404)]),
    (1, [(10259,7029),(733,8396848521816252181624472079928928835842)]),
    (3, [(10259,5013)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10266 : Scope 10266 10274 :=
  certify 10266 [
    (1, [(10259,1825),(59,132076638665684372244727453358837148925464519284588828252089520905899635024999779622553075524765747061239380069162010173218803179797707527021052262462786446020752314569499216046844976616873326720333777673230893358040847842580820088999489692793432537050603274079712814268180963839494453357857022371240596684893)]),
    (2, [(10267,5989)]),
    (1, [(10267,1661),(79,4230616795158817934821118613544885906636083582320290466080542951115380214376938804163297443709093612059867477176746182936448170483113537224589528998741018556596823320469790182367499682278865690206131215212855267334677864444529604377280736656558656)]),
    (5, [(10271,9415)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10274 : Scope 10274 10282 :=
  certify 10274 [
    (1, [(10273,856)]),
    (2, [(10273,3013)]),
    (1, [(10273,6604),(571,32502319731965699810296278185542984412951686414475)]),
    (3, [(10273,1793)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10282 : Scope 10282 10290 :=
  certify 10282 [
    (1, [(10273,7474),(97,1138000693440422127854558783656170127774580568643973515669063511566237380017632304032300800491620456879440007172962390215798635745430113266503666450422222143115199223998762848201880107010502176252320921550597773)]),
    (2, [(10273,3545),(857,93392090028133354490602335055692178)]),
    (1, [(10273,1659),(139,173548541419685673407498230330612364554182801592486843158021627912663333667775375306689741601922160725224715534695688080039335975861968012623477399398960507688)]),
    (4, [(10273,5246)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10290 : Scope 10290 10298 :=
  certify 10290 [
    (1, [(10289,4287)]),
    (2, [(10289,9352)]),
    (1, [(10289,3495),(5147,16659562)]),
    (3, [(10289,5449)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10298 : Scope 10298 10306 :=
  certify 10298 [
    (1, [(10289,9172),(271,85365341716728015766538312614088562637766544643207077019454932225178643447158456912159407569)]),
    (2, [(10289,7294),(103,1362097218060685517041776252692896442183494054391982281917268940943157355797748732662775292664543577293195912052860473706304990583891905789085399236224768480820579301174383849604936654563609964623354092)]),
    (1, [(10301,4292)]),
    (6, [(10303,6010)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10306 : Scope 10306 10314 :=
  certify 10306 [
    (1, [(10303,3375),(5153,20931420)]),
    (2, [(10303,10105),(859,81065748252135000884786824328613512)]),
    (1, [(10303,5838),(1031,363264894178104488143797322470)]),
    (3, [(10303,8319),(1289,1512414975164695321024947)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10314 : Scope 10314 10322 :=
  certify 10314 [
    (1, [(10313,4297)]),
    (2, [(10313,793)]),
    (1, [(10313,7153),(67,121285837794493947875658236442402769113561558470900540635965990177489504457955645825627389349606973293448213248085193354269732360291165636236673403206596692131139690108528655425614981139949491771194755722661493901647857849002678690383668602907417727651963094976252066807541322076145)]),
    (4, [(10313,2474)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10322 : Scope 10322 10330 :=
  certify 10322 [
    (1, [(10321,860)]),
    (2, [(10321,7567)]),
    (1, [(10321,381),(1721,15542657065427245076)]),
    (3, [(10321,5001)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10330 : Scope 10330 10338 :=
  certify 10330 [
    (1, [(10321,10126),(1033,660348300778713025067516697083)]),
    (2, [(10331,9470)]),
    (1, [(10333,861)]),
    (5, [(10333,8962)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10338 : Scope 10338 10346 :=
  certify 10338 [
    (1, [(10337,4307)]),
    (2, [(10337,3199)]),
    (1, [(10337,5268),(5171,23635113)]),
    (3, [(10343,9481)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10346 : Scope 10346 10354 :=
  certify 10346 [
    (1, [(10343,6381),(739,12653034350636715924664027153930693202206)]),
    (2, [(10343,9648),(199,279695059458769924737087472974519921135016073098318086867450166029459593628591651426025057414102438531079582261843643767)]),
    (1, [(10343,9086),(131,46838315726172450936104516121596449553770853614227993465156551235854574773575646098610454985113471028519163189868338016764745568678758475496741858166667575039739408787)]),
    (4, [(10343,4123)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10354 : Scope 10354 10362 :=
  certify 10354 [
    (1, [(10343,4229),(167,450012931341291943681750232537957480445190203530447086925632757879076253493804670535884967310887922145257328942716728789264881141240755886)]),
    (2, [(10343,3990),(863,82218036724670706504206156373580809)]),
    (1, [(10357,863)]),
    (3, [(10357,9350)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10362 : Scope 10362 10370 :=
  certify 10362 [
    (1, [(10357,5248),(157,471178230072869443286628598031213723920965593298479331705870713972176924786305835432191909419802787562777398640165487744955133160842745894725540)]),
    (2, [(10357,4351),(2591,17617904748949)]),
    (1, [(10357,7815),(73,53520883871754561978610088000515880248867156571502689899377477395927176754124746586546842117648976788095940963736877126800097115964657516601397929251098498494230021961353709402739269952729062846446361414561879238114978089209721913359390538651790442563020517944926)]),
    (7, [(10357,7177)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10370 : Scope 10370 10378 :=
  certify 10370 [
    (1, [(10369,864)]),
    (2, [(10369,1078)]),
    (1, [(10369,8141),(41,495259874752183427013048341243057830690883734400241608275883244970044672443155782471684842774249144425356296148363821403721777469842465105909241547407658437675072239852392774898376908816477521593020278062097608923296377247152247012418625081171456990570431766483911179735473796392927647015703794401219232478071801375184763425245652368360303700486583688948833349622132902763965870085854331864413296618067131072)]),
    (3, [(10369,3158)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10378 : Scope 10378 10386 :=
  certify 10378 [
    (1, [(10369,7865),(5189,4085399)]),
    (2, [(10369,1632),(173,105758244135995232956208469585478682773055478866715263786380297648739047427804849857404562609016669233663728310327179542298997502501679)]),
    (1, [(10369,9382),(179,15286206062999648724040745163227727908497392064857540075629096566754432727172460457867244606052215156026077967492023944638598437817)]),
    (4, [(10369,677)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10386 : Scope 10386 10394 :=
  certify 10386 [
    (1, [(10369,1291),(577,12188352775723958166204613786453136343873733892862)]),
    (2, [(10369,9396),(577,21348633364718345762537074089450698453819063233894)]),
    (1, [(10369,7411),(1039,282985196177541194659539008957)]),
    (3, [(10391,9525)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10394 : Scope 10394 10402 :=
  certify 10394 [
    (1, [(10391,1955),(5197,545586)]),
    (2, [(10391,7857),(113,209652502564819183357821969370074379270363805575524207977450641190896012319048415647807711749316179561908007131338637782841912706413590110507375102231954855074286371226627287800526979867524)]),
    (1, [(10391,1634),(1733,26218859590377329909)]),
    (5, [(10399,6066)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10402 : Scope 10402 10410 :=
  certify 10402 [
    (1, [(10399,6175),(743,9991676216452470391976478847261949806352)]),
    (2, [(10399,8924),(17,75960236048321028779485202048257634280236952)]),
    (1, [(10399,6220),(2081,18153994681161514)]),
    (3, [(10399,10196),(1301,5642288714461972717087813)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10410 : Scope 10410 10418 :=
  certify 10410 [
    (1, [(10399,4541),(347,13157114611966297571505424445261159221345625564320569275583471558640846431259)]),
    (2, [(10399,6057),(137,1812858513820441292247116181165240050901987716800107231631396327432554158443050514445834760126847651911808261301539892498002626921493120217375958057946209371957247)]),
    (1, [(10399,2684),(127,24568159925754273726801168313632836240891582181497980831350727166367495073466505195611532568668866714695663403199974912495189278480922956642148996721230925804453554197872523)]),
    (4, [(10399,2454),(1301,7657096718427613964290404)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10418 : Scope 10418 10426 :=
  certify 10418 [
    (1, [(10399,4767),(5209,12808497)]),
    (2, [(10399,6),(521,1344754277270637933651580475610999142840112529739094924)]),
    (1, [(10399,9788),(193,895105308707223936402856301440337206720118500113344670313209397424204003878958021690096116963183482897969387657980470781903)]),
    (3, [(10399,7756),(1303,7845609705465018193379355)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10426 : Scope 10426 10434 :=
  certify 10426 [
    (1, [(10399,103),(401,32331773474942864375013684216108167000727986125606241484763020528247)]),
    (2, [(10427,9558)]),
    (1, [(10429,869)]),
    (6, [(10429,1822)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10434 : Scope 10434 10442 :=
  certify 10434 [
    (1, [(10433,4347)]),
    (2, [(10433,9616)]),
    (1, [(10433,54),(307,3098251420039786905845580601250097162746948826808971693513410622233099125433656349659)]),
    (3, [(10433,6970)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10442 : Scope 10442 10450 :=
  certify 10442 [
    (1, [(10433,2271),(227,1512155454696893767310028797759163535008292236334589334666805394582053834253207898821702520957102176886023739)]),
    (2, [(10433,4205),(373,226966506393299069162458792480620566639938114293400595770497500824598321)]),
    (1, [(10433,5493),(1741,2005491501021650972)]),
    (4, [(10433,2934)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10450 : Scope 10450 10458 :=
  certify 10450 [
    (1, [(10433,1034),(43,4138194275234857990673446860277658956994875297362756066291089498522484553384364118237997590307209170768137877387080655901201469556777727737143608190841810715025139173399233486709715165981373349066054919122760317176667686504546244443838479996481634803427963234949472661049868178356366859003311484456741862354847461669763308972633880908186177430543870881317375046452966335198038517153358980397548786)]),
    (2, [(10433,7212),(67,690105537598710397541843716859042607618125996157527908605133167151377906751472801893805368956387235709439958650772951737296081133545128410991531319247538530641421842636004424373737412276595972282011522276877027058634502253612670314699640738801157534771449143905144114372992448543601695)]),
    (1, [(10453,871)]),
    (3, [(10453,9813)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10458 : Scope 10458 10466 :=
  certify 10458 [
    (1, [(10457,4357)]),
    (2, [(10459,6101)]),
    (1, [(10459,9247),(5231,23901954)]),
    (5, [(10463,9591)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10466 : Scope 10466 10474 :=
  certify 10466 [
    (1, [(10463,3978),(5233,18642733)]),
    (2, [(10463,4274),(2617,28815869344659)]),
    (1, [(10463,10209),(349,7409524312088696004327974713102624957618012819099055818581682443243682184123)]),
    (3, [(10463,4865),(1163,103387946546185833076622939)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10474 : Scope 10474 10482 :=
  certify 10474 [
    (1, [(10463,9596),(5237,23817909)]),
    (2, [(10463,4062),(97,10625853236009978543829312498589913347894790572061911714016153589358529156816403667145635794455438790994060404611883360692756492248553983516939231249388229798354434919131197605920596127083984197826733680005955600636)]),
    (1, [(10477,873)]),
    (4, [(10477,7398)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10482 : Scope 10482 10490 :=
  certify 10482 [
    (1, [(10477,6775),(1747,28122142546871084456)]),
    (2, [(10477,10283),(2621,32008253590518)]),
    (1, [(10477,997),(107,1770787485758483470024513813563679539410065001152607134337294272805588632678149502215105117773789067495087701763316064284029666699902408681871141794975950472239156744472240192041768169621500170183844)]),
    (3, [(10487,9613)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10490 : Scope 10490 10498 :=
  certify 10490 [
    (1, [(10487,3412),(1049,1561727905793037197691041877709)]),
    (2, [(10487,8742),(61,586844503918656467491795074402022649679482190718218937474687918456951005801560875950844066761484737764250510231765638322027697737187139163936507548037471381402539432858225007992755756979751625182780024176178643189459967257965821715098542386780439974959256563588514298888968238221151486860345157288420504671)]),
    (1, [(10487,8762),(1499,54180267768083807178)]),
    (8, [(10487,2716)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10498 : Scope 10498 10506 :=
  certify 10498 [
    (1, [(10487,8854),(181,45599170330165617364019741960401350031757397251225427959477247076071991517859822334798312104615268198358940894050449683211611380448)]),
    (2, [(10499,9624)]),
    (1, [(10501,875)]),
    (3, [(10501,9876)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10506 : Scope 10506 10514 :=
  certify 10506 [
    (1, [(10501,9049),(103,20191094759087573840139901849473037153735866015760864149914400436103117144399291275227083207500966663230516051809799126040077099366917502947692476481263515973415152975395100358623656655389021235074488588829)]),
    (2, [(10501,8716),(71,745563846609088737391077663119033440507631269923894191779756307611059714604066837889523621285169447262650151516916774897110416307459534070906219584995585442021847220901942837445474623289170809974016718542194411539378433459910550686577162314291136887335715191102873551632738)]),
    (1, [(10501,1852),(1051,1436038794326778427479950668400)]),
    (4, [(10501,5451)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10514 : Scope 10514 10522 :=
  certify 10514 [
    (1, [(10513,876)]),
    (2, [(10513,2235)]),
    (1, [(10513,7299),(1753,21112760057100247246)]),
    (3, [(10513,9798)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10522 : Scope 10522 10530 :=
  certify 10522 [
    (1, [(10513,10490),(5261,12496852)]),
    (2, [(10513,7959),(877,121979824711274163738723771505229501)]),
    (1, [(10513,5184),(277,381774676912814542890177080046372530309361330272718151647657988145454487601800791952278699524)]),
    (5, [(10513,2015)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10530 : Scope 10530 10538 :=
  certify 10530 [
    (1, [(10529,4387)]),
    (2, [(10531,6143)]),
    (1, [(10531,2298),(229,432070878273808104934439089326632510454818282087033441004799527726894571168193493713062293814139443791286146)]),
    (3, [(10531,8847)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10538 : Scope 10538 10546 :=
  certify 10538 [
    (1, [(10531,1491),(479,28089903871491278150947199349147104716690773236693785922249)]),
    (2, [(10531,10044),(1171,1607223705267835191493621423)]),
    (1, [(10531,2594),(251,50078656991519634882177299029560138079185385577376289991734998491316676007191181660931441454658919709)]),
    (4, [(10531,2981)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10546 : Scope 10546 10554 :=
  certify 10546 [
    (1, [(10531,3553),(5273,5698014)]),
    (2, [(10531,464),(293,35474884593970784627865457054881844973262491317253589598301372715642825237486272310158333)]),
    (1, [(10531,1673),(211,80039043294187121056484666451520383393425495196665453764150165707529985859514099898932362902662689649815546418367747)]),
    (3, [(10531,6235),(1319,7731264563371876053410119)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10554 : Scope 10554 10562 :=
  certify 10554 [
    (1, [(10531,4966),(1759,24312898559765237996)]),
    (2, [(10531,3045),(1759,8790491949080333998)]),
    (1, [(10531,8214),(5279,10747631)]),
    (6, [(10559,9679)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10562 : Scope 10562 10570 :=
  certify 10562 [
    (1, [(10559,9462),(5281,27196462)]),
    (2, [(10559,1614),(139,53224307439161024046115675942941926738779541761675987101937573944070977982106274157658158595661210271887145694710462171242555292687908307302953950837599580854015)]),
    (1, [(10559,809),(587,771346181257773625342568572111631758467437923142)]),
    (3, [(10567,6164)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10570 : Scope 10570 10578 :=
  certify 10570 [
    (1, [(10567,1041),(151,147640518589092140576517373139773507629665494201310758884784737002729174548694278510331051866295452637178796738033024097836415273561794891465100532804894)]),
    (2, [(10567,4637),(881,59976622284626523089117733670127557)]),
    (1, [(10567,1034),(311,3952508798862982981611149854228596034332585745116130180793430903176497790140758262492)]),
    (4, [(10567,9713)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10578 : Scope 10578 10586 :=
  certify 10578 [
    (1, [(10567,10537),(1511,15425792139486867676874)]),
    (2, [(10567,6135),(23,1193847534841559737523007042)]),
    (1, [(10567,431),(3527,31722021266)]),
    (3, [(10567,2376),(1511,9734869514277274476285)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10586 : Scope 10586 10594 :=
  certify 10586 [
    (1, [(10567,8153),(79,19386219629576043108886249934897785866101379233234987779875070826746976827028478023187307013321745829104909562790061711780926770881489321199398163304205240446078628570397098938147162939560202287199064252742215289330226342002698081612497784019223819248978)]),
    (2, [(10567,835),(2647,4842944091272)]),
    (1, [(10589,4412)]),
    (5, [(10589,6570)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10594 : Scope 10594 10602 :=
  certify 10594 [
    (1, [(10589,7004),(5297,27431165)]),
    (2, [(10589,3580),(883,52188052530621050346953380359705258)]),
    (1, [(10597,883)]),
    (3, [(10597,5930)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10602 : Scope 10602 10610 :=
  certify 10602 [
    (1, [(10601,4417)]),
    (2, [(10601,10296)]),
    (1, [(10601,8990),(5303,23769887)]),
    (4, [(10607,9723)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10610 : Scope 10610 10618 :=
  certify 10610 [
    (1, [(10607,3324),(1061,1404756717625158115653570493911)]),
    (2, [(10607,5344),(379,901337893091200304954587876695748694058599461870938656222289736725518965)]),
    (1, [(10613,4422)]),
    (3, [(10613,6285)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10618 : Scope 10618 10626 :=
  certify 10618 [
    (1, [(10613,6299),(5309,3968308)]),
    (2, [(10613,6126),(59,3596558339225247969245575124022504321579751507179449575806939572889991186696901592638427897643961747387583417143356304931640163651735022834061792210226727843585158306067376292638152772790052063059174063547844899729389289910068827680823675086158971204569587722495795603403279309333489725225667772721600604432097957830975)]),
    (1, [(10613,8917),(113,2331626636830798584257831471804353329689949571020466210159026303512802641708493068956803912259881216852054450578334949128204984219528348018381065270194081295906741604522260888781902091885326170)]),
    (7, [(10613,6108)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10626 : Scope 10626 10634 :=
  certify 10626 [
    (1, [(10613,2656),(23,102755460340825770295221819542733315166744310955186931732814363952153610319917467525027532520452679953211349251204811859028119051767790076116164450799539444306190976226320473147383489765600413282952723454355574903957090884175312040550964410320831443482986852925786878392669291702197497613976230385368520858567186449874282217088848396010363804286127362845919020324044317554096603524827273309410068412435763657019415811376348014532969192533556418665970635093524625181231987038922603772597361424858696553616468124752945686533132681997785777450557283131908135690307881491938395512747232609487022287108981543834481897270121600093480757)]),
    (2, [(10627,6199)]),
    (1, [(10627,8556),(1063,322467016055782075463566960461)]),
    (3, [(10631,9745)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10634 : Scope 10634 10642 :=
  certify 10634 [
    (1, [(10631,2787),(409,51797758363467853740018233803613191337235091981840803865083463047837)]),
    (2, [(10631,2231),(2659,41677904902372)]),
    (1, [(10631,5490),(197,5929981586866272588970457388168712569992477588275261798140897769220049761246624730855776218095445553240010999169637897285406)]),
    (4, [(10639,6206)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10642 : Scope 10642 10650 :=
  certify 10642 [
    (1, [(10639,6330),(313,403732747626405084969688478919523028146435283307411652344519291482354765925993892500)]),
    (2, [(10639,7894),(887,23466242887431604325548645267256671)]),
    (1, [(10639,8105),(5323,22465117)]),
    (3, [(10639,10283),(11,58514449)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10650 : Scope 10650 10658 :=
  certify 10650 [
    (1, [(10639,4375),(71,1235596274863687009136765939532556497800228048985036621265293769879958516835828698038272059530097505888769718595429928772406241638882234661858122616417582857028754825358916470687671099076908407355291454199916629123526264804737963109184719167201231284783190064228220849562067640)]),
    (2, [(10651,6213)]),
    (1, [(10651,4622),(761,16600372739397682356291232121389090887516)]),
    (5, [(10651,8811)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10658 : Scope 10658 10666 :=
  certify 10658 [
    (1, [(10657,888)]),
    (2, [(10657,6154)]),
    (1, [(10657,10058),(1777,8954458284084067410)]),
    (3, [(10663,6220)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10666 : Scope 10666 10674 :=
  certify 10666 [
    (1, [(10663,6397),(5333,20800177)]),
    (2, [(10667,9778)]),
    (1, [(10667,945),(97,23836971954931175731762320954874245554047030517942348615392364900222442796885890044574856990128680864002288783172061510098897942051324095430096948695702635067030594377078290203253890699689945012281085470193237628561450)]),
    (4, [(10667,5491)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10674 : Scope 10674 10682 :=
  certify 10674 [
    (1, [(10667,7932),(593,2204245875651005935185524603756378264431997154765)]),
    (2, [(10667,10491),(157,206580595079045904202711916753818339140118391641254119041122710694018464030991272376121565335373668982181106908834566467591682447409371741513935532160)]),
    (1, [(10667,1435),(281,329866046028759628132208564670029764660475691354399839693758692467624033626729792034424849951)]),
    (3, [(10667,7925),(89,113720702420663717678171159922918293139346768283331259209767634183138780484488215240307086852705491232067744211861770833450001723595265794714866288587534727996740283369772499592581547979654799548527276673284811820984463649452663601500)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10682 : Scope 10682 10690 :=
  certify 10682 [
    (1, [(10667,4254),(109,37571018848278870548751668929731121651002258853382963748233979416903292349773397088082748672967755771443875441626252962419571374834802017199784868791294316630941188984538886459589586876813390512655832)]),
    (2, [(10667,114),(2671,42322973545433)]),
    (1, [(10667,6428),(137,37731293484557787862213339271113322468547588239287262687821488112230944571656052982739478232872460682313025557392526612058533639651419937440426397165140153805346462127)]),
    (6, [(10687,6234)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10690 : Scope 10690 10698 :=
  certify 10690 [
    (1, [(10687,5413),(1069,964498181252389037168667688860)]),
    (2, [(10691,9800)]),
    (1, [(10691,8206),(5347,7775411)]),
    (3, [(10691,6545)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10698 : Scope 10698 10706 :=
  certify 10698 [
    (1, [(10691,429),(1783,14634118471704369385)]),
    (2, [(10691,1628),(107,64065037121258452104661681338710191867590436066299989096047475528749742247481542336719933635092343218011993324120415228729575813388538992740832810807641146466967974148740471653994289829901605237209214372)]),
    (1, [(10691,4282),(5351,15731584)]),
    (4, [(10691,10225)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10706 : Scope 10706 10714 :=
  certify 10706 [
    (1, [(10691,1915),(101,159322586295716311976691890806292880598437423643879542374280590379026341885691297702630173191310513030984124399712480535163250730058684565911899088979583511540019059321056377434377223046458555986107385594509463728)]),
    (2, [(10691,896),(2677,2002968476149)]),
    (1, [(10709,4462)]),
    (3, [(10711,6248)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10714 : Scope 10714 10722 :=
  certify 10714 [
    (1, [(10711,7325),(487,54323390138859443028023111072867353125474975222027173990495)]),
    (2, [(10711,9898),(2143,34033017409308377)]),
    (1, [(10711,2059),(233,348957336506972440927679450987265980131234706134588710909423924529432022254761776611890622808882553512032176)]),
    (5, [(10711,3325)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10722 : Scope 10722 10730 :=
  certify 10722 [
    (1, [(10711,7608),(1787,26664447850539315279)]),
    (2, [(10723,6255)]),
    (1, [(10723,1877),(173,5710081629288405624075003666882718602252643677257134557790504436551036818779048178003353069293084121488985045400489470060242269699892697802)]),
    (3, [(10723,8364)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10730 : Scope 10730 10738 :=
  certify 10730 [
    (1, [(10729,894)]),
    (2, [(10729,2963)]),
    (1, [(10733,4472)]),
    (4, [(10733,8514)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10738 : Scope 10738 10746 :=
  certify 10738 [
    (1, [(10733,9977),(59,8941137600715216348475348161702193542007611461119605998833051811441118008497345911890416436865871777194180704451231743040669114539226866181446596246043393781280523872374700297106515296018685118308760324051558944617961052207755720547700786279199233854633942262457794881271212121793991160896059745344690417997926119558571261)]),
    (2, [(10739,9844)]),
    (1, [(10739,8866),(131,306017795599350741919207307558130175545453424013186496999803180874287018800207874703782209990478150282558808334293028701422397605175650737514107570784675838681028451047155697)]),
    (3, [(10739,9877)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10746 : Scope 10746 10754 :=
  certify 10746 [
    (1, [(10739,10526),(199,3298479473841738601636631843514033775720065930499258831270086983398492782904062204387203298189851705048251298391792519913951)]),
    (2, [(10739,7661),(2687,5755536280457)]),
    (1, [(10739,8696),(3583,41446519218)]),
    (9, [(10739,2979)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10754 : Scope 10754 10762 :=
  certify 10754 [
    (1, [(10753,896)]),
    (2, [(10753,7468)]),
    (1, [(10753,2010),(163,28343243061783602972818363141583809688254565659466586133629537338850454044772029044297397464743317353761406133251720825461060242140130485634874330)]),
    (3, [(10753,2461)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10762 : Scope 10762 10770 :=
  certify 10762 [
    (1, [(10753,600),(5381,25957597)]),
    (2, [(10753,8733),(5381,9180336)]),
    (1, [(10753,1120),(769,2805436507500254504930127980533907983054)]),
    (4, [(10753,991)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10770 : Scope 10770 10778 :=
  certify 10770 [
    (1, [(10753,2360),(359,23300175596074532656815476118915995094943027133754695475136033259263975396311)]),
    (2, [(10771,6283)]),
    (1, [(10771,4058),(5387,7318934)]),
    (3, [(10771,3863)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10778 : Scope 10778 10786 :=
  certify 10778 [
    (1, [(10771,10540),(317,4274869989545596882539205448024069529841396311363722841757384764988168123197236039306)]),
    (2, [(10771,7966),(829,33503574154760677915821578084308539148)]),
    (1, [(10781,4492)]),
    (5, [(10781,10138)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10786 : Scope 10786 10794 :=
  certify 10786 [
    (1, [(10781,5405),(5393,24476041)]),
    (2, [(10781,8476),(719,5081900352979926073116394084330118518758864)]),
    (1, [(10789,899)]),
    (3, [(10789,6607)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10794 : Scope 10794 10802 :=
  certify 10794 [
    (1, [(10789,3470),(257,142792099610577427284805037509936546233564953242982490828528699923854885014967579387301605249996028824)]),
    (2, [(10789,5736),(2699,14789887487723)]),
    (1, [(10789,3983),(5399,28896923)]),
    (4, [(10799,9899)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10802 : Scope 10802 10810 :=
  certify 10802 [
    (1, [(10799,10592),(491,105660039902152697767602542601375700045745292325806202624278)]),
    (2, [(10799,4544),(73,568077434812345536030793968932350160329299316321615358737854850012526039588916182365219633699047400204031000476992141607329930734375130062275421759782956194879654240475046283709688984930298639574804902883933815985918222261969321363954869579332732333144716652079792976511679188)]),
    (1, [(10799,6348),(1801,21112239469983683302)]),
    (3, [(10799,2887),(193,33353877593160359722096261247719148418076539677420282706662983725354647915133635972786361694441801774134299828736689044777989109)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10810 : Scope 10810 10818 :=
  certify 10810 [
    (1, [(10799,3415),(1201,3325366142993495788129271840)]),
    (2, [(10799,8561),(1201,3448410498546049856187983068)]),
    (1, [(10799,6677),(5407,5934835)]),
    (6, [(10799,9120)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10818 : Scope 10818 10826 :=
  certify 10818 [
    (1, [(10799,6873),(601,1536556792038989226346921411198018820337250227097)]),
    (2, [(10799,144),(541,747610363761522558087682191757105041954158538889598934)]),
    (1, [(10799,5717),(773,26181284884213496122859033361892028524411)]),
    (3, [(10799,3618),(773,21484098971662419725166692219863146019825)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10826 : Scope 10826 10834 :=
  certify 10826 [
    (1, [(10799,10382),(5413,3611168)]),
    (2, [(10799,2060),(2707,49365075566268)]),
    (1, [(10799,3750),(2707,9054702054075),(19,97461451555892657586859830815554059315)]),
    (4, [(10831,6318)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10834 : Scope 10834 10842 :=
  certify 10834 [
    (1, [(10831,10739),(5417,11053772)]),
    (2, [(10831,5003),(5417,24012623)]),
    (1, [(10837,903)]),
    (3, [(10837,466)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10842 : Scope 10842 10850 :=
  certify 10842 [
    (1, [(10837,10715),(139,62729157485952432621683783363096619015444911954602281733914985548672283507671847188710853104191726181847523521186653127223997640635955926133054531240815035289051042763)]),
    (2, [(10837,9048),(2711,15765070850262)]),
    (1, [(10837,2171),(241,62590827182447710500021690885383073128949565411014195584296724258375974855836865649728200268765677981869486)]),
    (5, [(10847,9943)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10850 : Scope 10850 10858 :=
  certify 10850 [
    (1, [(10847,9487),(571,13355725472325570827498314805035111467434758552200481)]),
    (2, [(10847,2129),(2713,210673183567)]),
    (1, [(10853,4522)]),
    (3, [(10853,9822)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10858 : Scope 10858 10866 :=
  certify 10858 [
    (1, [(10853,1361),(89,1229510131838881627597463441603344294479631212464783306930839913711578641597721141065576223071490452409934212739467519562868496475278013398866840304532898292961054418079229242639876625103320570106642312591453624574896588841967827305374195)]),
    (2, [(10859,9954)]),
    (1, [(10861,905)]),
    (4, [(10861,6253)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10866 : Scope 10866 10874 :=
  certify 10866 [
    (1, [(10861,10530),(1811,5969064053425558537)]),
    (2, [(10867,6339)]),
    (1, [(10867,5593),(1087,639940954091711420783830867446)]),
    (3, [(10867,1638)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10874 : Scope 10874 10882 :=
  certify 10874 [
    (1, [(10867,1723),(5437,798431)]),
    (2, [(10867,2817),(2719,11539204817606)]),
    (1, [(10867,2432),(149,378127288395918908946712642778436579703770372430396867112685242862584899073439452503420747318475124408574456283327910082393713458439526805995754092666755183099)]),
    (7, [(10867,3664)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10882 : Scope 10882 10890 :=
  certify 10882 [
    (1, [(10867,4632),(5441,8215112)]),
    (2, [(10883,9976)]),
    (1, [(10883,2071),(5443,25649545)]),
    (3, [(10883,2721)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10890 : Scope 10890 10898 :=
  certify 10890 [
    (1, [(10889,4537)]),
    (2, [(10891,6353)]),
    (1, [(10891,1855),(419,27463931926321761363552514008904859279268148485762380680276835563406)]),
    (4, [(10891,705)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10898 : Scope 10898 10906 :=
  certify 10898 [
    (1, [(10891,4160),(5449,22961646)]),
    (2, [(10891,7262),(109,415946188008919356831328675470898947949042530339062788272806461080485197107135612794180832184191380614687382471282803524641365640743273158949257931090137741233556538026273899453179740725223847079940453283)]),
    (1, [(10891,7271),(79,4058634683599800701784535494276863180473387900611213733710955393301672365264416390675359542672898839206764101826778923017151432205460529943820174190415532196543937373429262167311512560584472626376550885700233525608915094153251611141182573277196499261697353439721)]),
    (3, [(10903,6360)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10906 : Scope 10906 10914 :=
  certify 10906 [
    (1, [(10903,5493),(727,8299570640075327522817448212361713188281399)]),
    (2, [(10903,9630),(101,2703827354496508585003188701114159118864934933635041785206128439525951197371972771291852402176427268207710488598941414347236188561315051347122946896792312792330004833689492624647770309342348799964553255629492644224362)]),
    (1, [(10909,909)]),
    (5, [(10909,3194)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10914 : Scope 10914 10922 :=
  certify 10914 [
    (1, [(10909,4710),(107,111414776202727293895636190832439441016512845952871175973769247695492020099961951120978205598203016572167640956232871001143742187823227810645121484993095522628659115869060933117043882544039875090399468883997)]),
    (2, [(10909,3333),(2729,24864128774834)]),
    (1, [(10909,7970),(103,1388750184939398684170969914366600404724287812198949985733794585114681542991846873922443792782034124402350644473239052861926047628398286106509371480727932026186926782610808764270077767950351968596923602862315181839)]),
    (3, [(10909,3053),(1559,17988693662486610308116)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10922 : Scope 10922 10930 :=
  certify 10922 [
    (1, [(10909,404),(127,5725517316424689256116669716691986507437536307688817715000263754632616342090813365468321220548672144221944267131864383986686289897864350305814922680161105235102128479224224154588084)]),
    (2, [(10909,5585),(2731,39841253967960)]),
    (1, [(10909,4819),(607,105525361837578737355768864801920778497392175874530)]),
    (4, [(10909,300),(683,1058301095808669794656371842148503009498056609)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10930 : Scope 10930 10938 :=
  certify 10930 [
    (1, [(10909,8870),(1093,155191660339368102589546344145)]),
    (2, [(10909,233),(911,59016200192131310661926107509551357)]),
    (1, [(10909,1925),(71,864100062004493844225483092681740060366226085678493342025108687985173684137119475159423274785225792354232388084961420898380062545626987487289606083076441111359636789075866809797862718472713726076054532148142828985439673726725989358601810951928575548871073165359298487960134237264805826)]),
    (3, [(10909,1287),(1367,10571996086907971457606639)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10938 : Scope 10938 10946 :=
  certify 10938 [
    (1, [(10937,4557)]),
    (2, [(10939,6381)]),
    (1, [(10939,923),(5471,14028324)]),
    (6, [(10939,219)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10946 : Scope 10946 10954 :=
  certify 10946 [
    (1, [(10939,3978),(421,90718464878616621244464086145098342057122737301584838968252504998951)]),
    (2, [(10939,9179),(421,19866026218067017877690332479793868540159233672043862960819805130408)]),
    (1, [(10949,4562)]),
    (3, [(10949,2368)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10954 : Scope 10954 10962 :=
  certify 10954 [
    (1, [(10949,1298),(5477,4577936)]),
    (2, [(10949,1271),(83,19056524324062663925853712581183364418649091408083782979622250398693433745955045119613552483861429567556928129044960002871197395334146574228404323336547178722820789957336234514720090849530839308110921738319999269108893776409536878341182449686445782149278)]),
    (1, [(10957,913)]),
    (4, [(10957,3362)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10962 : Scope 10962 10970 :=
  certify 10962 [
    (1, [(10957,7937),(113,869490397806501280220105462948461822683748624758571428223051129302139612858382523769442821968368796802198856729859662194879846797048474197888767616144511518299542990161223351114497892784417611538177)]),
    (2, [(10957,5366),(2741,9386639830289)]),
    (1, [(10957,4514),(5483,1696961)]),
    (3, [(10957,10760),(457,228653061691123484512901064165616990520603251221716551525159479)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10970 : Scope 10970 10978 :=
  certify 10970 [
    (1, [(10957,5063),(1097,2486751989583871527400349523594)]),
    (2, [(10957,1301),(211,3321515112509596381211169176516618674568274736333266445546872532884129752922385848803222950563596169958059962110968858461)]),
    (1, [(10973,4572)]),
    (5, [(10973,9002)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10978 : Scope 10978 10986 :=
  certify 10978 [
    (1, [(10973,10547),(499,213911506999236110696198274519582463262138639436519116420795)]),
    (2, [(10979,10064)]),
    (1, [(10979,4954),(17,14391385262127848966052069486019708042829195532)]),
    (3, [(10979,1079)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10986 : Scope 10986 10994 :=
  certify 10986 [
    (1, [(10979,5805),(1831,5169384025167845581)]),
    (2, [(10987,6409)]),
    (1, [(10987,8515),(157,103714403717851762309090892150452298900276756008063921888930749970593208081501032721894182542421867794030890103278335595185090862298307207519292292915551)]),
    (4, [(10987,8540)])] (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem b10994 : Scope 10994 11002 :=
  certify 10994 [
    (1, [(10993,916)]),
    (2, [(10993,10822)]),
    (1, [(10993,2148),(1571,11971279139863748545106)]),
    (3, [(10993,6126)])] (by decide +kernel) (by decide) (by decide)

theorem degree_band : Scope 10002 11002 :=
  (append (append (append (append (append (append b10002 (append b10010 b10018)) (append (append b10026 b10034) (append b10042 b10050))) (append (append (append b10058 b10066) (append b10074 b10082)) (append (append b10090 b10098) (append b10106 b10114)))) (append (append (append (append b10122 b10130) (append b10138 b10146)) (append (append b10154 b10162) (append b10170 b10178))) (append (append (append b10186 b10194) (append b10202 b10210)) (append (append b10218 b10226) (append b10234 b10242))))) (append (append (append (append b10250 (append b10258 b10266)) (append (append b10274 b10282) (append b10290 b10298))) (append (append (append b10306 b10314) (append b10322 b10330)) (append (append b10338 b10346) (append b10354 b10362)))) (append (append (append (append b10370 b10378) (append b10386 b10394)) (append (append b10402 b10410) (append b10418 b10426))) (append (append (append b10434 b10442) (append b10450 b10458)) (append (append b10466 b10474) (append b10482 b10490)))))) (append (append (append (append (append b10498 (append b10506 b10514)) (append (append b10522 b10530) (append b10538 b10546))) (append (append (append b10554 b10562) (append b10570 b10578)) (append (append b10586 b10594) (append b10602 b10610)))) (append (append (append (append b10618 b10626) (append b10634 b10642)) (append (append b10650 b10658) (append b10666 b10674))) (append (append (append b10682 b10690) (append b10698 b10706)) (append (append b10714 b10722) (append b10730 b10738))))) (append (append (append (append (append b10746 b10754) (append b10762 b10770)) (append (append b10778 b10786) (append b10794 b10802))) (append (append (append b10810 b10818) (append b10826 b10834)) (append (append b10842 b10850) (append b10858 b10866)))) (append (append (append (append b10874 b10882) (append b10890 b10898)) (append (append b10906 b10914) (append b10922 b10930))) (append (append (append b10938 b10946) (append b10954 b10962)) (append (append b10970 b10978) (append b10986 b10994)))))))

end SunEven11000

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hl hu hn _ _
  obtain ⟨k, hk⟩ := hn
  exact SunEven11000.degree_band n (by omega) (by omega) (by omega)
