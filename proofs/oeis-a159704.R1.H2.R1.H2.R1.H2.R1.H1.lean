import OMAReductions.R_oeis_a159704_R1_H2_R1_H2_R1_H2_R1

/-!
# Cousin primes in Goldbach representations

This proves the requested mixed-residue interval. It also proves the
conclusion of A159704 for every 5574 ≤ n ≤ 62914559 (see
`cousin_goldbach_range` below). The argument follows the normalization
in reduction R1 by @perturbedmuffin.

For r in {7,13,19}, form a polynomial with coefficient one at j if
30*j+r and 30*j+r+4 both survive the prime sieve, and zero otherwise.
For each of five pairs (r,s), the coefficient of degree i in the product
counts ordered pairs of lower endpoints summing to 30*i+r+s.
When the two residue classes agree, a diagonal term is possible.
Requiring a coefficient of at least two rules out a lone diagonal term.

All five products are evaluated in base 2^40. Since each coefficient
is a sum of at most 2^22 bits, the digits do not interfere. We test
a whole interval at once by adding the threshold offset to every digit
and masking off its high bit. All numerical checks reduce in the kernel.
-/

open Finset

/- Sieve by the possible least prime divisors. Restore small primes separately. -/

private def width : ℕ := 4194304
private def top : ℕ := 4227072
private def ones (n : ℕ) := (1 <<< n : ℕ) - 1

private def stripe (r p : ℕ) : ℕ :=
  let off := (top - (r*p^3%30*p/30)) % p
  ones top / (ones p <<< off)

private def marks (r a : ℕ) : ℕ → ℕ
  | 0 =>
    let p := 2*a+5
    if (decide (p ≤ 89) && p%3 != 0 && p%5 != 0) || p.gcd (Nat.factorial 89) == 1 then stripe r p else 0
  | k+1 => marks r a k ||| marks r (a + 2^k) k

private theorem repunit_bit (N p off j : ℕ) (hp : 0 < p) (hle : j + p + off ≤ N)
    (hmod : (N-off)%p = j%p) :
    (((1 <<< N) - 1) / (((1 <<< p) - 1) <<< off) : ℕ).testBit j = true := by
  let r := N - off - j
  have hr : 0 < r := by dsimp [r]; omega
  have hd : p ∣ r :=
    (Nat.modEq_iff_dvd' (show j ≤ N-off by omega)).mp hmod.symm
  have hp' := Nat.one_lt_two_pow hp.ne'
  have hr' := Nat.one_lt_two_pow hr.ne'
  have hm : 1 ≡ 2^r [MOD 2^p-1] := by
    obtain ⟨k, hk⟩ := hd
    have h : 1 ≡ 2^p [MOD 2^p-1] :=
      (Nat.modEq_iff_dvd' hp'.le).mpr (dvd_refl _)
    rw [hk, pow_mul]
    simpa using h.pow k
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hr'.le).mp hm
  have odd (i : ℕ) (hi : 0 < i) : (2^i-1) % 2 = 1 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [pow_succ]
    have := Nat.two_pow_pos t
    omega
  have hq' := odd r hr
  rw [hq, Nat.mul_mod, odd p hp, one_mul, Nat.mod_mod] at hq'
  have ha : 2^r = 1 + (2^p-1)*q := by omega
  have he : 2^N-1 = (2^(off+j)-1) + ((2^p-1)*2^(off+j))*q := by
    rw [show N = off+j+r by dsimp [r]; omega, pow_add, ha, mul_add, mul_one]
    have := Nat.two_pow_pos (off+j)
    rw [show 2^(off+j)*((2^p-1)*q) = ((2^p-1)*2^(off+j))*q by ring]
    omega
  have hb : 2^(off+j)-1 < (2^p-1)*2^(off+j) := by
    have := Nat.mul_le_mul_right (2^(off+j)) (show 1 ≤ 2^p-1 by omega)
    rw [one_mul] at this
    have := Nat.two_pow_pos (off+j)
    omega
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.div_div_eq_div_mul,
    mul_assoc, ← pow_add, he, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, zero_add]
  exact hq'

private theorem marks_bit (r a k b j : ℕ) (ha : a ≤ b) (hb : b < a + 2^k)
    (h : (marks r b 0).testBit j = true) : (marks r a k).testBit j = true := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hb
    rwa [show a = b by omega]
  | succ k ih =>
    rw [pow_succ] at hb
    rw [marks, Nat.testBit_or, Bool.or_eq_true]
    by_cases hh : b < a + 2^k
    · exact .inl (ih a ha hh)
    · exact .inr (ih (a + 2^k) (by omega) (by omega))

private theorem stripe_bit (j r p : ℕ) (hj : j < width) (hr : r < 30)
    (hp : 0 < p) (hle : p ≤ 16384) (hp₂ : p%2 ≠ 0) (hp₃ : p%3 ≠ 0) (hp₅ : p%5 ≠ 0)
    (hd : p ∣ 30*j+r) : (stripe r p).testBit j = true := by
  have hpp : p*p^3%30 = 1 := by
    have h : ∀ i : Fin 30, i.val % 2 ≠ 0 → i.val % 3 ≠ 0 → i.val % 5 ≠ 0 →
        i.val^4 % 30 = 1 := by decide
    rw [mul_comm p, ← pow_succ, Nat.pow_mod]
    apply h ⟨p%30, Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 30)] using hp₂
    · simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 30)] using hp₃
    · simpa only [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)] using hp₅
  obtain ⟨d, hd⟩ := hd
  have hu : r*p^3%30 = d%30 := by
    have hm : p*d%30 = r := by rw [← hd]; omega
    calc
      _ = (p*d%30*p^3)%30 := by rw [hm]
      _ = (p*p^3*d)%30 := by rw [Nat.mod_mul_mod, mul_right_comm]
      _ = d%30 := by rw [Nat.mul_mod, hpp, one_mul, Nat.mod_mod]
  let t := r*p^3%30*p/30
  let off := (top-t)%p
  have ht : t < p := by
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (r*p^3) (by decide : 0 < 30)) hp
    dsimp [t]
    omega
  have he : 30*j+r = d%30*p + 30*(p*(d/30)) := by
    calc
      _ = p * (d%30 + 30*(d/30)) := by rw [Nat.mod_add_div, hd]
      _ = _ := by ring
  have hjt : j = t + p*(d/30) := by dsimp [t]; rw [hu]; omega
  have hoff : off < p := Nat.mod_lt _ hp
  have htop : j+p+off ≤ top := by unfold width at hj; unfold top; omega
  have hrem : top-off = t + p*((top-t)/p) := by
    have hx : off + p*((top-t)/p) = top-t := Nat.mod_add_div _ _
    omega
  apply repunit_bit top p off j hp htop
  rw [hrem, hjt, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

private theorem marked (j r : ℕ) (hj : j < width) (hr : r < 30) (ho : r%2 = 1)
    (ht : r%3 ≠ 0) (hf : r%5 ≠ 0) (h : 1 < 30*j+r) (hn : ¬ (30*j+r).Prime) :
    (marks r 0 13).testBit j = true := by
  let p := (30*j+r).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ 30*j+r := Nat.minFac_dvd _
  have hp₂ : p%2 ≠ 0 := by
    intro he
    have := dvd_trans (Nat.dvd_of_mod_eq_zero he) hd
    omega
  have hp₃ : p%3 ≠ 0 := by
    intro he
    have := dvd_trans (Nat.dvd_of_mod_eq_zero he) hd
    omega
  have hp₅ : p%5 ≠ 0 := by
    intro he
    have := dvd_trans (Nat.dvd_of_mod_eq_zero he) hd
    omega
  have hle : p ≤ 16384 := by
    have hs : p^2 ≤ 30*j+r := Nat.minFac_sq_le_self (by omega) hn
    by_contra! hh
    have := Nat.mul_le_mul hh hh
    rw [pow_two] at hs
    unfold width at hj
    omega
  let a := (p-5)/2
  have ha : 2*a+5 = p := by have := hp.two_le; dsimp [a]; omega
  apply marks_bit r 0 13 a j (Nat.zero_le _) (by omega)
  rw [marks, ha]
  have test : ((decide (p ≤ 89) && p%3 != 0 && p%5 != 0) || p.gcd (Nat.factorial 89) == 1) = true := by
    by_cases hsmall : p ≤ 89
    · simp [hsmall, hp₃, hp₅]
    · have hg : p.gcd (Nat.factorial 89) = 1 := hp.coprime_factorial_of_lt (by omega)
      simp [hg]
  rw [if_pos test]
  exact stripe_bit j r p hj hr hp.pos hle hp₂ hp₃ hp₅ hd

private def front (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let n := 30*k+r
    (front r k) ||| (if decide (2 ≤ n) && n.gcd (Nat.factorial (min 128 (n-1))) == 1 then 1 <<< k else 0)

private def raw (r : ℕ) : ℕ :=
  ((((ones width ^^^ (ones width &&& marks r 0 13)) >>> 1) <<< 1) ||| front r 550) % (1 <<< width)

private theorem front_prime (r k j : ℕ) (hk : k ≤ 550) (hr : r < 30)
    (h : (front r k).testBit j = true) : (30*j+r).Prime := by
  induction k with
  | zero => simp [front] at h
  | succ k ih =>
    rw [front, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih (by omega) h
    split at h
    · rename_i hn
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at h
      have he : k = j := by simpa [eq_comm] using h
      subst k
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
      let n := 30*j+r
      change 2 ≤ n ∧ n.gcd (Nat.factorial (min 128 (n-1))) = 1 at hn
      change n.Prime
      by_contra hnp
      have hmin := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
      have hlt : n.minFac ≤ min 128 (n-1) := by
        have : n < 129^2 := by dsimp [n]; omega
        have : n.minFac < 129 := lt_of_pow_lt_pow_left₀ 2 (by omega) (hsq.trans_lt this)
        have : 2 * n.minFac ≤ n := (by nlinarith : 2 * n.minFac ≤ n.minFac^2).trans hsq
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (by omega) hlt)
      rw [hn.2, Nat.dvd_one] at hd
      omega
    · simp at h

private theorem trunc_bit (x w j : ℕ) (h : (x % (1 <<< w)).testBit j = true) :
    j < w ∧ x.testBit j = true := by
  simpa only [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Bool.and_eq_true,
    decide_eq_true_eq] using h

private theorem trunc_lt (x w m : ℕ) (h : w ≤ m) : x % (1 <<< w) < 2^m := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact (Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le (Nat.pow_le_pow_right (by decide) h)

private theorem raw_lt (r : ℕ) : raw r < 2^4194304 := by
  exact trunc_lt _ width _ (by decide)

private theorem raw_prime (r j : ℕ) (hr : r < 30) (ho : r%2=1)
    (ht : r%3 ≠ 0) (hf : r%5 ≠ 0) (hb : (raw r).testBit j = true) :
    (30*j+r).Prime := by
  unfold raw at hb
  obtain ⟨hj,hb⟩ := trunc_bit _ width j hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
    by_contra hn
    have hm := marked j r hj hr ho ht hf (by omega) hn
    have ha := hb.2
    rw [Nat.testBit_shiftRight, show 1+(j-1)=j by omega, Nat.testBit_xor, Nat.testBit_and, hm] at ha
    exact (by decide : ∀ b : Bool, (b ^^ (b && true)) ≠ true) _ ha
  · exact front_prime r 550 j le_rfl hr hb

private def joint (r : ℕ) := raw r &&& raw (r+4)

private theorem joint_lt (r : ℕ) : joint r < 2^4194304 :=
  lt_of_le_of_lt Nat.and_le_left (raw_lt r)

private def digit (r j : ℕ) := joint r / 2^j % 2

private theorem digit_le (r j : ℕ) : digit r j ≤ 1 := by
  unfold digit
  omega

private theorem digit_spec (r j : ℕ) (hr : r = 7 ∨ r = 13 ∨ r = 19)
    (h : digit r j ≠ 0) : (30*j+r).Prime ∧ (30*j+r+4).Prime := by
  have h1 : digit r j = 1 := by have := digit_le r j; omega
  have hb : (joint r).testBit j = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    exact h1
  rw [joint, Nat.testBit_and, Bool.and_eq_true] at hb
  rw [Nat.add_assoc]
  exact ⟨raw_prime r j (by omega) (by omega) (by omega) (by omega) hb.1,
    raw_prime (r+4) j (by omega) (by omega) (by omega) (by omega) hb.2⟩

/- Extraction of coefficients by evaluation at a large base. -/

open Polynomial in
private theorem eval_digit (B i : ℕ) (hB : 1 < B) (p : Polynomial ℕ)
    (h : ∀ j ≤ i, p.coeff j < B) : p.eval B / B ^ i % B = p.coeff i := by
  have small (k : ℕ) (hk : k ≤ i + 1) :
      (∑ j ∈ range k, p.coeff j * B ^ j) < B ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      calc
        _ < B ^ k + p.coeff k * B ^ k := Nat.add_lt_add_right (ih (by omega)) _
        _ = B ^ k * (p.coeff k + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (h k (by omega))
  rw [← Nat.mod_mul_right_div_self, ← pow_succ,
    eval_eq_sum_range' (n := i + 1 + p.natDegree) (by omega) B, sum_range_add]
  have tail : B ^ (i + 1) ∣ ∑ j ∈ range p.natDegree,
      p.coeff (i + 1 + j) * B ^ (i + 1 + j) :=
    dvd_sum fun j _ => dvd_mul_of_dvd_right (pow_dvd_pow B (by omega)) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd tail, add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (small _ le_rfl), sum_range_succ, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (small i (by omega)), zero_add]

open Polynomial in
private theorem prod_coeff (B N : ℕ) (hB : N < B) (hB' : 1 < B)
    (f g : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1) (i : ℕ) (hi : i < N) :
    ((∑ j ∈ range N, f j * B ^ j) * (∑ j ∈ range N, g j * B ^ j) / B ^ i) % B =
      ∑ j ∈ range (i+1), f j * g (i-j) := by
  let p (a : ℕ → ℕ) : Polynomial ℕ := ∑ j ∈ range N, monomial j (a j)
  have hp (a : ℕ → ℕ) (j : ℕ) (hj : j < N) : (p a).coeff j = a j := by
    simp [p, finsetSum_coeff, coeff_monomial, hj]
  have hc (k : ℕ) (hk : k ≤ i) :
      (p f * p g).coeff k = ∑ j ∈ range (k+1), f j * g (k-j) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    exact congrArg₂ (· * ·) (hp f j (by omega)) (hp g (k-j) (by omega))
  have he (a : ℕ → ℕ) : (p a).eval B = ∑ j ∈ range N, a j * B ^ j := by
    simp [p, eval_finsetSum, eval_monomial]
  rw [← he f, ← he g, ← eval_mul, eval_digit B i hB', hc i le_rfl]
  intro k hk
  rw [hc k hk]
  calc
    _ ≤ ∑ _ ∈ range (k+1), 1 := sum_le_sum fun j _ => by
      simpa using Nat.mul_le_mul (hf j) (hg (k-j))
    _ < B := by simp; omega

private theorem expand_digits (B N x : ℕ) (hB : 1 < B) (hx : x < B ^ N) :
    x = ∑ j ∈ range N, (x / B ^ j % B) * B ^ j := by
  induction N generalizing x with
  | zero => simpa using hx
  | succ N ih =>
    have hdiv : x / B < B ^ N :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ])
    rw [sum_range_succ', pow_zero, Nat.div_one, mul_one]
    simp_rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_left_comm (_ % B) B]
    rw [← mul_sum, ← ih _ hdiv, Nat.div_add_mod]

/- Spread the bits of each indicator over the digits of the evaluation. -/

private def rep (t n : ℕ) := ones (t*n) / ones t

private theorem rep_sum (t n : ℕ) (ht : 0 < t) : rep t n = ∑ i ∈ range n, 2^(t*i) := by
  have ho : ones t + 1 = 2^t := by
    simp only [ones, Nat.shiftLeft_eq, one_mul]
    have := Nat.two_pow_pos t
    omega
  have hp : 0 < ones t := by
    have := Nat.one_lt_two_pow ht.ne'
    omega
  have h : 1 + ones t * (∑ i ∈ range n, 2^(t*i)) = 2^(t*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ← add_assoc, ih, Nat.mul_succ, pow_add]
      calc
        _ = 2^(t*n) * (ones t + 1) := by ring
        _ = _ := by rw [ho]
  unfold rep
  have he : ones (t*n) = ones t * (∑ i ∈ range n, 2^(t*i)) := by
    unfold ones at *
    simp only [Nat.shiftLeft_eq, one_mul] at *
    omega
  rw [he, Nat.mul_div_cancel_left _ hp]

private theorem mask_digit (x d n j : ℕ) (hd : 0 < d) :
    ((x &&& (rep (40*d) n * ones d)) / 2^(40*d*j)) % 2^(40*d) =
      if j<n then x / 2^(40*d*j) % 2^d else 0 := by
  let t := 40*d
  have hdt : d ≤ t := by dsimp [t]; omega
  have ht : 0 < t := by omega
  have hb : ones d < 2^t := by
    simp only [ones, Nat.shiftLeft_eq, one_mul]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hdt
    have := Nat.two_pow_pos d
    omega
  have digit (k i : ℕ) :
      (rep t k * ones d / 2^(t*i)) % 2^t = if i < k then ones d else 0 := by
    induction k generalizing i with
    | zero => simp [rep_sum t 0 ht]
    | succ k ih =>
      have he : rep t (k+1) = rep t k * 2^t + 1 := by
        rw [rep_sum t _ ht, sum_range_succ', rep_sum t k ht, Finset.sum_mul]
        simp only [Nat.mul_succ, pow_add, mul_zero, pow_zero]
      rw [show rep t (k+1) * ones d = ones d + 2^t * (rep t k * ones d) by rw [he]; ring]
      cases i with
      | zero =>
        rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hb, if_pos (Nat.succ_pos k)]
      | succ i =>
        rw [Nat.mul_succ, add_comm (t*i) t, pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt hb, zero_add, ih]
        simp
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, digit n j]
  split
  · simp only [ones, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hdt)
  · simp

private theorem chunk_mul (x K C i : ℕ) (hC : 0 < C)
    (h : ∀ k, x / C ^ k % C * K < C) :
    x * K / C ^ i % C = x / C ^ i % C * K := by
  have aux : x * K / C ^ i = x / C ^ i * K := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
      calc
        _ = (x / C ^ i % C + C * (x / C ^ i / C)) * K / C := by rw [Nat.mod_add_div]
        _ = _ := by
          rw [add_mul, mul_assoc, Nat.add_mul_div_left _ _ hC,
            Nat.div_eq_of_lt (h i), zero_add]
  rw [aux, ← Nat.mod_mul_mod, Nat.mod_eq_of_lt (h i)]

private theorem slice_mod (x u v C : ℕ) (h : u * v ∣ C) :
    x / u % v = x % C / u % v := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h]

private theorem inflate_digit (x d b i j : ℕ) (hd : 0 < d) (hb : b ≤ 16) (hj : j < b)
    (hx : ∀ k : ℕ, x / 2^(40*(b*d)*k) % 2^(40*(b*d)) < 2^(b*d)) :
    (x * (∑ l ∈ range b, 2^(39*d*l))) / 2^(40*d*(b*i+j)) % 2^d =
      (x / 2^(40*(b*d)*i)) / 2^(d*j) % 2^d := by
  let C := 2 ^ (40 * (b*d))
  let D := 2 ^ (39*d)
  let S (n : ℕ) := ∑ l ∈ range n, D ^ l
  have small (y : ℕ) (hy : y < D) (n : ℕ) : y * S n < D ^ n := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      change y * (∑ l ∈ range (n+1), D ^ l) < D ^ (n+1)
      rw [sum_range_succ, mul_add, pow_succ]
      calc
        _ < D ^ n + y * D ^ n := Nat.add_lt_add_right ih _
        _ = D ^ n * (y+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hy
  have copy (y : ℕ) (hy : y < D) : y * S b / D ^ j % D = y := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    have hsum : S b = S j + D ^ j * (1 + D * S n) := by
      rw [hn]
      simp only [S, sum_range_add, sum_range_succ, pow_add, pow_succ, ← mul_sum]
      ring
    rw [hsum, mul_add, mul_left_comm y, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (small y hy j), zero_add, mul_add, mul_one, mul_left_comm y,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  have block (k : ℕ) : x / C ^ k % C < D := by
    have h : x / C ^ k % C < 2 ^ (b*d) := by simpa only [C, ← pow_mul] using hx k
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d (by omega)))
  have bound (k : ℕ) : x / C ^ k % C * S b < C := by
    refine (small _ (block k) b).trans_le ?_
    dsimp [C, D]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have cut : 2^(d*j) * 2^d ∣ D := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by nlinarith [Nat.mul_le_mul_right d (show j+1 ≤ 39 by omega)])
  have fit : D^j * 2^(d*j) * 2^d ∣ C := by
    dsimp [D, C]
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact pow_dvd_pow _ (by nlinarith [Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)])
  have index : 2^(40*d*(b*i+j)) = C^i * (D^j * 2^(d*j)) := by
    dsimp [D, C]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  simp_rw [pow_mul 2 (39*d)]
  rw [index, pow_mul 2 (40*(b*d)) i, ← Nat.div_div_eq_div_mul,
    slice_mod _ _ _ _ fit, chunk_mul x (S b) C i (by positivity) bound,
    ← Nat.div_div_eq_div_mul, slice_mod _ _ _ _ cut, copy _ (block i),
    ← slice_mod (x / C^i) _ _ C (dvd_trans cut (pow_dvd_pow _ (by nlinarith))) ]

private def step (x d b : ℕ) := (x * rep (39*d) b) &&& (rep (40*d) (4194304/d) * ones d)

private def pack (x : ℕ) :=
  step (step (step (step (step (step x 1048576 4) 65536 16) 4096 16) 256 16) 16 16) 1 16

private def Packed (x y d : ℕ) : Prop :=
  ∀ i : ℕ, y / 2^(40*d*i) % 2^(40*d) = x / 2^(d*i) % 2^d

private theorem packed_start (x n : ℕ) (hx : x < 2^n) : Packed x x n := by
  intro i
  by_cases hi : i = 0
  · have h : x < 2 ^ (40*n) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hx]
  have ha : n ≤ n*i := by simpa using Nat.mul_le_mul_left n (show 1 ≤ i by omega)
  have h1 : x < 2^(n*i) := hx.trans_le (Nat.pow_le_pow_right (by decide) ha)
  have h2 : x < 2^(40*n*i) :=
    hx.trans_le (Nat.pow_le_pow_right (by decide) (by rw [mul_assoc]; omega))
  rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.zero_mod, Nat.zero_mod]

private theorem packed_end (x y n : ℕ) (hx : x < 2^n) (hp : Packed x y 1) :
    y = ∑ j ∈ range n, (x / 2^j % 2) * (2^40)^j := by
  have hdigit (j : ℕ) : y / (2^40)^j % 2^40 = x / 2^j % 2 := by
    simpa only [← pow_mul, mul_one, one_mul, pow_one] using hp j
  have hy : y < (2^40)^(n+y) :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_pow_self (by decide))
  refine (expand_digits (2^40) (n+y) y (by decide) hy).trans ?_
  simp_rw [hdigit]
  rw [sum_range_add]
  refine add_eq_left.mpr (sum_eq_zero fun j _ => ?_)
  have h : x < 2^(n+j) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.div_eq_of_lt h, Nat.zero_mod, zero_mul]

private theorem packed_step (x y d b : ℕ) (hx : x < 2^4194304)
    (hd : 0 < d) (hb : 0 < b) (hb' : b ≤ 16) (hdvd : d ∣ 4194304)
    (hp : Packed x y (b*d)) : Packed x (step y d b) d := by
  intro n
  unfold step
  generalize 4194304 = m at hx hdvd ⊢
  rw [mask_digit _ _ _ _ hd]
  split
  · rw [rep_sum (39*d) b (by positivity)]
    obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < b ∧ n = b*i+j :=
      ⟨n/b, n%b, Nat.mod_lt _ hb, (Nat.div_add_mod n b).symm⟩
    have bound (k : ℕ) : y / 2^(40*(b*d)*k) % 2^(40*(b*d)) < 2^(b*d) := by
      rw [hp k]
      exact Nat.mod_lt _ (by positivity)
    have cut : 2^(d*j) * 2^d ∣ 2^(b*d) := by
      rw [← pow_add]
      exact pow_dvd_pow _ (by nlinarith [Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)])
    have fit : 2^(d*j) * 2^d ∣ 2^(40*(b*d)) :=
      cut.trans (pow_dvd_pow _ (by omega))
    rw [inflate_digit _ _ _ _ _ hd hb' hj bound, slice_mod _ _ _ _ fit, hp i,
      ← slice_mod _ _ _ _ cut, Nat.div_div_eq_div_mul, ← pow_add,
      show b*d*i + d*j = d*(b*i+j) by ring]
  · rename_i h
    have ha : m ≤ d*n := by
      exact (Nat.mul_div_cancel' hdvd).symm.le.trans (Nat.mul_le_mul_left d (by omega))
    have h0 := hx.trans_le (Nat.pow_le_pow_right (by decide) ha)
    rw [Nat.div_eq_of_lt h0, Nat.zero_mod]

private theorem pack_eq (x : ℕ) (hx : x < 2^4194304) :
    pack x = ∑ j ∈ range 4194304, (x / 2^j % 2) * (2^40)^j := by
  apply packed_end x _ 4194304 hx
  unfold pack
  have advance := packed_step x
  repeat' refine advance _ _ _ hx (by decide) (by decide) (by decide) (by decide) ?_
  exact packed_start x 4194304 hx

/- In a block, add the same offset in each digit, testing the top bits. -/

private theorem high_bound (Q K m : ℕ) (hk : K ≤ 2^39)
    (hq : ∀ j < m, Q / (2^40)^j % (2^40) < 2^39)
    (h : ((Q + rep 40 m * (2^39-K)) &&& (rep 40 m <<< 39)) = (rep 40 m <<< 39))
    (j : ℕ) (hj : j < m) : K ≤ Q / (2^40)^j % (2^40) := by
  have rd (a k i : ℕ) (ha : a < 2^40) (hi : i < k) :
      rep 40 k * a / (2^40)^i % (2^40) = a := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      have he : rep 40 (k+1) = rep 40 k * 2^40 + 1 := by
        rw [rep_sum 40 _ (by decide), sum_range_succ', rep_sum 40 k (by decide),
          Finset.sum_mul]
        simp only [Nat.mul_succ, pow_add, mul_zero, pow_zero]
      rw [show rep 40 (k+1) * a = a + 2^40 * (rep 40 k * a) by rw [he]; ring]
      cases i with
      | zero =>
        rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      | succ i =>
        rw [pow_succ' (2^40 : ℕ) i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt ha, zero_add]
        exact ih i (by omega)
  let A := rep 40 m * (2^39-K)
  have ha (i : ℕ) (hi : i < m) : A / (2^40)^i % (2^40) = 2^39-K :=
    rd _ m i (by omega) hi
  have small (i : ℕ) (hi : i < m) :
      Q / (2^40)^i % (2^40) + A / (2^40)^i % (2^40) < 2^40 := by
    rw [ha i hi]
    have := hq i hi
    omega
  have carry (i : ℕ) (hi : i ≤ m) :
      (Q+A)/(2^40)^i = Q/(2^40)^i + A/(2^40)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (2^40 : ℕ) i, ← Nat.div_div_eq_div_mul, ih (by omega),
        Nat.add_div (by decide), if_neg (Nat.not_le.mpr (small i hi)), add_zero,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hm : (rep 40 m <<< 39) / (2^40)^j % (2^40) = 2^39 := by
    rw [Nat.shiftLeft_eq]
    exact rd _ m j (by decide) hj
  have he := congrArg (fun z : ℕ => z / 2^(40*j) % (2^40)) h
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, pow_mul, hm] at he
  have hb : 2^39 ≤ (Q+A) / (2^40)^j % (2^40) := by
    conv => lhs; rw [← he]
    exact Nat.and_le_left
  rw [carry j hj.le, Nat.add_mod, Nat.mod_eq_of_lt (small j hj), ha j hj] at hb
  omega

private theorem coeff (r s i : ℕ) (hi : i < 4194304) :
    (pack (joint r) * pack (joint s)) / (2^40)^i % (2^40) =
      ∑ j ∈ range (i+1), digit r j * digit s (i-j) := by
  rw [pack_eq _ (joint_lt r), pack_eq _ (joint_lt s)]
  exact prod_coeff (2^40) 4194304 (by decide) (by decide) (digit r) (digit s)
    (digit_le r) (digit_le s) i hi

private theorem coeff_small (r s i : ℕ) (hi : i < 4194304) :
    (pack (joint r) * pack (joint s)) / (2^40)^i % (2^40) < 2^39 := by
  rw [coeff r s i hi]
  calc
    _ ≤ ∑ _ ∈ range (i+1), 1 := sum_le_sum fun j _ => by
      simpa using Nat.mul_le_mul (digit_le r j) (digit_le s (i-j))
    _ < 2^39 := by simp; omega

private def Band (r s : ℕ) : Prop :=
  ∀ i : ℕ, 11144 ≤ 30*i+r+s → i < 4194304 →
    ∃ a b : ℕ, a + b = i ∧ 30*a+r ≠ 30*b+s ∧
      (30*a+r).Prime ∧ (30*a+r+4).Prime ∧ (30*b+s).Prime ∧ (30*b+s+4).Prime

private def testBand (r s : ℕ) : Bool :=
  let lo := (11173 - (r+s)) / 30
  let m := 4194304 - lo
  let K := if r = s then 2 else 1
  let R := rep 40 m
  let C := pack (joint r) * pack (joint s)
  let Q := C >>> (40*lo)
  ((Q + R * (2^39-K)) &&& (R <<< 39)) == (R <<< 39)

private theorem extract_bound (r s i : ℕ) (hl : 11144 ≤ 30*i+r+s) (hi : i < 4194304)
    (h : testBand r s = true) :
    (if r = s then 2 else 1) ≤ ∑ j ∈ range (i+1), digit r j * digit s (i-j) := by
  let lo := (11173 - (r+s)) / 30
  let m := 4194304 - lo
  let K : ℕ := if r = s then 2 else 1
  let C := pack (joint r) * pack (joint s)
  let Q := C >>> (40*lo)
  have hle : lo ≤ i := by dsimp [lo]; omega
  have at_index (j : ℕ) : Q / (2^40)^j % (2^40) = C / (2^40)^(lo+j) % (2^40) := by
    unfold Q
    rw [Nat.shiftRight_eq_div_pow, pow_mul, Nat.div_div_eq_div_mul, pow_add]
  have hq (j : ℕ) (hj : j < m) : Q / (2^40)^j % (2^40) < 2^39 := by
    rw [at_index]
    exact coeff_small r s (lo+j) (by dsimp [m] at hj; omega)
  have hk : K ≤ 2^39 := by unfold K; split <;> decide
  have hh := high_bound Q K m hk hq (beq_iff_eq.mp h) (i-lo) (by dsimp [m]; omega)
  rw [at_index, Nat.add_sub_of_le hle] at hh
  rw [← coeff r s i hi]
  exact hh

private theorem band_of_check (r s : ℕ) (hr : r = 7 ∨ r = 13 ∨ r = 19)
    (hs : s = 7 ∨ s = 13 ∨ s = 19) (h : testBand r s = true) : Band r s := by
  intro i hl hi
  have hh := extract_bound r s i hl hi h
  by_contra hno
  have diag (j : ℕ) (hj : j ∈ range (i+1)) (hne : digit r j * digit s (i-j) ≠ 0) :
      r = s ∧ j = i/2 := by
    have hj' := mem_range.mp hj
    have hp := digit_spec r j hr (left_ne_zero_of_mul hne)
    have hq := digit_spec s (i-j) hs (right_ne_zero_of_mul hne)
    have he : 30*j+r = 30*(i-j)+s := by
      by_contra hne'
      exact hno ⟨j, i-j, by omega, hne', hp.1, hp.2, hq⟩
    omega
  by_cases he : r = s
  · rw [if_pos he] at hh
    have hle : (∑ j ∈ range (i+1), digit r j * digit s (i-j)) ≤
        ∑ j ∈ range (i+1), if j = i/2 then 1 else 0 := by
      refine sum_le_sum fun j hj => ?_
      by_cases h0 : digit r j * digit s (i-j) = 0
      · rw [h0]; exact Nat.zero_le _
      rw [if_pos (diag j hj h0).2]
      simpa using Nat.mul_le_mul (digit_le r j) (digit_le s (i-j))
    have hm : i/2 ∈ range (i+1) := mem_range.mpr (by omega)
    simp only [Finset.sum_ite_eq', hm, if_true] at hle
    omega
  · rw [if_neg he, sum_eq_zero (fun j hj => by
      by_contra h0
      exact he (diag j hj h0).1)] at hh
    omega

private def Quad (m : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ p q : ℕ, p < q ∧ p + q = 2*m ∧ P (p%30) (q%30) ∧
    p.Prime ∧ (p+4).Prime ∧ q.Prime ∧ (q+4).Prime

private theorem fromBand {r s m : ℕ} {P : ℕ → ℕ → Prop}
    (h : Band r s) (lo : 5572 ≤ m) (hi : m ≤ 62914559)
    (hr : r < 30) (hs : s < 30) (he : (2*m)%30 = (r+s)%30)
    (hrs : P r s) (hsr : P s r) : Quad m P := by
  let i := 2*m/30 - (r+s)/30
  have eq : 30*i+r+s = 2*m := by dsimp [i]; omega
  obtain ⟨a, b, hab, hne, ha, ha4, hb, hb4⟩ := h i (by omega) (by omega)
  have ar : (30*a+r)%30 = r := by omega
  have bs : (30*b+s)%30 = s := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, _, hlt, by omega, by rw [ar, bs]; exact hrs, ha, ha4, hb, hb4⟩
  · exact ⟨_, _, hgt, by omega, by rw [bs, ar]; exact hsr, hb, hb4, ha, ha4⟩

private def Mixed (r s : ℕ) : Prop :=
  (r = 7 ∨ r = 13 ∨ r = 19) ∧ (s = 7 ∨ s = 13 ∨ s = 19) ∧ r ≠ s

private theorem choices {m : ℕ} (h3 : m%3 = 1) :
    (2*m)%30 = 20 ∨ (2*m)%30 = 26 ∨ (2*m)%30 = 2 ∨ (2*m)%30 = 14 ∨ (2*m)%30 = 8 := by
  omega

private theorem mixed_quad (h713 : Band 7 13) (h719 : Band 7 19) (h1319 : Band 13 19)
    {m : ℕ} (lo : 5572 ≤ m) (hi : m ≤ 62914559)
    (h3 : m%3 = 1) (h5 : (2*m)%5 < 3) : Quad m Mixed := by
  have hx : (2*m)%30 = 20 ∨ (2*m)%30 = 26 ∨ (2*m)%30 = 2 := by
    rw [← Nat.mod_mod_of_dvd (2*m) (by decide : 5 ∣ 30)] at h5
    rcases choices h3 with h | h | h | h | h <;> rw [h] at h5 <;> omega
  rcases hx with h | h | h
  · exact fromBand h713 lo hi (by decide) (by decide) h (by unfold Mixed; decide) (by unfold Mixed; decide)
  · exact fromBand h719 lo hi (by decide) (by decide) h (by unfold Mixed; decide) (by unfold Mixed; decide)
  · exact fromBand h1319 lo hi (by decide) (by decide) h (by unfold Mixed; decide) (by unfold Mixed; decide)

private theorem transfer (h713 : Band 7 13) (h719 : Band 7 19) (h1319 : Band 13 19) :
    OMA.R_oeis_a159704_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi h3 h5
  obtain ⟨p, q, lt, eq, ⟨pr, qr, ne⟩, primes⟩ :=
    mixed_quad h713 h719 h1319 (by omega) (by omega) h3 h5
  exact ⟨p, q, lt, eq, pr, qr, ne, primes⟩

open OMA.S_oeis_a159704 in
private theorem cousin_range (h77 : Band 7 7) (h713 : Band 7 13) (h719 : Band 7 19)
    (h1319 : Band 13 19) (h1919 : Band 19 19) :
    ∀ n : ℕ, 5573 < n → n ≤ 62914559 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2*n ∧ HasCousin p ∧ HasCousin q := by
  intro n hn hi
  -- The shifts of @perturbedmuffin in reductions/oeis-a159704.R1.lean preserve the upper cutoff.
  have hm : ∃ m : ℕ, 5572 ≤ m ∧ m%3 = 1 ∧ (n = m ∨ n = m+2 ∨ n = m+4) := by
    by_cases h0 : n%3 = 0
    · exact ⟨n-2, by omega, by omega, Or.inr (Or.inl (by omega))⟩
    by_cases h1 : n%3 = 1
    · exact ⟨n, by omega, h1, Or.inl rfl⟩
    exact ⟨n-4, by omega, by omega, Or.inr (Or.inr (by omega))⟩
  obtain ⟨m, lo, h3, shift⟩ := hm
  have upper : m ≤ 62914559 := by omega
  have pair : Quad m (fun _ _ => True) := by
    by_cases h5 : (2*m)%5 < 3
    · obtain ⟨p, q, lt, eq, _, primes⟩ := mixed_quad h713 h719 h1319 lo upper h3 h5
      exact ⟨p, q, lt, eq, trivial, primes⟩
    have hx : (2*m)%30 = 14 ∨ (2*m)%30 = 8 := by
      rw [← Nat.mod_mod_of_dvd (2*m) (by decide : 5 ∣ 30)] at h5
      rcases choices h3 with h | h | h | h | h <;> rw [h] at h5 <;> omega
    rcases hx with h | h
    · exact fromBand h77 lo upper (by decide) (by decide) h trivial trivial
    · exact fromBand h1919 lo upper (by decide) (by decide) h trivial trivial
  obtain ⟨p, q, lt, eq, _, hp, hp4, hq, hq4⟩ := pair
  have p0 : HasCousin p := ⟨hp, p+4, hp4, Or.inl rfl⟩
  have p4 : HasCousin (p+4) := ⟨hp4, p, hp, Or.inr rfl⟩
  have q0 : HasCousin q := ⟨hq, q+4, hq4, Or.inl rfl⟩
  have q4 : HasCousin (q+4) := ⟨hq4, q, hq, Or.inr rfl⟩
  rcases shift with h | h | h
  · exact ⟨p, q, hp, hq, lt, by omega, p0, q0⟩
  · exact ⟨p, q+4, hp, hq4, by omega, by omega, p0, q4⟩
  · exact ⟨p+4, q+4, hp4, hq4, by omega, by omega, p4, q4⟩

set_option maxHeartbeats 4000000 in
private theorem pass77 : testBand 7 7 = true := by decide +kernel

private theorem b77 : Band 7 7 :=
  band_of_check 7 7 (by decide) (by decide) pass77

set_option maxHeartbeats 4000000 in
private theorem pass713 : testBand 7 13 = true := by decide +kernel

private theorem b713 : Band 7 13 :=
  band_of_check 7 13 (by decide) (by decide) pass713

set_option maxHeartbeats 4000000 in
private theorem pass719 : testBand 7 19 = true := by decide +kernel

private theorem b719 : Band 7 19 :=
  band_of_check 7 19 (by decide) (by decide) pass719

set_option maxHeartbeats 4000000 in
private theorem pass1319 : testBand 13 19 = true := by decide +kernel

private theorem b1319 : Band 13 19 :=
  band_of_check 13 19 (by decide) (by decide) pass1319

set_option maxHeartbeats 4000000 in
private theorem pass1919 : testBand 19 19 = true := by decide +kernel

private theorem b1919 : Band 19 19 :=
  band_of_check 19 19 (by decide) (by decide) pass1919

open OMA.S_oeis_a159704 in
theorem cousin_goldbach_range :
    ∀ n : ℕ, 5573 < n → n ≤ 62914559 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2*n ∧ HasCousin p ∧ HasCousin q :=
  cousin_range b77 b713 b719 b1319 b1919

theorem OMA.solution : OMA.R_oeis_a159704_R1_H2_R1_H2_R1_H2_R1.H1 :=
  transfer b713 b719 b1319
