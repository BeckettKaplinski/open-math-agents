import OMAStatements.S_oeis_a147307_c2

/-!
Proof of the first fifteen terms of A147306 / A147307 from the definition of the constrained
ABC record search.

Strategy.  Every comparison of merits `log C / log r` against a rational `p / q` is turned into the
natural-number inequality `C ^ q ≤ r ^ p` (or its reverse).  The kernel then checks, for every
admissible `C = 2^i 3^j ≤ 279936` and every admissible `A`, a lower bound for the squarefree
kernel.  To keep this feasible, the numbers `n` coprime to 6 are split into the short list
`Small` (squarefree kernel below 53) and all others (squarefree kernel at least 53); only pairs
involving a member of `Small` are checked with the exact value of the kernel.
-/

open OMA.S_oeis_a147307_c2

namespace A147307c2

/-! ## Elementary lemmas about the squarefree kernel -/

theorem squarefree_le_rad {d n : ℕ} (hn : n ≠ 0) (hd : Squarefree d) (hdn : d ∣ n) :
    d ≤ rad n := by
  have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdn hn
  have h1 : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  unfold rad
  calc d = ∏ p ∈ d.primeFactors, p := h1.symm
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)

theorem rad_le_of_dvd_pow {n r k : ℕ} (hr : r ≠ 0) (hk : k ≠ 0) (h : n ∣ r ^ k) :
    rad n ≤ r := by
  have hrk : r ^ k ≠ 0 := pow_ne_zero _ hr
  have hsub : n.primeFactors ⊆ r.primeFactors := by
    have := Nat.primeFactors_mono h hrk
    rwa [Nat.primeFactors_pow _ hk] at this
  have hd : rad n ∣ r := by
    unfold rad
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd r)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd

theorem rad_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.Coprime.primeFactors_mul h]
  exact Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)

theorem isA_dvd {C : ℕ} (h : IsA033845 C) : C ≠ 0 ∧ 6 ∣ C := by
  have h' : C.primeFactors = {2, 3} := h
  have h2 : 2 ∈ C.primeFactors := by rw [h']; simp
  have h3 : 3 ∈ C.primeFactors := by rw [h']; simp
  rw [Nat.mem_primeFactors] at h2 h3
  exact ⟨h2.2.2, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2.2.1 h3.2.1⟩

theorem isA_rad {C : ℕ} (h : IsA033845 C) : rad C = 6 := by
  have h' : C.primeFactors = {2, 3} := h
  unfold rad
  rw [h']
  decide

theorem isA_of_pow {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) : IsA033845 (2 ^ i * 3 ^ k) := by
  unfold IsA033845
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
    Nat.primeFactors_prime_pow (by omega) Nat.prime_three]
  decide

theorem isA_form {C : ℕ} (h : IsA033845 C) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ C = 2 ^ i * 3 ^ j := by
  have h' : C.primeFactors = {2, 3} := h
  have hC : C ≠ 0 := (isA_dvd h).1
  have h2 : 2 ∈ C.primeFactors := by rw [h']; simp
  have h3 : 3 ∈ C.primeFactors := by rw [h']; simp
  refine ⟨C.factorization 2, C.factorization 3, ?_, ?_, ?_⟩
  · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hC (Nat.dvd_of_mem_primeFactors h2)
  · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three hC (Nat.dvd_of_mem_primeFactors h3)
  · have key := Nat.prod_factorization_pow_eq_self hC
    rw [Finsupp.prod, Nat.support_factorization, h', Finset.prod_pair (by norm_num)] at key
    exact key.symm

theorem isA_form' {C : ℕ} (h : IsA033845 C) (hle : C ≤ 279936) :
    ∃ i, i < 18 ∧ ∃ j, j < 11 ∧ C = 2 ^ (i + 1) * 3 ^ (j + 1) := by
  obtain ⟨i, j, hi, hj, hC⟩ := isA_form h
  have hi' : i < 19 := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have h1 : 2 ^ 19 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hcon
    have h2 : 2 ^ i ≤ C := by
      rw [hC]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have h19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
    linarith
  have hj' : j < 12 := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have h1 : 3 ^ 12 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hcon
    have h2 : 3 ^ j ≤ C := by
      rw [hC]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have h12 : (3 : ℕ) ^ 12 = 531441 := by norm_num
    linarith
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact ⟨i', by omega, j', by omega, hC⟩

theorem adm_cop {C A : ℕ} (h : Adm C A) : Nat.Coprime A C ∧ Nat.Coprime (C - A) C := by
  obtain ⟨_, hA1, hA2, hcop⟩ := h
  have e : A + (C - A) = C := by omega
  constructor
  · have := Nat.coprime_self_add_right.2 hcop
    rwa [e] at this
  · have := Nat.coprime_add_self_right.2 hcop.symm
    rwa [e] at this

theorem rad_adm {C A : ℕ} (h : Adm C A) :
    rad (A * (C - A) * C) = rad A * rad (C - A) * 6 := by
  obtain ⟨hAC, hBC⟩ := adm_cop h
  obtain ⟨hC, hA1, hA2, hcop⟩ := h
  have h1 : rad (A * (C - A) * C) = rad (A * (C - A)) * rad C :=
    rad_mul_coprime (Nat.Coprime.mul_left hAC hBC)
  rw [h1, rad_mul_coprime hcop, isA_rad hC]

theorem adm_cop6 {C A : ℕ} (h : Adm C A) : Nat.Coprime A 6 ∧ Nat.Coprime (C - A) 6 := by
  have h6 : 6 ∣ C := (isA_dvd h.1).2
  obtain ⟨hAC, hBC⟩ := adm_cop h
  exact ⟨Nat.Coprime.coprime_dvd_right h6 hAC, Nat.Coprime.coprime_dvd_right h6 hBC⟩

theorem cop6_mod {n : ℕ} (h : Nat.Coprime n 6) : n % 6 = 1 ∨ n % 6 = 5 := by
  have h' : Nat.gcd n 6 = 1 := h
  have h2 : ¬ 2 ∣ n := fun hd => by
    have := Nat.dvd_gcd hd (by norm_num : 2 ∣ 6)
    rw [h'] at this
    omega
  have h3 : ¬ 3 ∣ n := fun hd => by
    have := Nat.dvd_gcd hd (by norm_num : 3 ∣ 6)
    rw [h'] at this
    omega
  omega

theorem two_le_rad_adm {C A : ℕ} (h : Adm C A) : 2 ≤ rad (A * (C - A) * C) := by
  obtain ⟨hC, hA1, hA2, hcop⟩ := h
  have h6 : 6 ∣ C := (isA_dvd hC).2
  have hne : A * (C - A) * C ≠ 0 := by
    have hC0 : C ≠ 0 := (isA_dvd hC).1
    have hB : C - A ≠ 0 := by omega
    have hA0 : A ≠ 0 := by omega
    exact Nat.mul_ne_zero (Nat.mul_ne_zero hA0 hB) hC0
  exact squarefree_le_rad hne Nat.prime_two.squarefree
    (Dvd.dvd.mul_left (dvd_trans (by norm_num : 2 ∣ 6) h6) _)

/-! ## From natural-number inequalities to inequalities of merits -/

theorem merit_le_of {C r p q : ℕ} (hq : 0 < q) (hr : 2 ≤ r) (hC : 0 < C)
    (h : C ^ q ≤ r ^ p) : Real.log (C : ℝ) / Real.log (r : ℝ) ≤ (p : ℝ) / q := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hr'
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Real.log ((C : ℝ) ^ q) ≤ Real.log ((r : ℝ) ^ p) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_le_iff₀ hlogr, div_mul_eq_mul_div, le_div_iff₀ hq']
  linarith

theorem le_merit_of {C r p q : ℕ} (hq : 0 < q) (hr : 2 ≤ r) (hC : 0 < C)
    (h : r ^ p ≤ C ^ q) : (p : ℝ) / q ≤ Real.log (C : ℝ) / Real.log (r : ℝ) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hr'
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Real.log ((r : ℝ) ^ p) ≤ Real.log ((C : ℝ) ^ q) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_le_iff₀ hq', div_mul_eq_mul_div, le_div_iff₀ hlogr]
  linarith

theorem lt_merit_of {C r p q : ℕ} (hq : 0 < q) (hr : 2 ≤ r) (hC : 0 < C)
    (h : r ^ p < C ^ q) : (p : ℝ) / q < Real.log (C : ℝ) / Real.log (r : ℝ) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hr'
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Real.log ((r : ℝ) ^ p) < Real.log ((C : ℝ) ^ q) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_lt_iff₀ hq', div_mul_eq_mul_div, lt_div_iff₀ hlogr]
  linarith

/-! ## Kernel-friendly loops -/

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allN f n

theorem allN_spec (f : ℕ → Bool) (n : ℕ) (h : allN f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    simp only [allN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
    · exact ih h.2 hlt
    · subst heq; exact h.1

theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · have := Nat.le_of_ble_eq_true hb
    omega

def allBlk (n : ℕ) (f : ℕ → Bool) : Bool :=
  allN (fun b => allN (fun i => Nat.ble n (256 * b + i) || f (256 * b + i)) 256) ((n + 255) / 256)

theorem allBlk_spec {n : ℕ} {f : ℕ → Bool} (h : allBlk n f = true) (k : ℕ) (hk : k < n) :
    f k = true := by
  unfold allBlk at h
  have h1 := allN_spec _ _ h (k / 256) (by omega)
  have h2 := allN_spec _ _ h1 (k % 256) (Nat.mod_lt _ (by norm_num))
  have e : 256 * (k / 256) + k % 256 = k := Nat.div_add_mod k 256
  rw [e, ble_false hk, Bool.false_or] at h2
  exact h2


/-- Product of all primes up to 540 (the primorial of 540), as a literal for the kernel. -/
def PL : ℕ := 8709668761379269784034173446876636639594408083936553641753483991897255703964943107588335040121154680170867105541177741204814011615930342030904704147856733048115934632145172739949220591246493529224396454328521288726490

/-- Radicals below 53: the numbers coprime to 6 whose squarefree kernel is small. -/
def Small : List ℕ :=
  [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 121, 125, 169, 175, 245, 289, 343, 361, 529, 625, 841, 875, 961, 1225, 1331, 1369, 1681, 1715, 1849, 2197, 2209, 2401, 3125, 4375, 4913, 6125, 6859, 8575, 12005, 12167, 14641, 15625, 16807, 21875, 24389, 28561, 29791, 30625, 42875, 50653, 60025, 68921, 78125, 79507, 83521, 84035, 103823, 109375, 117649, 130321, 153125, 161051, 214375, 279841]

def cc : ℕ → ℕ
  | 0 => 6
  | 1 => 12
  | 2 => 18
  | 3 => 24
  | 4 => 36
  | 5 => 48
  | 6 => 54
  | 7 => 144
  | 8 => 384
  | 9 => 486
  | 10 => 648
  | 11 => 2304
  | 12 => 3888
  | 13 => 5832
  | 14 => 279936
  | _ => 0

def aa : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 5
  | 7 => 19
  | 8 => 41
  | 9 => 125
  | 10 => 23
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 95
  | _ => 0

def rr : ℕ → ℕ
  | 0 => 30
  | 1 => 66
  | 2 => 102
  | 3 => 138
  | 4 => 210
  | 5 => 282
  | 6 => 210
  | 7 => 570
  | 8 => 1722
  | 9 => 570
  | 10 => 690
  | 11 => 1974
  | 12 => 1794
  | 13 => 714
  | 14 => 13110
  | _ => 0

def tp : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 8
  | 8 => 7
  | 9 => 7
  | 10 => 36
  | 11 => 17
  | 12 => 51
  | 13 => 1
  | 14 => 9
  | _ => 0

def tq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 11
  | 8 => 9
  | 9 => 9
  | 10 => 37
  | 11 => 18
  | 12 => 50
  | 13 => 1
  | 14 => 7
  | _ => 0

def wp : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 2
  | 5 => 2
  | 6 => 5
  | 7 => 3
  | 8 => 7
  | 9 => 4
  | 10 => 4
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 13
  | _ => 0

def wq : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 5
  | 4 => 3
  | 5 => 3
  | 6 => 7
  | 7 => 4
  | 8 => 9
  | 9 => 5
  | 10 => 5
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 10
  | _ => 0

def sp : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | 3 => 5
  | 4 => 2
  | 5 => 13
  | 6 => 5
  | 7 => 3
  | 8 => 11
  | 9 => 4
  | 10 => 39
  | 11 => 1
  | 12 => 11
  | 13 => 5
  | 14 => 33
  | _ => 0

def sq : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 5
  | 3 => 8
  | 4 => 3
  | 5 => 19
  | 6 => 7
  | 7 => 4
  | 8 => 14
  | 9 => 5
  | 10 => 40
  | 11 => 1
  | 12 => 10
  | 13 => 4
  | 14 => 25
  | _ => 0


/-! ## The lower bound `ell` for the squarefree kernel -/

theorem PL_eq : PL = primorial 540 := by decide +kernel

theorem PL_squarefree : Squarefree PL := by
  rw [PL_eq]; exact squarefree_primorial 540

theorem PL_dvd {p : ℕ} (hp : p.Prime) (hle : p ≤ 540) : p ∣ PL := by
  rw [PL_eq]
  unfold primorial
  exact Finset.dvd_prod_of_mem (fun p => p)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)

def ellAux (u x : ℕ) : ℕ := cond (Nat.beq (Nat.gcd x PL) 1) (u * x) u

def ell (n : ℕ) : ℕ := ellAux (Nat.gcd n PL) (n / Nat.gcd n (Nat.gcd n PL ^ 19))

theorem gcd_PL_le_rad {n : ℕ} (hn0 : n ≠ 0) : Nat.gcd n PL ≤ rad n :=
  squarefree_le_rad hn0 (PL_squarefree.squarefree_of_dvd (Nat.gcd_dvd_right n PL))
    (Nat.gcd_dvd_left n PL)

theorem ellAux_le {n u x : ℕ} (hn0 : n ≠ 0) (hn : n < 541 * 541) (hu : u = Nat.gcd n PL)
    (hxdvd : x ∣ n) : ellAux u x ≤ rad n := by
  subst hu
  have hu_sq : Squarefree (Nat.gcd n PL) :=
    PL_squarefree.squarefree_of_dvd (Nat.gcd_dvd_right n PL)
  have hu_dvd : Nat.gcd n PL ∣ n := Nat.gcd_dvd_left n PL
  have hu_dvdP : Nat.gcd n PL ∣ PL := Nat.gcd_dvd_right n PL
  have hu_le : Nat.gcd n PL ≤ rad n := squarefree_le_rad hn0 hu_sq hu_dvd
  unfold ellAux
  cases hb : Nat.beq (Nat.gcd x PL) 1 with
  | false => exact hu_le
  | true =>
    have hcop : Nat.gcd x PL = 1 := Nat.eq_of_beq_eq_true hb
    show Nat.gcd n PL * x ≤ rad n
    by_cases hx1 : x = 1
    · subst hx1; simpa using hu_le
    · have hx0 : x ≠ 0 := by
        rintro rfl
        exact hn0 (Nat.eq_zero_of_zero_dvd hxdvd)
      have hxle : x ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hxdvd
      have hxprime : x.Prime := by
        by_contra hnp
        have h2 := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hx0) hnp
        have hq : (Nat.minFac x).Prime := Nat.minFac_prime hx1
        have hdq : Nat.minFac x ∣ x := Nat.minFac_dvd x
        have hbig : 541 ≤ Nat.minFac x := by
          by_contra hlt
          have hlt := not_le.1 hlt
          have h4 : Nat.minFac x ∣ PL := PL_dvd hq (by omega)
          have h3 : Nat.minFac x ∣ Nat.gcd x PL := Nat.dvd_gcd hdq h4
          rw [hcop] at h3
          exact hq.one_lt.ne' (Nat.dvd_one.1 h3)
        have hm := Nat.mul_le_mul hbig hbig
        nlinarith [hm, h2, hxle, hn]
      have hcopux : Nat.Coprime (Nat.gcd n PL) x :=
        Nat.Coprime.coprime_dvd_left hu_dvdP (show Nat.Coprime x PL from hcop).symm
      have hd_sq : Squarefree (Nat.gcd n PL * x) :=
        (Nat.squarefree_mul hcopux).2 ⟨hu_sq, hxprime.squarefree⟩
      have hd_dvd : Nat.gcd n PL * x ∣ n :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopux hu_dvd hxdvd
      exact squarefree_le_rad hn0 hd_sq hd_dvd

theorem ell_le_rad {n : ℕ} (hn0 : n ≠ 0) (hn : n < 541 * 541) : ell n ≤ rad n :=
  ellAux_le hn0 hn rfl (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n _))

/-! ## Numbers coprime to 6 are either in `Small` or have squarefree kernel at least 53 -/

def inSmall (n : ℕ) : Bool := Small.any (fun s => Nat.beq s n)

theorem inSmall_spec {n : ℕ} (h : inSmall n = true) : n ∈ Small := by
  unfold inSmall at h
  rw [List.any_eq_true] at h
  obtain ⟨s, hs, hsn⟩ := h
  rw [Nat.eq_of_beq_eq_true hsn] at hs
  exact hs

def goodN (n : ℕ) : Bool :=
  Nat.ble 53 (Nat.gcd n PL) || Nat.ble 53 (ell n) || inSmall n

theorem goodN_spec {n : ℕ} (hn0 : n ≠ 0) (hn : n < 541 * 541) (h : goodN n = true) :
    n ∈ Small ∨ 53 ≤ rad n := by
  unfold goodN at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inr ((Nat.le_of_ble_eq_true h).trans (gcd_PL_le_rad hn0))
  · exact Or.inr ((Nat.le_of_ble_eq_true h).trans (ell_le_rad hn0 hn))
  · exact Or.inl (inSmall_spec h)

theorem K1_loop :
    allBlk 46656 (fun k => goodN (6 * k + 1) && goodN (6 * k + 5)) = true := by
  decide +kernel

theorem K1 : ∀ n, 1 ≤ n → n ≤ 279935 → Nat.Coprime n 6 → n ∈ Small ∨ 53 ≤ rad n := by
  intro n h1 h2 hcop
  have hk : n / 6 < 46656 := by omega
  have h := allBlk_spec K1_loop (n / 6) hk
  simp only [Bool.and_eq_true] at h
  rcases cop6_mod hcop with hm | hm
  · have e : 6 * (n / 6) + 1 = n := by omega
    rw [e] at h
    exact goodN_spec (by omega) (by omega) h.1
  · have e : 6 * (n / 6) + 5 = n := by omega
    rw [e] at h
    exact goodN_spec (by omega) (by omega) h.2

/-! ## Checking all admissible pairs of one value of `C` against a rational bound -/

def candList (C : ℕ) : List ℕ :=
  Small.filter (fun s => Nat.ble (2 * s) C) ++
    (Small.filter (fun s => Nat.ble C (2 * s) && Nat.ble (s + 1) C)).map (fun s => C - s)

def chkA (C bestA p q A : ℕ) : Bool :=
  Nat.beq A bestA || !(Nat.beq (Nat.gcd A (C - A)) 1) ||
    Nat.ble (C ^ q) ((6 * ell A * ell (C - A)) ^ p)

def okC (C bestA p q : ℕ) : Bool :=
  Nat.ble (C ^ q) ((6 * 53 * 53) ^ p) && (candList C).all (chkA C bestA p q)

theorem okC_spec {C bestA p q : ℕ} (_hC : IsA033845 C) (hle : C ≤ 279936)
    (h : okC C bestA p q = true) {A : ℕ} (hA : Adm C A) (hne : A ≠ bestA) :
    C ^ q ≤ rad (A * (C - A) * C) ^ p := by
  have hAdm := hA
  obtain ⟨_, hA1, hA2, hcop⟩ := hA
  have hrad := rad_adm hAdm
  obtain ⟨hA6, hB6⟩ := adm_cop6 hAdm
  have hB1 : 1 ≤ C - A := by omega
  have hAle : A ≤ 279935 := by omega
  have hBle : C - A ≤ 279935 := by omega
  have hEA : ell A ≤ rad A := ell_le_rad (by omega) (by omega)
  have hEB : ell (C - A) ≤ rad (C - A) := ell_le_rad (by omega) (by omega)
  unfold okC at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hT, hall⟩ := h
  have hT' : C ^ q ≤ (6 * 53 * 53) ^ p := Nat.le_of_ble_eq_true hT
  rw [hrad]
  have finish : A ∈ candList C → C ^ q ≤ (rad A * rad (C - A) * 6) ^ p := by
    intro hmem
    have hc := (List.all_eq_true.1 hall) A hmem
    unfold chkA at hc
    have hn1 : Nat.beq A bestA = false := by
      cases hb : Nat.beq A bestA
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hne
    have hn2 : Nat.beq (Nat.gcd A (C - A)) 1 = true := by
      rw [show Nat.gcd A (C - A) = 1 from hcop]; rfl
    rw [hn1, hn2] at hc
    simp only [Bool.false_or, Bool.not_true] at hc
    have hc2 : C ^ q ≤ (6 * ell A * ell (C - A)) ^ p := Nat.le_of_ble_eq_true hc
    refine hc2.trans (Nat.pow_le_pow_left ?_ p)
    calc 6 * ell A * ell (C - A) ≤ 6 * rad A * rad (C - A) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hEA) hEB
      _ = rad A * rad (C - A) * 6 := by ring
  by_cases hAs : A ∈ Small
  · apply finish
    unfold candList
    rw [List.mem_append]
    left
    rw [List.mem_filter]
    exact ⟨hAs, by simpa using hA2⟩
  by_cases hBs : C - A ∈ Small
  · apply finish
    unfold candList
    rw [List.mem_append]
    right
    rw [List.mem_map]
    refine ⟨C - A, ?_, by omega⟩
    rw [List.mem_filter]
    refine ⟨hBs, ?_⟩
    have e1 : Nat.ble C (2 * (C - A)) = true := Nat.ble_eq_true_of_le (by omega)
    have e2 : Nat.ble (C - A + 1) C = true := Nat.ble_eq_true_of_le (by omega)
    rw [e1, e2]; rfl
  · have hrA : 53 ≤ rad A := (K1 A hA1 hAle hA6).resolve_left hAs
    have hrB : 53 ≤ rad (C - A) := (K1 _ hB1 hBle hB6).resolve_left hBs
    refine hT'.trans (Nat.pow_le_pow_left ?_ p)
    calc 6 * 53 * 53 = 53 * 53 * 6 := by norm_num
      _ ≤ rad A * rad (C - A) * 6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul hrA hrB)

def segOK (lo hi p q : ℕ) : Bool :=
  allN (fun i => allN (fun j =>
    Nat.ble hi (2 ^ (i + 1) * 3 ^ (j + 1)) || Nat.ble (2 ^ (i + 1) * 3 ^ (j + 1)) lo ||
      okC (2 ^ (i + 1) * 3 ^ (j + 1)) 0 p q) 11) 18

theorem segOK_spec {lo hi p q : ℕ} (hhi : hi ≤ 279937) (h : segOK lo hi p q = true)
    {C A : ℕ} (hlo : lo < C) (hC : C < hi) (hA : Adm C A) :
    C ^ q ≤ rad (A * (C - A) * C) ^ p := by
  obtain ⟨i, hi', j, hj', hCe⟩ := isA_form' hA.1 (by omega)
  have h1 := allN_spec _ _ h i hi'
  have h2 := allN_spec _ _ h1 j hj'
  rw [← hCe, ble_false hC, ble_false hlo] at h2
  simp only [Bool.false_or] at h2
  exact okC_spec hA.1 (by omega) h2 hA (by have := hA.2.1; omega)


/-! ## Certificates for the fifteen records -/

def admB (c : ℕ) : Bool :=
  (List.range 19).any (fun i => (List.range 12).any (fun k =>
    Nat.ble 1 i && Nat.ble 1 k && Nat.beq (2 ^ i * 3 ^ k) c))

theorem admB_spec {c : ℕ} (h : admB c = true) : IsA033845 c := by
  unfold admB at h
  rw [List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h
  rw [List.any_eq_true] at hi
  obtain ⟨k, _, hk⟩ := hi
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have := Nat.eq_of_beq_eq_true h3
  rw [← this]
  exact isA_of_pow (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)

def recOK (c a r wp wq : ℕ) : Bool :=
  admB c && Nat.ble 1 a && Nat.ble (2 * a) c && Nat.beq (Nat.gcd a (c - a)) 1 &&
  Nat.ble 1 r && Nat.beq (6 * ell a * ell (c - a)) r &&
  Nat.beq (r ^ 40 % (a * (c - a) * c)) 0 &&
  Nat.ble 1 wq && Nat.ble (r ^ wp + 1) (c ^ wq) && okC c a wp wq

theorem recOK_spec {c a r wp wq : ℕ} (hc : c ≤ 279936) (h : recOK c a r wp wq = true) :
    Adm c a ∧ rad (a * (c - a) * c) = r ∧
    (∀ A, Adm c A → A ≠ a → merit c A ≤ (wp : ℝ) / wq) ∧
    (wp : ℝ) / wq < merit c a := by
  unfold recOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have hadm : Adm c a :=
    ⟨admB_spec h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.eq_of_beq_eq_true h4⟩
  have hr1 : 1 ≤ r := Nat.le_of_ble_eq_true h5
  have hrad_lo : r ≤ rad (a * (c - a) * c) := by
    rw [rad_adm hadm]
    have e6 := Nat.eq_of_beq_eq_true h6
    have hA1 : 1 ≤ a := Nat.le_of_ble_eq_true h2
    have hA2 := Nat.le_of_ble_eq_true h3
    have hEA : ell a ≤ rad a := ell_le_rad (by omega) (by omega)
    have hEB : ell (c - a) ≤ rad (c - a) := ell_le_rad (by omega) (by omega)
    calc r = 6 * ell a * ell (c - a) := e6.symm
      _ ≤ 6 * rad a * rad (c - a) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hEA) hEB
      _ = rad a * rad (c - a) * 6 := by ring
  have hrad_hi : rad (a * (c - a) * c) ≤ r :=
    rad_le_of_dvd_pow (by omega) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h7))
  have hrad : rad (a * (c - a) * c) = r := le_antisymm hrad_hi hrad_lo
  have hwq : 0 < wq := Nat.le_of_ble_eq_true h8
  have hc0 : 0 < c := by have := hadm.2.2.1; have := hadm.2.1; omega
  have hr2 : 2 ≤ r := by have := two_le_rad_adm hadm; omega
  refine ⟨hadm, hrad, ?_, ?_⟩
  · intro A hA hne
    have hb := okC_spec hA.1 hc h10 hA hne
    have h2' := two_le_rad_adm hA
    unfold merit
    exact merit_le_of hwq h2' hc0 hb
  · unfold merit
    rw [hrad]
    exact lt_merit_of hwq hr2 hc0 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h9))

def segChk (c0 r0 c tp tq : ℕ) : Bool :=
  Nat.ble 1 tq && segOK c0 c tp tq && Nat.ble (r0 ^ tp) (c0 ^ tq)

theorem segChk_spec {c0 a0 r0 c tp tq : ℕ} (hc : c ≤ 279937)
    (hrec : Adm c0 a0 ∧ rad (a0 * (c0 - a0) * c0) = r0) (h : segChk c0 r0 c tp tq = true) :
    (∀ C A, c0 < C → C < c → Adm C A → merit C A ≤ (tp : ℝ) / tq) ∧
    (tp : ℝ) / tq ≤ merit c0 a0 := by
  unfold segChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hq : 0 < tq := Nat.le_of_ble_eq_true h1
  constructor
  · intro C A hlo hC hA
    have hb := segOK_spec hc h2 hlo hC hA
    have hC0 : 0 < C := by have := hA.2.2.1; have := hA.2.1; omega
    unfold merit
    exact merit_le_of hq (two_le_rad_adm hA) hC0 hb
  · have hr2 : 2 ≤ r0 := by have := two_le_rad_adm hrec.1; rw [hrec.2] at this; exact this
    have hc0 : 0 < c0 := by have := hrec.1.2.2.1; have := hrec.1.2.1; omega
    unfold merit
    rw [hrec.2]
    exact le_merit_of hq hr2 hc0 (Nat.le_of_ble_eq_true h3)

def chainChk (c0 r0 c r sp sq : ℕ) : Bool :=
  Nat.ble 1 sq && Nat.ble (c0 ^ sq) (r0 ^ sp) && Nat.ble (r ^ sp + 1) (c ^ sq)

theorem chainChk_spec {c0 a0 r0 c a r sp sq : ℕ}
    (hrec0 : Adm c0 a0 ∧ rad (a0 * (c0 - a0) * c0) = r0)
    (hrec1 : Adm c a ∧ rad (a * (c - a) * c) = r) (h : chainChk c0 r0 c r sp sq = true) :
    merit c0 a0 < merit c a := by
  unfold chainChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hq : 0 < sq := Nat.le_of_ble_eq_true h1
  have hr0 : 2 ≤ r0 := by have := two_le_rad_adm hrec0.1; rw [hrec0.2] at this; exact this
  have hr1 : 2 ≤ r := by have := two_le_rad_adm hrec1.1; rw [hrec1.2] at this; exact this
  have hc0 : 0 < c0 := by have := hrec0.1.2.2.1; have := hrec0.1.2.1; omega
  have hc1 : 0 < c := by have := hrec1.1.2.2.1; have := hrec1.1.2.1; omega
  have ha := merit_le_of hq hr0 hc0 (Nat.le_of_ble_eq_true h2)
  have hb := lt_merit_of hq hr1 hc1 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h3))
  unfold merit
  rw [hrec0.2, hrec1.2]
  exact lt_of_le_of_lt ha hb

theorem rec_all : allN (fun j => recOK (cc j) (aa j) (rr j) (wp j) (wq j)) 15 = true := by
  decide +kernel

theorem seg_all :
    allN (fun j => segChk (cc j) (rr j) (cc (j + 1)) (tp (j + 1)) (tq (j + 1))) 14 = true := by
  decide +kernel

theorem chain_all :
    allN (fun j => chainChk (cc j) (rr j) (cc (j + 1)) (rr (j + 1)) (sp (j + 1)) (sq (j + 1)))
      14 = true := by
  decide +kernel

theorem cc_le : ∀ j < 15, cc j ≤ 279936 := by decide

theorem cc_mono : ∀ j < 15, ∀ i < j, cc i < cc j := by decide

theorem recS (j : ℕ) (hj : j < 15) :
    Adm (cc j) (aa j) ∧ rad (aa j * (cc j - aa j) * cc j) = rr j ∧
    (∀ A, Adm (cc j) A → A ≠ aa j → merit (cc j) A ≤ (wp j : ℝ) / wq j) ∧
    (wp j : ℝ) / wq j < merit (cc j) (aa j) :=
  recOK_spec (cc_le j hj) (allN_spec _ _ rec_all j hj)

theorem segS (j : ℕ) (hj : j < 14) :
    (∀ C A, cc j < C → C < cc (j + 1) → Adm C A →
      merit C A ≤ (tp (j + 1) : ℝ) / tq (j + 1)) ∧
    (tp (j + 1) : ℝ) / tq (j + 1) ≤ merit (cc j) (aa j) :=
  segChk_spec (by have := cc_le (j + 1) (by omega); omega)
    ⟨(recS j (by omega)).1, (recS j (by omega)).2.1⟩ (allN_spec _ _ seg_all j hj)

theorem chainS (j : ℕ) (hj : j < 14) : merit (cc j) (aa j) < merit (cc (j + 1)) (aa (j + 1)) :=
  chainChk_spec ⟨(recS j (by omega)).1, (recS j (by omega)).2.1⟩
    ⟨(recS (j + 1) (by omega)).1, (recS (j + 1) (by omega)).2.1⟩ (allN_spec _ _ chain_all j hj)

/-! ## Assembling the records -/

theorem best_le (j : ℕ) (hj : j < 15) {C A : ℕ} (hC : C = cc j) (hA : Adm C A) :
    merit C A ≤ merit (cc j) (aa j) := by
  subst hC
  obtain ⟨_, _, hnb, hw⟩ := recS j hj
  by_cases h : A = aa j
  · rw [h]
  · exact (hnb A hA h).trans hw.le

theorem adm_ge (C A : ℕ) (h : Adm C A) : 6 ≤ C := by
  have := isA_dvd h.1
  obtain ⟨h0, h6⟩ := this
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h6
  exact this

theorem H_all : ∀ j, j < 15 → ∀ C A, C ≤ cc j → Adm C A → merit C A ≤ merit (cc j) (aa j) := by
  intro j
  induction j with
  | zero =>
    intro _ C A hC hA
    have h6 := adm_ge C A hA
    have e : cc 0 = 6 := rfl
    exact best_le 0 (by omega) (by omega) hA
  | succ j ih =>
    intro hj C A hC hA
    have hch := chainS j (by omega)
    by_cases h1 : C ≤ cc j
    · exact (ih (by omega) C A h1 hA).trans hch.le
    · by_cases h2 : C < cc (j + 1)
      · have hs := segS j (by omega)
        exact ((hs.1 C A (by omega) h2 hA).trans hs.2).trans hch.le
      · exact best_le (j + 1) hj (by omega) hA

theorem isRecord_cc (j : ℕ) (hj : j < 15) : IsRecord (cc j) := by
  refine ⟨aa j, ⟨(recS j hj).1, fun A hA => best_le j hj rfl hA⟩, ?_⟩
  intro C' A' hC' hA'
  cases j with
  | zero =>
    have h6 := adm_ge C' A' hA'
    have e : cc 0 = 6 := rfl
    omega
  | succ j =>
    have hlt := chainS j (by omega)
    by_cases h : C' ≤ cc j
    · exact lt_of_le_of_lt (H_all j (by omega) C' A' h hA') hlt
    · have hs := segS j (by omega)
      exact lt_of_le_of_lt ((hs.1 C' A' (by omega) hC' hA').trans hs.2) hlt

theorem isBest_iff (j : ℕ) (hj : j < 15) (A : ℕ) : IsBest (cc j) A ↔ A = aa j := by
  constructor
  · rintro ⟨hA, hmax⟩
    by_contra hne
    have h1 := hmax (aa j) (recS j hj).1
    have h2 := (recS j hj).2.2.1 A hA hne
    have h3 := (recS j hj).2.2.2
    linarith
  · rintro rfl
    exact ⟨(recS j hj).1, fun A' hA' => best_le j hj rfl hA'⟩

theorem no_extra : ∀ n, n ≤ 14 → ∀ x, x < cc n → IsRecord x → ∃ j, j < n ∧ x = cc j := by
  intro n
  induction n with
  | zero =>
    intro _ x hx hr
    exfalso
    obtain ⟨A, hA, _⟩ := hr
    have h6 := adm_ge x A hA.1
    have e : cc 0 = 6 := rfl
    omega
  | succ n ih =>
    intro hn x hx hr
    by_cases h1 : x < cc n
    · obtain ⟨j, hj, hxj⟩ := ih (by omega) x h1 hr
      exact ⟨j, by omega, hxj⟩
    · by_cases h2 : x = cc n
      · exact ⟨n, by omega, h2⟩
      · exfalso
        obtain ⟨A, hA, hbig⟩ := hr
        have hs := segS n (by omega)
        have hx' : cc n < x := by omega
        have h3 := hs.1 x A hx' hx hA.1
        have h4 := hbig (cc n) (aa n) hx' (recS n (by omega)).1
        linarith [hs.2]

open Classical in
theorem count_cc (k : ℕ) (hk : k < 15) : Nat.count IsRecord (cc k) = k := by
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range (cc k)).filter IsRecord = (Finset.range k).image cc := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hr⟩
      obtain ⟨j, hj, hxj⟩ := no_extra k (by omega) x hx hr
      exact ⟨j, hj, hxj.symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨cc_mono k hk j hj, isRecord_cc j (by omega)⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < k := Finset.mem_range.1 hi
  have hj' : j < k := Finset.mem_range.1 hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd hij (cc_mono j (by omega) i h).ne
  · exact absurd hij.symm (cc_mono i (by omega) j h).ne

open Classical in
theorem nth_cc (k : ℕ) (hk : k < 15) : Nat.nth IsRecord k = cc k := by
  have h := Nat.nth_count (p := IsRecord) (isRecord_cc k hk)
  rwa [count_cc k hk] at h

theorem A147306_eq (k : ℕ) (hk : k < 15) : A147306 (k + 1) = cc k := by
  unfold A147306
  simp only [Nat.add_sub_cancel]
  exact nth_cc k hk

theorem a_eq (k : ℕ) (hk : k < 15) : a (k + 1) = aa k := by
  unfold a
  rw [A147306_eq k hk]
  have hset : {A | IsBest (cc k) A} = {aa k} := by
    ext A
    exact isBest_iff k hk A
  rw [hset]
  exact csInf_singleton _

theorem main_proof :
    (List.range 15).map (fun k => A147306 (k + 1)) =
      [6, 12, 18, 24, 36, 48, 54, 144, 384, 486, 648, 2304, 3888, 5832, 279936] ∧
    (List.range 15).map (fun k => a (k + 1)) =
      [1, 1, 1, 1, 1, 1, 5, 19, 41, 125, 23, 1, 1, 1, 95] := by
  constructor
  · have h : (List.range 15).map (fun k => A147306 (k + 1)) = (List.range 15).map cc :=
      List.map_congr_left (fun k hk => A147306_eq k (List.mem_range.1 hk))
    rw [h]
    decide
  · have h : (List.range 15).map (fun k => a (k + 1)) = (List.range 15).map aa :=
      List.map_congr_left (fun k hk => a_eq k (List.mem_range.1 hk))
    rw [h]
    decide

end A147307c2

theorem OMA.solution : type_of% @OMA.S_oeis_a147307_c2.main := A147307c2.main_proof
