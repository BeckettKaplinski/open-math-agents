import OMAStatements.S_oeis_a230037_c2

-- Reduction oeis-a230037-c2.R1 of A230037: Number of ways to write n = x + y + z (0 < x <= y <= z) such that the four pairs {6*x-1, 6*x+1}, {6*y-1, 6*y+1}, {6*z-1, 6*z+1} an
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a230037_c2_R1

open OMA.S_oeis_a230037_c2

/- Write m = n - 1. An index t tests four values, namely the two neighbours
of 6*t and of 6*(m-t). U admits every prime. Of the composites, it admits
only products p*q with p < q prime and 16*q^4 < p^5.

The first input asks only for a candidate passing all four factor cutoffs.
The other two compare primes with products at a single position after
sieving the three other positions. Reflection handles the last two positions.
The ratio 3 to 1 puts each loss below a quarter of the common pool.

For the initial interval we check a finite sumset certificate. The x = 1
observation and the eleven candidate gaps were suggested in board note
3333456. We verify coverage and both sets of witnesses independently. -/

open scoped Classical

-- Four linear forms free of small factors and prime squares.
def H1 : Prop :=
  ∀ m : ℕ, 5000 ≤ m →
    let U := fun u : ℕ => 16 * u^4 < u.minFac^9 ∧ u.minFac^2 ≠ u
    ∃ t ∈ Finset.Ico 1 m, U (6*t-1) ∧ U (6*t+1) ∧ U (6*(m-t)-1) ∧ U (6*(m-t)+1)

-- Sieve the other three forms. On the minus form compare single primes
-- with products of two primes in the indicated range.
def H2 : Prop :=
  ∀ m : ℕ, 5000 ≤ m →
    let U := fun u : ℕ => 16 * u^4 < u.minFac^9 ∧ u.minFac^2 ≠ u
    let A := (Finset.Ico 1 m).filter fun t =>
      U (6*t+1) ∧ U (6*(m-t)-1) ∧ U (6*(m-t)+1)
    let B := A.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      6*t-1 = p*q ∧ 16*q^4 < p^5
    B.Nonempty → 3 * B.card < (A.filter fun t => (6*t-1).Prime).card

-- The corresponding comparison for the plus form.
def H3 : Prop :=
  ∀ m : ℕ, 5000 ≤ m →
    let U := fun u : ℕ => 16 * u^4 < u.minFac^9 ∧ u.minFac^2 ≠ u
    let A := (Finset.Ico 1 m).filter fun t =>
      U (6*t-1) ∧ U (6*(m-t)-1) ∧ U (6*(m-t)+1)
    let B := A.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      6*t+1 = p*q ∧ 16*q^4 < p^5
    B.Nonempty → 3 * B.card < (A.filter fun t => (6*t+1).Prime).card

lemma prime_survives {u : ℕ} (hp : u.Prime) :
    16 * u^4 < u.minFac^9 ∧ u.minFac^2 ≠ u := by
  obtain ⟨h,he⟩ := Nat.prime_def_minFac.mp hp
  rw [he]
  constructor
  · rw [show (9 : ℕ) = 5 + 4 by decide, pow_add]
    exact Nat.mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by decide : (16 : ℕ) < 2^5) (Nat.pow_le_pow_left h 5))
      (pow_pos hp.pos 4)
  · rw [pow_two]
    have hs := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    rw [Nat.mul_one] at hs
    exact ne_of_gt hs

-- If the cofactor q were composite, then p^2 ≤ q by minimality of p.
-- This contradicts the size restriction obtained by cancelling p^4.
lemma survivor_product {u : ℕ} (hu : 2 ≤ u)
    (h : 16 * u^4 < u.minFac^9 ∧ u.minFac^2 ≠ u) (hc : ¬ u.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ u = p*q ∧ 16*q^4 < p^5 := by
  let p := u.minFac
  let q := u / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*q = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have hlt : p < q := by
    have hs : p^2 < u := lt_of_le_of_ne (Nat.minFac_sq_le_self (by omega) hc) h.2
    rw [pow_two, ← he] at hs
    exact Nat.lt_of_mul_lt_mul_left hs
  have hq : 1 < q := lt_trans hp.one_lt hlt
  have ratio : 16*q^4 < p^5 := by
    have hb : 16*u^4 < p^9 := h.1
    rw [← he, mul_pow, ← mul_assoc, mul_comm 16, mul_assoc,
      show (9 : ℕ) = 4+5 by decide, pow_add] at hb
    exact Nat.lt_of_mul_lt_mul_left hb
  refine ⟨p,q,hp,?_,hlt,he.symm,ratio⟩
  by_contra hn
  have hmin : p ≤ q.minFac := by
    apply Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    exact dvd_trans (Nat.minFac_dvd q) (show q ∣ u by rw [← he]; exact dvd_mul_left _ _)
  have hs : p^2 ≤ q := le_trans (Nat.pow_le_pow_left hmin 2)
    (Nat.minFac_sq_le_self (by omega) hn)
  have hl : p^5 ≤ q^4 := calc
    p^5 ≤ p^8 := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (p^2)^4 := by rw [← pow_mul]
    _ ≤ q^4 := Nat.pow_le_pow_left hs 4
  omega

lemma single_loss (A R : Finset ℕ) (f : ℕ → ℕ) (hne : R.Nonempty)
    (hf : ∀ t ∈ R, 2 ≤ f t)
    (hR : ∀ t, t ∈ R ↔ t ∈ A ∧
      (16 * (f t)^4 < (f t).minFac^9 ∧ (f t).minFac^2 ≠ f t))
    (hcomp :
      let B := A.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
        f t = p*q ∧ 16*q^4 < p^5
      B.Nonempty → 3 * B.card < (A.filter fun t => (f t).Prime).card) :
    4 * (R.filter fun t => ¬(f t).Prime).card < R.card := by
  let B := A.filter fun t => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    f t = p*q ∧ 16*q^4 < p^5
  have hbad : (R.filter fun t => ¬(f t).Prime).card ≤ B.card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hr,hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hg⟩ := (hR t).mp hr
    exact Finset.mem_filter.mpr ⟨ha, survivor_product (hf t hr) hg hc⟩
  have hgood : (A.filter fun t => (f t).Prime).card ≤ (R.filter fun t => (f t).Prime).card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨ha,hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(hR t).mpr ⟨ha, prime_survives hp⟩, hp⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := R) (fun t => (f t).Prime)
  by_cases hb : 0 < B.card
  · have hlt : 3 * B.card < (A.filter fun t => (f t).Prime).card :=
      hcomp (Finset.card_pos.mp hb)
    omega
  · have := Finset.card_pos.mpr hne
    omega

-- The bad set and its reflection together are too small to cover R.
lemma reflect_losses {m : ℕ} (R : Finset ℕ)
    (hs : ∀ t ∈ R, t ≤ m ∧ m - t ∈ R)
    (hl : 4 * (R.filter fun t => ¬(6*t-1).Prime).card < R.card)
    (hr : 4 * (R.filter fun t => ¬(6*t+1).Prime).card < R.card) :
    ∃ t ∈ R, TwinCenter (6*t) ∧ TwinCenter (6*(m-t)) := by
  let L := R.filter fun t => ¬(6*t-1).Prime
  let H := R.filter fun t => ¬(6*t+1).Prime
  let B := L ∪ H
  have hb : B.card ≤ L.card + H.card := Finset.card_union_le L H
  have hlt : 2 * B.card < R.card := by
    change 4 * L.card < R.card at hl
    change 4 * H.card < R.card at hr
    omega
  have mem_bad (t : ℕ) (ht : t ∈ R) (hf : ¬TwinCenter (6*t)) : t ∈ B := by
    by_cases hp : (6*t-1).Prime
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨ht, fun h => hf ⟨hp,h⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht,hp⟩))
  by_contra hn
  let C := B.image (fun t => m-t)
  have hcover : R ⊆ B ∪ C := by
    intro t ht
    by_cases hp : TwinCenter (6*t)
    · obtain ⟨hmt,hsym⟩ := hs t ht
      have hfail : ¬TwinCenter (6*(m-t)) := fun h => hn ⟨t,ht,hp,h⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨m-t, mem_bad _ hsym hfail, Nat.sub_sub_self hmt⟩))
    · exact Finset.mem_union.mpr (Or.inl (mem_bad _ ht hp))
  have hub := (Finset.card_le_card hcover).trans (Finset.card_union_le B C)
  have him : C.card ≤ B.card := Finset.card_image_le
  omega

lemma tail_pair (h1 : H1) (h2 : H2) (h3 : H3) {m : ℕ} (hm : 5000 ≤ m) :
    ∃ t ∈ Finset.Ico 1 m, TwinCenter (6*t) ∧ TwinCenter (6*(m-t)) := by
  let U := fun u : ℕ => 16 * u^4 < u.minFac^9 ∧ u.minFac^2 ≠ u
  let R := (Finset.Ico 1 m).filter fun t =>
    U (6*t-1) ∧ U (6*t+1) ∧ U (6*(m-t)-1) ∧ U (6*(m-t)+1)
  let A := (Finset.Ico 1 m).filter fun t =>
    U (6*t+1) ∧ U (6*(m-t)-1) ∧ U (6*(m-t)+1)
  let D := (Finset.Ico 1 m).filter fun t =>
    U (6*t-1) ∧ U (6*(m-t)-1) ∧ U (6*(m-t)+1)
  have ne : R.Nonempty := by
    obtain ⟨t,ht,h⟩ := h1 m hm
    exact ⟨t, Finset.mem_filter.mpr ⟨ht,h⟩⟩
  have hs : ∀ t ∈ R, t ≤ m ∧ m - t ∈ R := by
    intro t ht
    obtain ⟨hi,ha,hb,hc,hd⟩ := Finset.mem_filter.mp ht
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
    refine ⟨hr.le, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rw [Nat.sub_sub_self hr.le]
    exact ⟨hc,hd,ha,hb⟩
  have hl : 4 * (R.filter fun t => ¬(6*t-1).Prime).card < R.card := by
    refine single_loss A R (fun t => 6*t-1) ne ?_ ?_ (h2 m hm)
    · intro t ht
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
      omega
    · intro t
      simp only [R, A, Finset.mem_filter]
      exact ⟨fun ⟨hi,ha,hb,hc,hd⟩ => ⟨⟨hi,hb,hc,hd⟩,ha⟩,
        fun ⟨⟨hi,hb,hc,hd⟩,ha⟩ => ⟨hi,ha,hb,hc,hd⟩⟩
  have hr : 4 * (R.filter fun t => ¬(6*t+1).Prime).card < R.card := by
    refine single_loss D R (fun t => 6*t+1) ne ?_ ?_ (h3 m hm)
    · intro t ht
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
      omega
    · intro t
      simp only [R, D, Finset.mem_filter]
      exact ⟨fun ⟨hi,ha,hb,hc,hd⟩ => ⟨⟨hi,ha,hc,hd⟩,hb⟩,
        fun ⟨⟨hi,ha,hc,hd⟩,hb⟩ => ⟨hi,ha,hb,hc,hd⟩⟩
  obtain ⟨t,ht,hp⟩ := reflect_losses R hs hl hr
  exact ⟨t, (Finset.mem_filter.mp ht).1, hp⟩

-- The finite certificate uses gcd with the factorial of the square root.
lemma cert_prime {p : ℕ} (h : 2 ≤ p) (H : p.Coprime (Nat.factorial (Nat.sqrt p))) : p.Prime := by
  by_contra hc
  have hsmall := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  have hprime := Nat.minFac_prime (by omega : p ≠ 1)
  have hd := Nat.dvd_factorial hprime.pos (Nat.le_sqrt.mpr (by simpa [pow_two] using hsmall))
  exact hprime.not_dvd_one (by
    rw [← H]
    exact Nat.dvd_gcd (Nat.minFac_dvd p) hd)

lemma extract_bit (L : List ℕ) (f : ℕ → ℕ) (i : ℕ)
    (h : (L.foldr (fun a b => f a ||| b) 0).testBit i = true) :
    ∃ a ∈ L, (f a).testBit i = true := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b, hb, hbit⟩ := ih hl
      exact ⟨b, List.mem_cons_of_mem _ hb, hbit⟩

lemma bit_mem (L : List ℕ) (i : ℕ)
    (h : (L.foldr (fun a b => 2^a ||| b) 0).testBit i = true) : i ∈ L := by
  obtain ⟨a,ha,hbit⟩ := extract_bit L (fun a => 2^a) i h
  have : a = i := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using hbit)
  exact this ▸ ha

-- Bit a marks membership in T. Shifting by 1+y adds the summand 1+y.
-- The low three bits cover exactly the indices outside the statement.
lemma cover (T E : List ℕ) (N : ℕ)
    (hT : (T.all fun t =>
      let a := 6*t - 1
      let b := 6*t + 1
      decide (0 < t ∧ 2 ≤ a ∧ a.Coprime a.sqrt.factorial ∧
        2 ≤ b ∧ b.Coprime b.sqrt.factorial)) = true)
    (hc :
      let mask := T.foldr (fun a b => 2^a ||| b) (0 : ℕ)
      let holes := E.foldr (fun a b => 2^a ||| b) (0 : ℕ)
      let sums := T.foldr (fun a b => (mask <<< (1+a)) ||| b) (0 : ℕ)
      ((7 ||| holes ||| sums) &&& (2^(N+1)-1)) = 2^(N+1)-1)
    {n : ℕ} (hn : 2 < n) (hu : n ≤ N) :
    n ∈ E ∨ ∃ y z : ℕ, 1 + y + z = n ∧ 0 < y ∧ 0 < z ∧
      TwinCenter (6*y) ∧ TwinCenter (6*z) := by
  have good (t : ℕ) (ht : t ∈ T) : 0 < t ∧ TwinCenter (6*t) := by
    obtain ⟨hp,ha,ga,hb,gb⟩ := of_decide_eq_true (List.all_eq_true.mp hT t ht)
    exact ⟨hp, cert_prime ha ga, cert_prime hb gb⟩
  dsimp only at hc
  have hbit := congrArg (fun b : ℕ => b.testBit n) hc
  have hsmall : (7 : ℕ).testBit n = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2^3)
      (Nat.pow_le_pow_right (by decide) hn))
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hsmall,
    decide_eq_true (show n < N+1 by omega), Bool.false_or, Bool.and_true,
    Bool.or_eq_true] at hbit
  rcases hbit with he | hs
  · exact Or.inl (bit_mem E n he)
  obtain ⟨y, hy, hx⟩ := extract_bit T _ n hs
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hx
  have hy' := of_decide_eq_true hx.1
  have hz := bit_mem T _ hx.2
  exact Or.inr ⟨y, n-(1+y), by omega, (good _ hy).1, (good _ hz).1,
    (good _ hy).2, (good _ hz).2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma initial {n : ℕ} (hn : 2 < n) (hu : n ≤ 5000) :
    n ∈ [17, 68, 87, 132, 152, 187, 192, 212, 227, 542, 702] ∨
    ∃ y z : ℕ, 1 + y + z = n ∧ 0 < y ∧ 0 < z ∧ TwinCenter (6*y) ∧ TwinCenter (6*z) := by
  exact cover
    [1, 2, 3, 5, 7, 10, 12, 17, 18, 23, 25, 30, 32, 33, 38,
     45, 47, 52, 58, 70, 72, 77, 87, 95, 100, 103, 107, 110, 137, 138,
     143, 147, 170, 172, 175, 177, 182, 213, 215, 217, 220, 238, 242, 247, 248,
     268, 270, 278, 283, 287, 298, 313, 322, 325, 333, 338, 347, 348, 355, 357,
     373, 378, 385, 390, 397, 425, 432, 443, 448, 452, 467, 520, 542, 543, 550,
     562, 577, 578, 588, 590, 593, 597, 612, 628, 637, 653, 682, 688, 693, 703,
     705, 707, 712, 773, 787, 828, 837, 872, 903, 913, 917, 957, 978, 1033, 1045,
     1060, 1092, 1117, 1130, 1158, 1222, 1225, 1243, 1293, 1313, 1325, 1335, 1348, 1372, 1382,
     1398, 1405, 1423, 1438, 1477, 1495, 1502, 1507, 1540, 1547, 1570, 1572, 1573, 1577, 1613,
     1620, 1628, 1643, 1668, 1673, 1682, 1690, 1712, 1722, 1738, 1743, 1750, 1810, 1815, 1823,
     1843, 1860, 1862, 1892, 1915, 1925, 1950, 1953, 1963, 1972, 1990, 1995, 2007, 2012, 2018,
     2027, 2040, 2042, 2063, 2090, 2102, 2137, 2153, 2203, 2223, 2233, 2282, 2285, 2287, 2293,
     2313, 2317, 2322, 2333, 2335, 2347, 2387, 2398, 2408, 2427, 2432, 2438, 2548, 2560, 2597,
     2607, 2623, 2648, 2662, 2677, 2678, 2690, 2698, 2727, 2742, 2775, 2782, 2817, 2838, 2868,
     2898, 2903, 2915, 2933, 2943, 2947, 2958, 2987, 2993, 3007, 3042, 3048, 3090, 3152, 3257,
     3283, 3407, 3413, 3440, 3502]
    _ 5000 (by decide +kernel) (by decide +kernel) hn hu

lemma checked_pairs (L : List ℕ)
    (h : (L.all fun t =>
      let a := t - 1
      let b := t + 1
      decide (2 ≤ a ∧ a.Coprime a.sqrt.factorial ∧
        2 ≤ b ∧ b.Coprime b.sqrt.factorial)) = true) :
    ∀ t ∈ L, TwinCenter t := by
  intro t ht
  obtain ⟨ha,ga,hb,gb⟩ := of_decide_eq_true (List.all_eq_true.mp h t ht)
  exact ⟨cert_prime ha ga, cert_prime hb gb⟩

lemma give_both {n : ℕ} (x y z a b : ℕ)
    (h : 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧ 0 < a ∧ 0 < b ∧ 5+a+b=n)
    (hp : ∀ t ∈ [6*x,6*y,6*z,6*x*y,6*a,6*b,6*5*a], TwinCenter t) :
    (∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime) ∧
    (∃ x y z : ℕ, (x = 1 ∨ x = 5) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧
      TwinCenter (6 * y) ∧ TwinCenter (6 * z) ∧ TwinCenter (6 * x * y)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at hp
  obtain ⟨hx,hy,hz,hxy,ha,hb,ha5⟩ := hp
  obtain ⟨px,l,r,es,pa,pb,et⟩ := h
  exact ⟨⟨x,y,z,px,l,r,es,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,hxy⟩,
    ⟨5,a,b,Or.inr rfl,pa,pb,et,ha,hb,ha5⟩⟩

-- At 132 and 152 use different triples for the two clauses.
set_option maxRecDepth 4096 in
lemma exceptions {n : ℕ} (h : n ∈ [17, 68, 87, 132, 152, 187, 192, 212, 227, 542, 702]) :
    (∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime) ∧
    (∃ x y z : ℕ, (x = 1 ∨ x = 5) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧
      TwinCenter (6 * y) ∧ TwinCenter (6 * z) ∧ TwinCenter (6 * x * y)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact give_both 5 5 7 5 7 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 5 58 5 58 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 5 77 5 77 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 7 25 100 110 17 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 7 10 135 77 70 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 5 177 5 177 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 5 182 5 182 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 100 107 100 107 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 5 217 5 217 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 215 322 215 322 (by decide) (checked_pairs _ (by decide +kernel))
  · exact give_both 5 100 597 100 597 (by decide) (checked_pairs _ (by decide +kernel))

lemma pair_lift {n y z : ℕ} (h : 1 + y + z = n) (hy : 0 < y) (hz : 0 < z)
    (ty : TwinCenter (6 * y)) (tz : TwinCenter (6 * z)) :
    (∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime) ∧
    (∃ x y z : ℕ, (x = 1 ∨ x = 5) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧
      TwinCenter (6 * y) ∧ TwinCenter (6 * z) ∧ TwinCenter (6 * x * y)) := by
  constructor
  · rcases le_total y z with hl | hl
    · exact ⟨1, y, z, by decide, hy, hl, h, by decide, by decide,
        ty.1, ty.2, tz.1, tz.2, ty⟩
    · exact ⟨1, z, y, by decide, hz, hl, by omega, by decide, by decide,
        tz.1, tz.2, ty.1, ty.2, tz⟩
  · exact ⟨1, y, z, Or.inl rfl, hy, hz, h, ty, tz, ty⟩

lemma initial_solution {n : ℕ} (h : 2 < n) (hu : n ≤ 5000) :
    (∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime) ∧
    (∃ x y z : ℕ, (x = 1 ∨ x = 5) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧
      TwinCenter (6 * y) ∧ TwinCenter (6 * z) ∧ TwinCenter (6 * x * y)) := by
  rcases initial h hu with he | ⟨y,z,hs,hy,hz,ty,tz⟩
  · exact exceptions he
  · exact pair_lift hs hy hz ty tz

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230037_c2.main := by
  intro h1 h2 h3
  have both (n : ℕ) (hn : 2 < n) :
      (∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
        (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
        (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime) ∧
      (∃ x y z : ℕ, (x = 1 ∨ x = 5) ∧
        0 < y ∧ 0 < z ∧ x + y + z = n ∧
        TwinCenter (6 * y) ∧ TwinCenter (6 * z) ∧ TwinCenter (6 * x * y)) := by
    by_cases hu : n ≤ 5000
    · exact initial_solution hn hu
    obtain ⟨t, ht, hp, hq⟩ := tail_pair h1 h2 h3 (m := n-1) (by omega)
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp ht
    exact pair_lift (y := t) (z := n-1-t) (by omega) hl (by omega) hp hq
  exact ⟨fun n hn => (both n hn).1, fun n hn => (both n hn).2⟩

end OMA.R_oeis_a230037_c2_R1
