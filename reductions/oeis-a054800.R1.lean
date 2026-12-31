import OMAStatements.S_oeis_a054800

-- Reduction oeis-a054800.R1 of A054800: First term of balanced prime quartets: p(m+1)-p(m) = p(m+2)-p(m+1) = p(m+3)-p(m+2).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a054800_R1

open OMA.S_oeis_a054800
open Finset

/- Sieve each of the four terms by removing prime factors up to the cube root of 3X.
   Each surviving term in (1, 3X] is prime or a product of two primes. Give it sign
   1 or -1, respectively. For a mixed quartet the sum of the four signs cancels
   the sum of their four triple products. This leaves a surplus of prime progressions
   over progressions of semiprimes. We bound interference by a fifth prime separately. -/

-- A lower bound on the sum of the individual signs at arbitrarily large scales.
def H1 : Prop :=
  ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧
    let X : ℕ := 2^k
    let H := 6 * Nat.sqrt k
    let R := fun d : ℕ => (Ico X (2*X)).filter fun a =>
      a+3*d ≤ 3*X ∧ 3*X < (a * (a+d) * (a+2*d) * (a+3*d)).minFac ^ 3
    let s := fun n : ℕ => (-1 : ℤ) ^ (n.primeFactorsList.length + 1)
    16 * (H : ℤ) * X < (∑ d ∈ Icc 1 H, ∑ a ∈ R d,
      (s a + s (a+d) + s (a+2*d) + s (a+3*d))) * (k : ℤ)^4

-- An eventual lower bound on the sum of triple products, allowing a negative bias.
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let X : ℕ := 2^k
    let H := 6 * Nat.sqrt k
    let R := fun d : ℕ => (Ico X (2*X)).filter fun a =>
      a+3*d ≤ 3*X ∧ 3*X < (a * (a+d) * (a+2*d) * (a+3*d)).minFac ^ 3
    let s := fun n : ℕ => (-1 : ℤ) ^ (n.primeFactorsList.length + 1)
    (-12 : ℤ) * H * X ≤ (∑ d ∈ Icc 1 H, ∑ a ∈ R d,
      (s a * s (a+d) * s (a+2*d) + s a * s (a+d) * s (a+3*d) +
        s a * s (a+2*d) * s (a+3*d) + s (a+d) * s (a+2*d) * s (a+3*d))) * (k : ℤ)^4

-- A uniform upper bound for the five distinct translates with an interior offset r.
-- The factor floor(k^(1/4)) makes the total cost of excluding extra primes negligible.
def H3 : Prop :=
  ∃ C K : ℕ, ∀ k : ℕ, K ≤ k →
    let X : ℕ := 2^k
    let H := 6 * Nat.sqrt k
    ∀ d : ℕ, 0 < d → d ≤ H → ∀ r : ℕ, 0 < r → r < 3*d → r ≠ d → r ≠ 2*d →
      let T := (Ico X (2*X)).filter fun a =>
        a.Prime ∧ (a+d).Prime ∧ (a+2*d).Prime ∧ (a+3*d).Prime ∧ (a+r).Prime
      (T.card : ℤ) * ((d : ℤ) * k^4) * (Nat.sqrt (Nat.sqrt k) : ℤ) ≤ (C : ℤ) * X

-- The next prime is characterized by an empty open interval.
lemma next_prime_eq {i y : ℕ} (hy : y.Prime) (hlt : p i < y)
    (hempty : ∀ z : ℕ, p i < z → z < y → ¬ z.Prime) :
    p (i+1) = y := by
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have he : p (Nat.count Nat.Prime y) = y := Nat.nth_count hy
  have hi : i < Nat.count Nat.Prime y := hm.lt_iff_lt.mp (he.symm ▸ hlt)
  apply le_antisymm
  · exact (hm.monotone (Nat.succ_le_of_lt hi)).trans_eq he
  · exact le_of_not_gt fun h => hempty _ (hm (Nat.lt_succ_self _)) h (Nat.prime_nth_prime _)

lemma start_of_clean {a d : ℕ} (hd : 0 < d)
    (h0 : a.Prime) (h1 : (a+d).Prime) (h2 : (a+2*d).Prime) (h3 : (a+3*d).Prime)
    (h : ∀ r : ℕ, 0 < r → r < 3*d → r ≠ d → r ≠ 2*d → ¬ (a+r).Prime) :
    ∃ i ∈ quartetStarts, p i = a := by
  let i := Nat.count Nat.Prime a
  have e0 : p i = a := Nat.nth_count h0
  have e1 : p (i+1) = a+d := by
    apply next_prime_eq h1 (by omega)
    intro z l u
    have hh := h (z-a) (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ z)] at hh
  have e2 : p (i+2) = a+2*d := by
    apply next_prime_eq (i := i+1) h2 (by omega)
    intro z l u
    have hh := h (z-a) (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ z)] at hh
  have e3 : p (i+3) = a+3*d := by
    apply next_prime_eq (i := i+2) h3 (by omega)
    intro z l u
    have hh := h (z-a) (by omega) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ z)] at hh
  refine ⟨i, ?_, e0⟩
  change p (i+1) - p i = p (i+2) - p (i+1) ∧ p (i+2) - p (i+1) = p (i+3) - p (i+2)
  omega

-- Cover each spoiled start by one of fewer than 3d sets, one for each extra offset.
lemma find_clean {s : Finset ℕ} {d : ℕ} {W B : ℤ} (hw : 0 ≤ W) (hb : 0 ≤ B)
    (hsize : (3 * (d : ℤ)) * B < (s.card : ℤ) * W)
    (hbound : ∀ r : ℕ, 0 < r → r < 3*d → r ≠ d → r ≠ 2*d →
      ((s.filter fun a => (a+r).Prime).card : ℤ) * W ≤ B) :
    ∃ a ∈ s, ∀ r : ℕ, 0 < r → r < 3*d → r ≠ d → r ≠ 2*d → ¬ (a+r).Prime := by
  classical
  let t := (range (3*d)).filter fun r => 0 < r ∧ r ≠ d ∧ r ≠ 2*d
  let f := fun (r : ℕ) => s.filter fun a => (a+r).Prime
  by_contra! hn
  have sub : s ⊆ t.biUnion f := by
    intro a ha
    obtain ⟨r, h0, h3, h1, h2, hp⟩ := hn a ha
    exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr h3, h0, h1, h2⟩, mem_filter.mpr ⟨ha, hp⟩⟩
  have tc : t.card ≤ 3*d := (card_filter_le _ _).trans (card_range _).le
  have sc : s.card ≤ ∑ r ∈ t, (f r).card := (card_le_card sub).trans card_biUnion_le
  apply hsize.not_ge
  calc
    (s.card : ℤ) * W ≤ (∑ r ∈ t, ((f r).card : ℤ)) * W :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast sc) hw
    _ = ∑ r ∈ t, ((f r).card : ℤ) * W := sum_mul _ _ _
    _ ≤ ∑ _r ∈ t, B := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hl, h0, h1, h2⟩ := mem_filter.mp hr
      exact hbound r h0 (mem_range.mp hl) h1 h2
    _ = (t.card : ℤ) * B := by simp
    _ ≤ (3 * (d : ℤ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast tc) hb

-- Only the two constant sign patterns have nonzero weight.
lemma signed_test (w x y z : ℤ) (hw : w = 1 ∨ w = -1) (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    w+x+y+z + (w*x*y + w*x*z + w*y*z + x*y*z) =
      (if w = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 then 8 else 0) -
      (if w = -1 ∧ x = -1 ∧ y = -1 ∧ z = -1 then 8 else 0) := by
  rcases hw with rfl | rfl <;> rcases hx with rfl | rfl <;>
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide

-- A positive sign means an odd number of factors. Three factors would exceed 3X.
lemma rough_prime {m n X : ℕ} (hlarge : 1 < n) (hsmall : n ≤ 3*X) (hd : n ∣ m)
    (hcut : 3*X < m.minFac ^ 3)
    (hs : (-1 : ℤ) ^ (n.primeFactorsList.length + 1) = 1) :
    n.Prime := by
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  have hl : ∀ q ∈ n.primeFactorsList, m.minFac ≤ q := by
    intro q hq
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
      (dvd_trans (Nat.dvd_of_mem_primeFactorsList hq) hd)
  match ll : n.primeFactorsList with
  | [] => rw [ll, List.prod_nil] at hprod; omega
  | [a] =>
    have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [ll]; simp : a ∈ n.primeFactorsList)
    have he : a = n := by simpa [ll] using hprod
    exact he ▸ ha
  | [a,b] => norm_num [ll] at hs
  | a::b::c::l =>
    rw [ll] at hl hprod
    simp only [List.prod_cons] at hprod
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hc := hl c (by simp)
    have ht : 1 ≤ l.prod := by by_contra! he; rw [show l.prod = 0 by omega] at hprod; simp at hprod; omega
    have hu : m.minFac ^ 3 ≤ n := by
      rw [← hprod]
      calc
        _ = m.minFac * (m.minFac * (m.minFac * 1)) := by ring
        _ ≤ a * (b * (c * l.prod)) := Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc ht))
    omega

lemma sign_cases (n : ℕ) :
    (-1 : ℤ)^n = 1 ∨ (-1 : ℤ)^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; rcases ih with h | h <;> simp [h]

-- Discarding the negative contribution from all-semiprime tuples gives an upper bound.
lemma signed_bound {X d : ℕ} (hx : 1 < X) :
  let R := (Ico X (2*X)).filter fun a =>
    a+3*d ≤ 3*X ∧ 3*X < (a * (a+d) * (a+2*d) * (a+3*d)).minFac ^ 3
  let s := fun n : ℕ => (-1 : ℤ) ^ (n.primeFactorsList.length + 1)
  let P := fun a : ℕ => a.Prime ∧ (a+d).Prime ∧ (a+2*d).Prime ∧ (a+3*d).Prime
  (∑ a ∈ R, (s a + s (a+d) + s (a+2*d) + s (a+3*d))) +
    (∑ a ∈ R, (s a * s (a+d) * s (a+2*d) + s a * s (a+d) * s (a+3*d) +
        s a * s (a+2*d) * s (a+3*d) + s (a+d) * s (a+2*d) * s (a+3*d))) ≤
    8 * (((Ico X (2*X)).filter P).card : ℤ) := by
  intro R s P
  classical
  rw [← sum_add_distrib]
  have hsub : R.filter P ⊆ (Ico X (2*X)).filter P :=
    filter_subset_filter P (filter_subset _ _)
  calc
    _ ≤ ∑ a ∈ R, if P a then (8 : ℤ) else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha', hb, hr⟩ := mem_filter.mp ha
      have lo := (mem_Ico.mp ha').1
      have classify : s a = 1 ∧ s (a+d) = 1 ∧ s (a+2*d) = 1 ∧ s (a+3*d) = 1 → P a := by
        rintro ⟨u,v,w,z⟩
        exact ⟨rough_prime (by omega) (by omega) (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hr u,
          rough_prime (by omega) (by omega) (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hr v,
          rough_prime (by omega) (by omega) (dvd_mul_of_dvd_left
            (dvd_mul_left _ _) _) hr w,
          rough_prime (by omega) (by omega) (dvd_mul_left _ _) hr z⟩
      rw [signed_test (s a) (s (a+d)) (s (a+2*d)) (s (a+3*d))
        (sign_cases _) (sign_cases _) (sign_cases _) (sign_cases _)]
      split_ifs <;> first | omega | tauto
    _ = 8 * ((R.filter P).card : ℤ) := by
      rw [← sum_filter]
      simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (by decide)

lemma choose_gap {H : ℕ} {F G : ℕ → ℤ} {W Y : ℤ}
    (h : (H : ℤ) * Y < ((∑ d ∈ Icc 1 H, F d) + ∑ d ∈ Icc 1 H, G d) * W) :
    ∃ d ∈ Icc 1 H, Y < (F d + G d) * W := by
  by_contra! hall
  apply h.not_ge
  rw [← sum_add_distrib, sum_mul]
  calc
    _ ≤ ∑ _d ∈ Icc 1 H, Y := sum_le_sum hall
    _ = _ := by simp [Nat.card_Icc]

-- The five-prime estimate leaves at least one progression with no intervening prime.
lemma extract_step {X d k U C : ℕ} (hd : 0 < d)
    (hu : 6*C ≤ U) (hu' : 0 < U)
    (hpr : let T := (Ico X (2*X)).filter fun a =>
        a.Prime ∧ (a+d).Prime ∧ (a+2*d).Prime ∧ (a+3*d).Prime
      4 * (X : ℤ) < 8 * (T.card : ℤ) * (k : ℤ)^4)
    (h5 : ∀ r : ℕ, 0 < r → r < 3*d → r ≠ d → r ≠ 2*d →
      let T := (Ico X (2*X)).filter fun a =>
        a.Prime ∧ (a+d).Prime ∧ (a+2*d).Prime ∧ (a+3*d).Prime ∧ (a+r).Prime
      (T.card : ℤ) * ((d : ℤ) * k^4) * (U : ℤ) ≤ (C : ℤ) * X) :
    ∃ i ∈ quartetStarts, X ≤ p i := by
  let T := (Ico X (2*X)).filter fun a =>
    a.Prime ∧ (a+d).Prime ∧ (a+2*d).Prime ∧ (a+3*d).Prime
  let W : ℤ := 6 * ((d : ℤ) * k^4)
  have hs : (3 * (d : ℤ)) * X < (T.card : ℤ) * W := by
    change 4 * (X : ℤ) < 8 * (T.card : ℤ) * (k : ℤ)^4 at hpr
    have hp := mul_lt_mul_of_pos_left hpr (show (0 : ℤ) < d by positivity)
    dsimp [W]
    linarith only [hp]
  have ht : ∀ r : ℕ, 0 < r → r < 3*d → r ≠ d → r ≠ 2*d →
      ((T.filter fun a => (a+r).Prime).card : ℤ) * W ≤ X := by
    intro r hl hh hn hn'
    have f := h5 r hl hh hn hn'
    have he : (T.filter fun a => (a+r).Prime) =
        ((Ico X (2*X)).filter fun a =>
          a.Prime ∧ (a+d).Prime ∧ (a+2*d).Prime ∧ (a+3*d).Prime ∧ (a+r).Prime) := by
      ext a
      simp [T, and_assoc]
    rw [he]
    dsimp only [W]
    apply le_of_mul_le_mul_right _ (show (0 : ℤ) < U by positivity)
    have hu'' : 6 * (C : ℤ) ≤ U := by exact_mod_cast hu
    have huX := mul_le_mul_of_nonneg_right hu'' (show (0 : ℤ) ≤ X by positivity)
    dsimp only at f
    linarith only [f, huX]
  obtain ⟨a, ha, hfree⟩ := find_clean (by dsimp [W]; positivity) (by positivity) hs ht
  obtain ⟨ha', h0, h1, h2, h3⟩ := mem_filter.mp ha
  obtain ⟨i, hi, he⟩ := start_of_clean hd h0 h1 h2 h3 hfree
  exact ⟨i, hi, (mem_Ico.mp ha').1.trans_eq he.symm⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a054800.main := by
  intro h1 h2 h3
  obtain ⟨K, h2⟩ := h2
  obtain ⟨C, L, h3⟩ := h3
  apply Set.infinite_of_forall_exists_gt
  intro b
  let v := 6*C+1
  obtain ⟨k,hk,hf⟩ := h1 (p b + K + L + (v^2)^2 + 1)
  have hkK : K ≤ k := by omega
  have hkL : L ≤ k := by omega
  have hu : v ≤ Nat.sqrt (Nat.sqrt k) := by
    rw [Nat.le_sqrt', Nat.le_sqrt']
    omega
  have hv : 6 * C ≤ Nat.sqrt (Nat.sqrt k) := by dsimp [v] at hu; omega
  have hv' : 0 < Nat.sqrt (Nat.sqrt k) := by dsimp [v] at hu; omega
  let X : ℕ := 2^k
  have hX : k < X := Nat.lt_two_pow_self
  have hlo : 1 < X := by omega
  let H := 6 * Nat.sqrt k
  let R := fun d : ℕ => (Ico X (2*X)).filter fun a =>
    a+3*d ≤ 3*X ∧ 3*X < (a * (a+d) * (a+2*d) * (a+3*d)).minFac ^ 3
  let s := fun n : ℕ => (-1 : ℤ) ^ (n.primeFactorsList.length + 1)
  let F := fun d : ℕ => ∑ a ∈ R d, (s a + s (a+d) + s (a+2*d) + s (a+3*d))
  let G := fun d : ℕ => ∑ a ∈ R d, (s a * s (a+d) * s (a+2*d) + s a * s (a+d) * s (a+3*d) +
        s a * s (a+2*d) * s (a+3*d) + s (a+d) * s (a+2*d) * s (a+3*d))
  have hg := h2 k hkK
  change 16 * (H : ℤ) * X < (∑ d ∈ Icc 1 H, F d) * (k : ℤ)^4 at hf
  change (-12 : ℤ) * H * X ≤ (∑ d ∈ Icc 1 H, G d) * (k : ℤ)^4 at hg
  have hsum : (H : ℤ) * (4 * (X : ℤ)) <
      ((∑ d ∈ Icc 1 H, F d) + ∑ d ∈ Icc 1 H, G d) * (k : ℤ)^4 := by
    linarith only [hf, hg]
  obtain ⟨d, hd, hwin⟩ := choose_gap hsum
  obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
  have hcard := mul_le_mul_of_nonneg_right (signed_bound (d := d) hlo)
    (show (0 : ℤ) ≤ (k : ℤ)^4 by positivity)
  obtain ⟨i, hi, hstart⟩ := extract_step (X := X) (k := k) hd1 hv hv'
    (lt_of_lt_of_le hwin hcard) (h3 k hkL d hd1 hd2)
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact ⟨i, hi, hm.lt_iff_lt.mp (by omega)⟩

end OMA.R_oeis_a054800_R1
