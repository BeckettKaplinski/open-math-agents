import OMAStatements.S_oeis_a338578

-- Reduction oeis-a338578.R1 of A338578: Primes p such that (r-p)*(r-q) > r, where q and r are the next two primes.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338578_R1

open Finset

/- Let t = floor(sqrt r / 4). For the possible r at a fixed scale, the
relevant starts x lie in a band of 36t+16 integers, so the two estimates
only ask for small exceptional proportions in this band. Each sum uses
one side of the hyperbola cut in the convolution of the Moebius function
with the number of distinct prime divisors. -/

private lemma indicator (n : ℕ) (hn : 0 < n) :
    (∑ z ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)) =
      if n.Prime then 1 else 0 := by
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k => if k.Prime then (1 : ℤ) else 0)
    (g := fun k => (k.primeFactors.card : ℤ))
  apply h.mp _ n hn
  intro k _
  rw [Nat.primeFactors_eq_to_filter_divisors_prime, sum_boole]

/-- A quantitative covering argument for any two exceptional sets. -/
private lemma find_prime {W U V : Finset ℕ} {t a : ℕ}
    (hcard : U.card + V.card < t)
    (hw : Ico a (a+t) ⊆ W)
    (h : ∀ x ∈ W, x ∉ U → x ∉ V → ∃ j < t, (x+j+1).Prime) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p < a+2*t := by
  have ex : ¬ Ico a (a+t) ⊆ U ∪ V := by
    intro s
    have d := (card_le_card s).trans (card_union_le U V)
    rw [Nat.card_Ico] at d
    omega
  obtain ⟨x, hx, hxn⟩ := not_subset.mp ex
  rw [mem_union, not_or] at hxn
  obtain ⟨j, hj, hp⟩ := h x (hw hx) hxn.1 hxn.2
  rw [mem_Ico] at hx
  exact ⟨_, hp, by omega, by omega⟩

/-- Two primes in the last 4t positions exclude the given index. -/
private lemma gaps (n t : ℕ) (r : ℕ) (hr : r = Nat.nth Nat.Prime (n+2))
    (ht : (4*t)^2 ≤ r) {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hlo : r-4*t < u) (huv : u < v) (hhi : v < r) :
    ¬ OMA.S_oeis_a338578.IsTermIndex n := by
  have hvq : v ≤ Nat.nth Nat.Prime (n+1) :=
    Nat.le_nth_of_lt_nth_succ (k := n+1) (hr ▸ hhi) hv
  have hup : u ≤ Nat.nth Nat.Prime n :=
    Nat.le_nth_of_lt_nth_succ (huv.trans_le hvq) hu
  unfold OMA.S_oeis_a338578.IsTermIndex
  rw [← hr, not_lt]
  rw [sq] at ht
  exact le_trans (Nat.mul_le_mul (by omega : r-Nat.nth Nat.Prime n ≤ 4*t)
    (by omega : r-Nat.nth Nat.Prime (n+1) ≤ 4*t)) ht

/-- Lower-tail bound for the part with small Moebius argument. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t ≥ T,
    let W := Ico (16*t^2-4*t) (16*(t+1)^2)
    let S := fun x : ℕ =>
      ∑ j ∈ range t, ∑ z ∈ (x+j+1).divisorsAntidiagonal.filter
        (fun z => z.1 ≤ t),
        ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)
    2 * (W.filter (fun x => 4 * (Nat.log 2 t : ℤ) * S x ≤ t)).card < t

/-- Upper bound on the count of large negative remainders. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t ≥ T,
    let W := Ico (16*t^2-4*t) (16*(t+1)^2)
    let R := fun x : ℕ =>
      ∑ j ∈ range t, ∑ z ∈ (x+j+1).divisorsAntidiagonal.filter
        (fun z => ¬ z.1 ≤ t),
        ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)
    2 * (W.filter (fun x => 4 * (Nat.log 2 t : ℤ) * R x < -(t : ℤ))).card < t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338578.main := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  let T := a+b+1
  apply (Set.finite_Iio ((4*T)^2)).subset
  intro n hn
  change n < (4*T)^2
  by_contra! hlarge
  let r := Nat.nth Nat.Prime (n+2)
  let t := Nat.sqrt r / 4
  have hT : T ≤ t := by
    have h : (4*T)^2 ≤ r := by
      have : n+2+2 ≤ r := Nat.add_two_le_nth_prime _
      omega
    have := Nat.le_sqrt'.mpr h
    unfold t
    omega
  have hlo : (4*t)^2 ≤ r := Nat.le_sqrt'.mp (by unfold t; omega)
  have hhi : r < (4*(t+1))^2 := Nat.sqrt_lt'.mp (by unfold t; omega)
  have ht : 0 < t := by unfold T at hT; omega
  have hrt : 4*t ≤ r := by nlinarith
  let W := Ico (16*t^2-4*t) (16*(t+1)^2)
  let S := fun x : ℕ =>
      ∑ j ∈ range t, ∑ z ∈ (x+j+1).divisorsAntidiagonal.filter
        (fun z => z.1 ≤ t),
        ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)
  let R := fun x : ℕ =>
      ∑ j ∈ range t, ∑ z ∈ (x+j+1).divisorsAntidiagonal.filter
        (fun z => ¬ z.1 ≤ t),
        ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)
  let U := (W.filter (fun x => 4 * (Nat.log 2 t : ℤ) * S x ≤ t))
  let V := (W.filter (fun x => 4 * (Nat.log 2 t : ℤ) * R x < -(t : ℤ)))
  have hU : 2 * U.card < t := ha t (by unfold T at hT; omega)
  have hV : 2 * V.card < t := hb t (by unfold T at hT; omega)
  have hcard : U.card + V.card < t := by omega
  have hit (x : ℕ) (hx : x ∈ W) (hu : x ∉ U) (hv : x ∉ V) :
      ∃ j < t, (x+j+1).Prime := by
    have hS : (t : ℤ) < 4 * (Nat.log 2 t : ℤ) * S x :=
      lt_of_not_ge fun h => hu (mem_filter.mpr ⟨hx, h⟩)
    have hR : -(t : ℤ) ≤ 4 * (Nat.log 2 t : ℤ) * R x :=
      le_of_not_gt fun h => hv (mem_filter.mpr ⟨hx, h⟩)
    by_contra! hnone
    have hz : S x + R x = 0 := by
      unfold S R
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro j hj
      rw [sum_filter_add_sum_filter_not, indicator _ (by omega),
        if_neg (hnone j (mem_range.mp hj))]
    have he := congrArg (fun y => 4 * (Nat.log 2 t : ℤ) * y) hz
    simp only [mul_add, mul_zero] at he
    omega
  have h₁ : 16*t^2 ≤ r := by nlinarith only [hlo]
  have h₂ : r < 16*(t+1)^2 := by nlinarith only [hhi]
  have inc (s : ℕ) (hs : r-4*t ≤ s) (hs' : s+t ≤ r) : Ico s (s+t) ⊆ W := by
    intro x hx
    rw [mem_Ico] at hx
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨u, hu, hu₁, hu₂⟩ := find_prime hcard (inc (r-4*t) le_rfl (by omega)) hit
  obtain ⟨v, hv, hv₁, hv₂⟩ := find_prime hcard (inc (r-2*t) (by omega) (by omega)) hit
  exact gaps n t r rfl hlo hu hv hu₁ (by omega) (by omega) hn

end OMA.R_oeis_a338578_R1
