import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1
import Mathlib


/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H1.R1.H2.R1`

Split of the leaf `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H1.R1.H2` (the deep
leaf of the one-dimensional core of
`oeis-a262922.R3.H1.R3.H1.R1.H1` for `R % 6 = 4`, carrying deep hits pinned
to the rows `k % 36 ∈ {17, 18, 19, 20}`) into a deep-escape test for the pure
two-dimensional map.

Write `X k := m k - (R-1)`. A pinned deep hit at row `k` gives
`3 * m k ≤ 2*k + 4*R - 4`, hence `0 < X k ∧ 3 * X k ≤ 2*k + R` (even with
one to spare). The core hypotheses (B), (C), (D) give, at every `k ≥ K`,
the one-step predicate of the merged alternating reduction of @William7743,
and the projection lemma of that reduction identifies the core trajectory
with the iteration of the pure map
`next (k, x) = (k+1, (x + 2*k + 3 + R) / gcd (x + R - 1) (2*k + 4))`
started at `(k, X k)`, for as long as the trajectory lives: the divisor at
the projected row is the divisor of the row.

So if, from every deep seed, the pure iteration reaches a unit coefficient
in finite time, then a single deep hit kills the core trajectory: at the
projected row the divisor is one, contradicting hypothesis (B) of the core
there. A cofinal sequence of pinned deep hits is therefore contradictory,
which is exactly the leaf being reduced. No coprimality, no envelope, no
`m` and no `K` remain in the new hypotheses: both are statements about the
pure two-dimensional map alone, in the format of the open first hypothesis
of that merged reduction (the bound on the escape time is not uniform, so
it is not part of the statements).

* H1 — *deep escape on the four-mod-six branch* (the branch of this leaf):
  from every deep seed the pure iteration reaches a unit coefficient.
* H2 — *deep escape off the four-mod-six branch*: the companion statement
  for the sibling deep leaves of the other residue classes.
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1

/-! ## The step predicate and the projection

`step_pred` is derived from the leaf's own hypotheses exactly as in the
merged sibling reduction of the same author; `arithmetic_step` and
`project` are ports of the merged alternating reduction of @William7743. -/

private theorem step_pred {R : ℕ} (hR : 1 ≤ R) (K : ℕ) (m : ℕ → ℕ)
    (hB : ∀ k ≥ K, 2 ≤ (m k).gcd (2*k+4))
    (hC : ∀ k ≥ K, (m k - (R-1)).gcd (2*k+3) = 1)
    (hD : ∀ k ≥ K, m (k+1) = (m k + 2*k+4) / (m k).gcd (2*k+4) + (R-1))
    (k : ℕ) (hk : K ≤ k) :
    2 ≤ (m k).gcd (2*k+4) ∧ (m k).gcd (2*k+4) ∣ 2*k+4 ∧
    (m k).gcd (2*k+4) * (m (k+1) - (R-1)) + 1 = (m k - (R-1)) + (2*k+4) + R ∧
    (m k - (R-1)).Coprime (2*k+4-1) ∧
    (m (k+1) - (R-1)).Coprime ((2*k+4) / (m k).gcd (2*k+4)) := by
  have hc := hC k hk
  have hc1 := hC (k+1) (by omega)
  have hmk : R ≤ m k := by
    by_cases h : R ≤ m k
    · exact h
    · exfalso
      rw [show m k - (R-1) = 0 from by omega, Nat.gcd_zero_left] at hc
      omega
  have hmk1 : R ≤ m (k+1) := by
    by_cases h : R ≤ m (k+1)
    · exact h
    · exfalso
      rw [show m (k+1) - (R-1) = 0 from by omega, Nat.gcd_zero_left] at hc1
      omega
  have hd := hD k hk
  have hdvd1 : (m k).gcd (2*k+4) ∣ m k := Nat.gcd_dvd_left _ _
  have hdvd2 : (m k).gcd (2*k+4) ∣ 2*k+4 := Nat.gcd_dvd_right _ _
  have hpos : 0 < (m k).gcd (2*k+4) := Nat.gcd_pos_of_pos_right _ (by omega)
  have hdvd : (m k).gcd (2*k+4) ∣ m k + 2*k+4 := by
    obtain ⟨t, ht⟩ := hdvd1
    obtain ⟨s, hs⟩ := hdvd2
    exact ⟨t + s, by rw [Nat.mul_add]; omega⟩
  -- the update in shifted coordinates
  have hX1 : m (k+1) - (R-1) = (m k + 2*k+4) / (m k).gcd (2*k+4) := by omega
  have hmul : (m k).gcd (2*k+4) * ((m k + 2*k+4) / (m k).gcd (2*k+4))
      = m k + 2*k+4 := Nat.mul_div_cancel' hdvd
  -- the division splits into coprime parts
  have hsplit : (m k + 2*k+4) / (m k).gcd (2*k+4)
      = m k / (m k).gcd (2*k+4) + (2*k+4) / (m k).gcd (2*k+4) := by
    have h1 : (m k).gcd (2*k+4) * (m k / (m k).gcd (2*k+4)) = m k :=
      Nat.mul_div_cancel' hdvd1
    have h2 : (m k).gcd (2*k+4) * ((2*k+4) / (m k).gcd (2*k+4)) = 2*k+4 :=
      Nat.mul_div_cancel' hdvd2
    have hsum : (m k / (m k).gcd (2*k+4) + (2*k+4) / (m k).gcd (2*k+4))
        * (m k).gcd (2*k+4) = m k + 2*k+4 := by
      have e1 : (m k / (m k).gcd (2*k+4)) * (m k).gcd (2*k+4) = m k := by
        rw [Nat.mul_comm]; exact h1
      have e2 : ((2*k+4) / (m k).gcd (2*k+4)) * (m k).gcd (2*k+4) = 2*k+4 := by
        rw [Nat.mul_comm]; exact h2
      rw [Nat.add_mul]
      omega
    rw [← hsum, Nat.mul_div_cancel _ hpos]
  refine ⟨hB k hk, hdvd2, ?_, ?_, ?_⟩
  · rw [hX1, hmul]
    omega
  · rw [show 2*k+4-1 = 2*k+3 by omega]
    exact Nat.coprime_iff_gcd_eq_one.mpr hc
  · rw [hX1, hsplit, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_left]
    exact Nat.coprime_iff_gcd_eq_one.mp
      (Nat.coprime_div_gcd_div_gcd hpos)

/-- The divisor of a step is the divisor of the value. Port of the merged
alternating reduction of @William7743. -/
private theorem arithmetic_step {R n x g y : ℕ} (hr : 4≤R) (f : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) :
    Nat.gcd (x+R-1) n=g := by
  obtain ⟨d,e⟩ := f.2.1
  have pos : 0<g := by have := f.1;omega
  have cp := f.2.2.2.2
  rw [e,Nat.mul_div_cancel_left _ pos] at cp
  have w : x+R-1+n=g*y := by have := f.2.2.1;omega
  have l := congrArg (fun t : ℕ => Nat.gcd t n) w
  rw [Nat.gcd_add_self_left,e,Nat.gcd_mul_left,cp.gcd_eq_one] at l
  rw [e]
  omega

/-- The pure two-dimensional iteration shadows the core trajectory. Port of
the merged alternating reduction of @William7743. -/
private theorem project {R K : ℕ} {X G : ℕ → ℕ} (hr : 4≤R)
    (f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k))
    (k : ℕ) (hk : K≤k) (j : ℕ) :
    (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,X k) = (k+j,X (k+j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    have d := f (k+j) (by omega)
    dsimp only
    rw [arithmetic_step hr d]
    have e := d.2.2.1
    have l := d.1
    rw [show X (k+j)+2*(k+j)+3+R = G (k+j)*X (k+j+1) by omega,
      Nat.mul_div_cancel_left _ (by omega : 0<G (k+j))]
    rfl

/-! ## The deep-escape leaves -/

/-- **Deep escape on the four-mod-six branch.** From every seed in the lower
third the pure two-dimensional iteration reaches a unit coefficient in
finite time. -/
def H1 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=4 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → 3*x≤2*k+R →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **Deep escape off the four-mod-six branch.** The same test for the other
residue classes of `R`, the companion of `H1` for the sibling deep leaves. -/
def H2 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6≠4 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → 3*x≤2*k+R →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **The reduction.** The deep leaf of the core for `R % 6 = 4` follows
from the deep-escape test of the pure two-dimensional map on that branch. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1.H2 := by
  intro hesc hesc0 R m K hR hReven hmod hA hB hC hD hE hpinned
  have hR1 : 1 ≤ R := by omega
  have f : ∀ k ≥ K, 2 ≤ (m k).gcd (2*k+4) ∧ (m k).gcd (2*k+4) ∣ 2*k+4 ∧
      (m k).gcd (2*k+4) * (m (k+1) - (R-1)) + 1 = (m k - (R-1)) + (2*k+4) + R ∧
      (m k - (R-1)).Coprime (2*k+4-1) ∧
      (m (k+1) - (R-1)).Coprime ((2*k+4) / (m k).gcd (2*k+4)) :=
    fun k hk => step_pred hR1 K m hB hC hD k hk
  have hmge : ∀ k ≥ K, R ≤ m k := by
    intro k hk
    by_cases h : R ≤ m k
    · exact h
    · exfalso
      have hc := hC k hk
      rw [show m k - (R-1) = 0 from by omega, Nat.gcd_zero_left] at hc
      omega
  -- a pinned deep hit at a row k₀ ≥ K
  obtain ⟨k₀, hk₀, hk36, hd₀⟩ := hpinned K
  have hge₀ := hmge k₀ hk₀
  have hx₀ : 0 < m k₀ - (R-1) := by omega
  have hxd : 3 * (m k₀ - (R-1)) ≤ 2*k₀ + R := by omega
  -- the deep-escape test at the hit
  obtain ⟨j, hj⟩ := hesc R hR hReven hmod k₀ (m k₀ - (R-1)) hx₀ hxd
  -- the projection identifies the iteration with the core trajectory
  have hproj : (fun p : ℕ × ℕ =>
        (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j]
        (k₀, m k₀ - (R-1)) = (k₀+j, m (k₀+j) - (R-1)) :=
    project (R := R) (K := K) (X := fun k => m k - (R-1))
      (G := fun k => (m k).gcd (2*k+4)) hR f k₀ hk₀ j
  rw [hproj] at hj
  have hj' : Nat.gcd (m (k₀+j) - (R-1) + R - 1) (2*(k₀+j)+4) = 1 := hj
  -- read the coefficient as the divisor of the core row
  have hgej := hmge (k₀+j) (by omega)
  have hfin : (m (k₀+j)).gcd (2*(k₀+j)+4) = 1 := by
    have h1 : m (k₀+j) - (R-1) + R - 1 = m (k₀+j) := by omega
    rw [← h1]
    exact hj'
  exact absurd (hB (k₀+j) (by omega)) (by rw [hfin]; omega)

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1
