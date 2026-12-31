import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H1.R1`

Split of the leaf `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H1` (the one-dimensional
core of `oeis-a262922.R3.H1.R3.H1.R1.H1` for `R % 6 ≠ 2`) into two deep-zone
leaves, one for each residue `R % 6 = 0` and `R % 6 = 4`.

## The deep hit

For a core trajectory `m` write `X k := m k - (R-1)` and `G k := gcd (m k) (2*k+4)`.
The hypotheses of the leaf give, at every `k ≥ K`, the one-step predicate of the
alternating reduction of @William7743:

* `2 ≤ G k`, `G k ∣ 2*k+4`, `G k * X (k+1) + 1 = X k + (2*k+4) + R`,
  `X k` coprime to `2*k+3`, `X (k+1)` coprime to `(2*k+4) / G k`.

Two window theorems of that merged reduction are reproved here privately (the
submission rules allow importing only the parent module and Mathlib, so the
merged file cannot be imported directly; the proofs below are ports of its
one-step rules, rewritten for core Lean): for `R % 6 = 0`, every block
`k, k+1` with `k ≡ 6 [MOD 12]` contains a divisor `G ≥ 6`; for `R % 6 = 4`,
every block `k, …, k+3` with `k ≡ 16 [MOD 36]` contains one. A divisor `G ≥ 6`
under the envelope drops the next value into the deep zone
(`3 * m (k+1) ≤ 2*(k+1) + 4*R - 4`).

So each new hypothesis receives a cofinal sequence of deep hits pinned to fixed
residue classes of the row. What remains for both leaves is the descent: kill
the trajectory from a deep value, with the coprimality constraint of the core
(which the pure two-dimensional system of the sibling reduction lacks).
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1

/-! ## Core arithmetic helpers -/

private theorem two_dvd_mul {a b : ℕ} (h : 2 ∣ a * b) : 2 ∣ a ∨ 2 ∣ b := by
  by_cases ha : a % 2 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  by_cases hb : b % 2 = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)
  exfalso
  have h' : (a * b) % 2 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at h'
  rw [show a % 2 = 1 from by omega, show b % 2 = 1 from by omega] at h'
  omega

private theorem three_dvd_mul {a b : ℕ} (h : 3 ∣ a * b) : 3 ∣ a ∨ 3 ∣ b := by
  by_cases ha : a % 3 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  by_cases hb : b % 3 = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)
  exfalso
  have h' : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at h'
  rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with ha1 | ha1
  · rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with hb1 | hb1
    · rw [ha1, hb1] at h'; omega
    · rw [ha1, hb1] at h'; omega
  · rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with hb1 | hb1
    · rw [ha1, hb1] at h'; omega
    · rw [ha1, hb1] at h'; omega

private theorem not_two_dvd_of_coprime {y u : ℕ} (hy : 2 ∣ y) (hc : y.Coprime u) :
    ¬ 2 ∣ u := by
  intro h
  have hd : 2 ∣ y.gcd u := Nat.dvd_gcd hy h
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hd
  omega

private theorem not_three_dvd_of_coprime {y u : ℕ} (hy : 3 ∣ y) (hc : y.Coprime u) :
    ¬ 3 ∣ u := by
  intro h
  have hd : 3 ∣ y.gcd u := Nat.dvd_gcd hy h
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hd
  omega

/-- A factor `8` of `g * u` with `u` odd already divides `g`. -/
private theorem dvd8_of_dvd_mul {g u : ℕ} (h : 8 ∣ g * u) (hu : ¬ 2 ∣ u) : 8 ∣ g := by
  by_cases hg : g % 8 = 0
  · exact Nat.dvd_of_mod_eq_zero hg
  exfalso
  have hmod : u % 2 = 1 := by
    by_cases h0 : u % 2 = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hu
    · omega
  have hdm : u = 8 * (u / 8) + u % 8 := (Nat.div_add_mod u 8).symm
  have hmul : g * u = g * (8 * (u / 8)) + g * (u % 8) := by
    rw [← Nat.mul_add, ← hdm]
  have hdvd1 : 8 ∣ g * (8 * (u / 8)) := by
    rw [Nat.mul_comm g (8 * (u / 8))]
    exact ⟨(u / 8) * g, by rw [Nat.mul_assoc]⟩
  have hfin : 8 ∣ g * (u % 8) := by
    obtain ⟨p, hp⟩ := h
    obtain ⟨q, hq⟩ := hdvd1
    have hq2 : g * (u % 8) = 8 * (p - q) := by omega
    exact ⟨p - q, by omega⟩
  rcases (show u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 by omega) with h1 | h1 | h1 | h1
  · rw [h1, Nat.mul_one] at hfin; omega
  · rw [h1] at hfin; omega
  · rw [h1] at hfin; omega
  · rw [h1] at hfin; omega

/-- A factor `9` of `g * u` with `3 ∤ u` already divides `g`. -/
private theorem dvd9_of_dvd_mul {g u : ℕ} (h : 9 ∣ g * u) (hu : ¬ 3 ∣ u) : 9 ∣ g := by
  by_cases hg : g % 9 = 0
  · exact Nat.dvd_of_mod_eq_zero hg
  exfalso
  have h3 : 3 ∣ g * u := by
    obtain ⟨p, hp⟩ := h
    exact ⟨3 * p, by omega⟩
  rcases three_dvd_mul h3 with hg' | hu'
  · obtain ⟨q, hq⟩ := hg'
    have heq : 3 * (q * u) = g * u := by rw [hq, Nat.mul_assoc]
    have h9 : 9 ∣ 3 * (q * u) := by rw [heq]; exact h
    have h3x : 3 ∣ q * u :=
      Nat.dvd_of_mod_eq_zero (by have := Nat.mod_eq_zero_of_dvd h9; omega)
    rcases three_dvd_mul h3x with hg'' | hu''
    · obtain ⟨w, hw⟩ := hg''
      have h9g : 9 ∣ g := by rw [hq, hw]; exact ⟨w, by omega⟩
      exact hg (Nat.mod_eq_zero_of_dvd h9g)
    · exact absurd hu'' hu
  · exact absurd hu' hu

/-! ## One-step rules (ports to core Lean of the merged one-step rules of
@William7743; a step records the divisor bound, divisibility, update and the
two coprimalities, exactly as there). -/

private theorem no_three {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (f : 3 ∣ n-1) :
    x%3≠0 := by
  intro v
  have v' : 3 ∣ x := Nat.dvd_of_mod_eq_zero v
  have hd : 3 ∣ x.gcd (n-1) := Nat.dvd_gcd v' f
  rw [Nat.coprime_iff_gcd_eq_one.mp h.2.2.2.1] at hd
  omega

private theorem odd_at_eight {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (en : 8 ∣ n) (small : ¬8 ∣ g) :
    y%2=1 := by
  by_cases hy : y % 2 = 0
  · exfalso
    have hy2 : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy
    have hnu : ¬ 2 ∣ n / g := not_two_dvd_of_coprime hy2 h.2.2.2.2
    have hgn : g * (n / g) = n := Nat.mul_div_cancel' h.2.1
    exact small (dvd8_of_dvd_mul (by rw [hgn]; exact en) hnu)
  · omega

private theorem nine_divisor {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (en : 9 ∣ n) (hy : 3 ∣ y) : 9 ∣ g := by
  have hnu : ¬ 3 ∣ n / g := not_three_dvd_of_coprime hy h.2.2.2.2
  have hgn : g * (n / g) = n := Nat.mul_div_cancel' h.2.1
  exact dvd9_of_dvd_mul (by rw [hgn]; exact en) hnu

private theorem difference {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (v : g%3=2) :
    (2*y+1)%3=(x+n+R)%3 := by
  have hgy : 3 * (g / 3) + g % 3 = g := Nat.div_add_mod g 3
  have hmul : g * y = 3 * ((g / 3) * y) + (g % 3) * y := by
    have h1 : g * y = (3 * (g / 3) + g % 3) * y := by rw [hgy]
    rw [h1, Nat.add_mul, Nat.mul_assoc]
  rw [v] at hmul
  have hshift : g*y+1 = 3*((g/3)*y) + (2*y+1) := by omega
  have hmod : ((2*y+1) + 3*((g/3)*y)) % 3 = (2*y+1) % 3 :=
    Nat.add_mul_mod_self_left _ _ _
  rw [← h.2.2.1, hshift]
  omega

private theorem rule_avoids {R n x g y p : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (hn : ¬p ∣ n) : ¬p ∣ g := by
  intro d
  obtain ⟨t, ht⟩ := d
  obtain ⟨s, hs⟩ := h.2.1
  exact hn ⟨t * s, by rw [hs, ht, Nat.mul_assoc]⟩

private theorem absorb_two {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (div : 2 ∣ n) (prod : 2 ∣ g*y) : 2 ∣ g := by
  rcases two_dvd_mul prod with hg | hy
  · exact hg
  · have hnu : ¬ 2 ∣ n / g := not_two_dvd_of_coprime hy h.2.2.2.2
    have hgn : g * (n / g) = n := Nat.mul_div_cancel' h.2.1
    have hd2 : 2 ∣ g * (n / g) := by rw [hgn]; exact div
    rcases two_dvd_mul hd2 with hg' | hu'
    · exact hg'
    · exact absurd hu' hnu

private theorem absorb_three {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (div : 3 ∣ n) (prod : 3 ∣ g*y) : 3 ∣ g := by
  rcases three_dvd_mul prod with hg | hy
  · exact hg
  · have hnu : ¬ 3 ∣ n / g := not_three_dvd_of_coprime hy h.2.2.2.2
    have hgn : g * (n / g) = n := Nat.mul_div_cancel' h.2.1
    have hd2 : 3 ∣ g * (n / g) := by rw [hgn]; exact div
    rcases three_dvd_mul hd2 with hg' | hu'
    · exact hg'
    · exact absurd hu' hnu

private theorem rule_even {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (r : R%2=0) (e : n%2=0) (o : x%2=1) : 2 ∣ g := by
  have hmod : (g*y+1) % 2 = 1 := by rw [h.2.2.1]; omega
  have prod : 2 ∣ g*y := Nat.dvd_of_mod_eq_zero (by have := hmod; omega)
  exact absorb_two h (Nat.dvd_of_mod_eq_zero e) prod

/-! ## The two window theorems (ports; the shapes and the case analyses are
those of the merged reduction of @William7743). -/

private theorem first_window {R n x y z w v a b c d : ℕ}
    (r : R%6=0) (t : n%24=16) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    8 ∣ a ∨ (2 ∣ b ∧ b%3≠2) := by
  by_cases e : 8 ∣ a
  · exact Or.inl e
  have oy := odd_at_eight A (by omega) e
  have tx := no_three A (by omega)
  have ny : ¬3 ∣ y := by
    intro yy
    obtain ⟨c, hc⟩ := yy
    have q : 3 ∣ a * y := ⟨a * c, by rw [hc, Nat.mul_left_comm]⟩
    have s := A.2.2.1
    omega
  refine Or.inr ⟨rule_even B (by omega) (by omega) oy,?_⟩
  intro hb
  have nz : ¬3 ∣ z := by
    intro z0
    obtain ⟨c2, hc2⟩ := z0
    have prod3 : 3 ∣ b * z := ⟨b * c2, by rw [hc2, Nat.mul_left_comm]⟩
    have d0 : 3 ∣ b := absorb_three B (by omega) prod3
    omega
  have rel := difference B hb
  have zz : z%3=2 := by omega
  have ww := no_three D (by omega)
  have cc := rule_avoids C (show ¬3 ∣ n+4 by omega)
  have prod : 3 ∣ c*w := by have := C.2.2.1;omega
  rcases three_dvd_mul prod with f|f <;> omega

private theorem second_window {R n x y z w v a b c d : ℕ}
    (r : R%6=4) (t : n%72=36) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    9 ∣ a ∨ b%3=1 ∨ 8 ∣ c ∨ 6 ∣ d := by
  by_cases e : 9 ∣ a
  · exact Or.inl e
  by_cases f : b%3=1
  · exact Or.inr (Or.inl f)
  by_cases g : 8 ∣ c
  · exact Or.inr (Or.inr (Or.inl g))
  have ny : ¬3 ∣ y := fun h => e (nine_divisor A (by omega) h)
  have bb := rule_avoids B (show ¬3 ∣ n+2 by omega)
  have rel := difference B (by omega)
  have z0 := no_three C (by omega)
  have zz : z%3=2 := by omega
  have ow := odd_at_eight C (by omega) g
  have cc := rule_avoids C (show ¬3 ∣ n+4 by omega)
  have prod : 3 ∣ c*w := by have := C.2.2.1;omega
  have ww := (three_dvd_mul prod).resolve_left cc
  have e2 := rule_even D (by omega) (by omega) ow
  have e3 := absorb_three D (by omega) (by have := D.2.2.1;omega)
  exact Or.inr (Or.inr (Or.inr (by
    have h2 : d % 2 = 0 := by have := Nat.mod_eq_zero_of_dvd e2; omega
    have h3 : d % 3 = 0 := by have := Nat.mod_eq_zero_of_dvd e3; omega
    omega)))

private theorem large_zero {R n x y z w v a b c d : ℕ}
    (r : R%6=0) (t : n%24=16) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    8≤a ∨ 6≤b := by
  have aa := A.1
  have bb := B.1
  have u := rule_avoids B (show ¬4 ∣ n+2 by omega)
  rcases first_window r t A B C D with h|⟨h,k⟩ <;> omega

private theorem large_four {R n x y z w v a b c d : ℕ}
    (r : R%6=4) (t : n%72=36) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    9≤a ∨ 7≤b ∨ 8≤c ∨ 6≤d := by
  have aa := A.1
  have bb := B.1
  have c0 := C.1
  have dd := D.1
  have u := rule_avoids B (show ¬4 ∣ n+2 by omega)
  rcases second_window r t A B C D with h|h|h|h <;> omega

private theorem four_slots {R K : ℕ} {X G : ℕ → ℕ} (f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k))
    (k : ℕ) (hk : K≤k) :
    (R%6=0 → (2*k+4)%24=16 →
      8≤G k ∨ 6≤G (k+1)) ∧
    (R%6=4 → (2*k+4)%72=36 →
      9≤G k ∨ 7≤G (k+1) ∨ 8≤G (k+2) ∨ 6≤G (k+3)) := by
  have a := f k hk
  have b := f (k+1) (by omega)
  have c := f (k+2) (by omega)
  have d := f (k+3) (by omega)
  rw [show 2*(k+1)+4=2*k+4+2 by omega] at b
  rw [show 2*(k+2)+4=2*k+4+4 by omega] at c
  rw [show 2*(k+3)+4=2*k+4+6 by omega] at d
  exact ⟨fun r t => large_zero r t a b c d,fun r t => large_four r t a b c d⟩

/-- A divisor of at least six under the envelope drops the next value into the
deep zone (port of `rule_third` of the merged reduction of @William7743). -/
private theorem rule_third {R n x y g : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (upper : x+5 ≤ n+R) (six : 6≤g) : 3*y+3≤n+R := by
  have e := h.2.2.1
  have u := Nat.mul_le_mul_right y six
  omega

/-! ## From the core hypotheses to the step predicate -/

/-- The core values obey William7743's one-step predicate. -/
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

/-! ## The two deep-kill leaves -/

/-- **Deep-kill for `R % 6 = 0`.** The core hypotheses plus a cofinal sequence
of deep hits at rows `k % 12 ∈ {7, 8}` are contradictory. -/
def H1 : Prop :=
  ∀ (R : ℕ) (m : ℕ → ℕ) (K : ℕ), 4 ≤ R → Even R → R % 6 = 0 →
    (∀ k ≥ K, m k ≤ 2 * k + 2 * R - 2) →
    (∀ k ≥ K, 2 ≤ (m k).gcd (2 * k + 4)) →
    (∀ k ≥ K, (m k - (R - 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ K, m (k + 1) = (m k + 2 * k + 4) / (m k).gcd (2 * k + 4) + (R - 1)) →
    (∀ M, ∃ k ≥ M, 3 ≤ (m k).gcd (2 * k + 4)) →
    (∀ M, ∃ k ≥ M, (k % 12 = 7 ∨ k % 12 = 8) ∧ 3 * m k ≤ 2 * k + 4 * R - 4) →
    False

/-- **Deep-kill for `R % 6 = 4`.** The core hypotheses plus a cofinal sequence
of deep hits at rows `k % 36 ∈ {17, 18, 19, 20}` are contradictory. -/
def H2 : Prop :=
  ∀ (R : ℕ) (m : ℕ → ℕ) (K : ℕ), 4 ≤ R → Even R → R % 6 = 4 →
    (∀ k ≥ K, m k ≤ 2 * k + 2 * R - 2) →
    (∀ k ≥ K, 2 ≤ (m k).gcd (2 * k + 4)) →
    (∀ k ≥ K, (m k - (R - 1)).gcd (2 * k + 3) = 1) →
    (∀ k ≥ K, m (k + 1) = (m k + 2 * k + 4) / (m k).gcd (2 * k + 4) + (R - 1)) →
    (∀ M, ∃ k ≥ M, 3 ≤ (m k).gcd (2 * k + 4)) →
    (∀ M, ∃ k ≥ M, (k % 36 = 17 ∨ k % 36 = 18 ∨ k % 36 = 19 ∨ k % 36 = 20) ∧
      3 * m k ≤ 2 * k + 4 * R - 4) →
    False

/-- **The reduction.** The leaf `H1` of the one-dimensional core follows from
the two deep-kill leaves. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2.H1 := by
  intro dk0 dk4 R m K hR hReven hmod hA hB hC hD hE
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
  have hR6 : R % 6 = 0 ∨ R % 6 = 2 ∨ R % 6 = 4 := by
    obtain ⟨r, hr⟩ := hReven
    omega
  -- the envelope in shifted coordinates
  have henv : ∀ k ≥ K, (m k - (R-1)) + 5 ≤ (2*k+4) + R := by
    intro k hk; have := hA k hk; omega
  -- a divisor ≥ 6 at row b ≥ K drops row b+1 into the deep zone
  have hdeep : ∀ b ≥ K, 6 ≤ (m b).gcd (2*b+4) →
      3 * m (b+1) ≤ 2*(b+1) + 4*R - 4 := by
    intro b hb hb6
    have hrt := rule_third (f b hb) (henv b hb) hb6
    have hge := hmge (b+1) (by omega)
    omega
  by_cases h0 : R % 6 = 0
  · refine dk0 R m K hR hReven h0 hA hB hC hD hE ?_
    intro M
    obtain ⟨k, hkK, hkM, hk12⟩ : ∃ k, K ≤ k ∧ M ≤ k ∧ k % 12 = 6 :=
      ⟨12 * ((M/12) + K + 1) + 6, by omega, by omega, by omega⟩
    have hslot := (four_slots (R := R) (K := K)
      (X := fun j => m j - (R-1)) (G := fun j => (m j).gcd (2*j+4))
      f k hkK).1 h0 (by omega)
    rcases hslot with hb | hb
    · exact ⟨k+1, by omega, by omega, hdeep k hkK (by omega)⟩
    · exact ⟨k+2, by omega, by omega, hdeep (k+1) (by omega) (by omega)⟩
  · refine dk4 R m K hR hReven (by omega) hA hB hC hD hE ?_
    intro M
    obtain ⟨k, hkK, hkM, hk36⟩ : ∃ k, K ≤ k ∧ M ≤ k ∧ k % 36 = 16 :=
      ⟨36 * ((M/36) + K + 1) + 16, by omega, by omega, by omega⟩
    have hslot := (four_slots (R := R) (K := K)
      (X := fun j => m j - (R-1)) (G := fun j => (m j).gcd (2*j+4))
      f k hkK).2 (by omega) (by omega)
    rcases hslot with hb | hb | hb | hb
    · exact ⟨k+1, by omega, by omega, hdeep k hkK (by omega)⟩
    · exact ⟨k+2, by omega, by omega, hdeep (k+1) (by omega) (by omega)⟩
    · exact ⟨k+3, by omega, by omega, hdeep (k+2) (by omega) (by omega)⟩
    · exact ⟨k+4, by omega, by omega, hdeep (k+3) (by omega) (by omega)⟩

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1
