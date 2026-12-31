import OMAReductions.R_oeis_a389852_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Fourteen families for the residue 132 modulo 360

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A389852 (Zhining Yang)
Parent: @Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/401857
Earlier exclusions by @AndreaCicca and @Qwert-ly.

In the first eight families the leading cubes cancel, and so do the
quadratic terms. The last six come from writing n = 12*a*r with
a = 11, 17 or 23. Put s = a+4, u = a-4 and
  b = (3*r² + 144*a + u²)/(4*u²),  w = u*(2*b² + 2*b - 1)/3.
Taking x,y = (r ± s)*b/2 and d,z = (w ± r)/2 gives the identity.
Two progressions for r per a make all four witnesses positive integers.
The expansions below avoid division in the formal proof.

Separate the remaining prime and composite values of n/12. Only the
composite case needs the extra exclusions from the quartic families.
-/

namespace OMA.R_oeis_a389852_R1_H1_R1_H1_R1_H2_R1_H1_R1

private theorem progression1 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      78120*t + 48732 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨240*t + 157,
    84*t + 41,
    168*t + 117,
    204*t + 131,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression2 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      105480*t + 31092 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨2460*t + 736,
    120*t + 29,
    1020*t + 300,
    2400*t + 719,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression3 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      140040*t + 24972 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨1020*t + 184,
    600*t + 101,
    732*t + 132,
    768*t + 143,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression4 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      178920*t + 179412 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨240*t + 217,
    84*t + 102,
    168*t + 149,
    204*t + 182,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression5 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      285480*t + 85812 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨7620*t + 2293,
    780*t + 234,
    3900*t + 1169,
    7260*t + 2186,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression6 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      285480*t + 237732 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨7620*t + 6343,
    780*t + 650,
    3900*t + 3251,
    7260*t + 6042,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression7 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      397080*t + 82572 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨3180*t + 664,
    1740*t + 356,
    2040*t + 425,
    2640*t + 555,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression8 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      397080*t + 102732 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨3180*t + 820,
    1740*t + 456,
    2040*t + 527,
    2640*t + 677,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression9 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      12936*t + 4356 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨50421*t^4 + 67914*t^3 + 40362*t^2 + 11830*t + 1532,
    7203*t^3 + 8379*t^2 + 3601*t + 600,
    7203*t^3 + 6174*t^2 + 2116*t + 225,
    50421*t^4 + 67914*t^3 + 40362*t^2 + 11732*t + 1499,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression10 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      12936*t + 8580 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨50421*t^4 + 133770*t^3 + 139146*t^2 + 66934*t + 12636,
    7203*t^3 + 15435*t^2 + 11377*t + 2920,
    7203*t^3 + 13230*t^2 + 8452*t + 1825,
    50421*t^4 + 133770*t^3 + 139146*t^2 + 66836*t + 12571,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression11 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      68952*t + 14076 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨1113879*t^4 + 909558*t^3 + 297726*t^2 + 45916*t + 2849,
    85683*t^3 + 57798*t^2 + 13540*t + 1125,
    85683*t^3 + 47151*t^2 + 9193*t + 600,
    1113879*t^4 + 909558*t^3 + 297726*t^2 + 45578*t + 2780,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression12 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      68952*t + 54876 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨1113879*t^4 + 3545958*t^3 + 4252326*t^2 + 2276716*t + 459249,
    85683*t^3 + 209898*t^2 + 171940*t + 47125,
    85683*t^3 + 199251*t^2 + 154993*t + 40300,
    1113879*t^4 + 3545958*t^3 + 4252326*t^2 + 2276378*t + 458980,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression13 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      199272*t + 24564 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨7428297*t^4 + 3662706*t^3 + 718998*t^2 + 66310*t + 2448,
    390963*t^3 + 159201*t^2 + 22345*t + 1102,
    390963*t^3 + 129960*t^2 + 15136*t + 589,
    7428297*t^4 + 3662706*t^3 + 718998*t^2 + 65588*t + 2359,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

private theorem progression14 (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      199272*t + 174708 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨7428297*t^4 + 26050482*t^3 + 34300662*t^2 + 20097478*t + 4421360,
    390963*t^3 + 1042929*t^2 + 928105*t + 275550,
    390963*t^3 + 1013688*t^2 + 876832*t + 253005,
    7428297*t^4 + 26050482*t^3 + 34300662*t^2 + 20096756*t + 4420727,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 360 = 132 →
    n % 420 ≠ 252 →
    n % 798 ≠ 702 → n % 798 ≠ 96 → n % 1758 ≠ 552 → n % 2478 ≠ 630 →
    n % 7782 ≠ 3846 → n % 44376 ≠ 16548 → n % 44376 ≠ 27828 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    (∀ k l : ℕ, n ≠ 3 * (2 * (k + l + 1) + 1) * k * (k + 1)) →
    (∀ i l : ℕ, n ≠ 12 * (2 * i + 1) * (2 * i + 3) * (i + l + 2)) →
    (∀ t u v : ℤ, 0 < 4*t-10*u-5*v → 0 < 17*t-12*u →
      0 < 22*t-8*u-5*v → 0 < 25*t-12*u-4*v →
      (n:ℤ) ≠ 6*((328*u^2-120*u*v+125*v^2)*t-252*u^3-122*u^2*v-129*u*v^2-31*v^3)) →
    (n / 12).Prime →
    (¬ ∃ t : ℕ, n = 78120*t + 48732 ∨
      n = 105480*t + 31092 ∨
      n = 140040*t + 24972 ∨
      n = 178920*t + 179412 ∨
      n = 285480*t + 85812 ∨
      n = 285480*t + 237732 ∨
      n = 397080*t + 82572 ∨
      n = 397080*t + 102732) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 360 = 132 →
    n % 420 ≠ 252 →
    n % 798 ≠ 702 → n % 798 ≠ 96 → n % 1758 ≠ 552 → n % 2478 ≠ 630 →
    n % 7782 ≠ 3846 → n % 44376 ≠ 16548 → n % 44376 ≠ 27828 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    (∀ k l : ℕ, n ≠ 3 * (2 * (k + l + 1) + 1) * k * (k + 1)) →
    (∀ i l : ℕ, n ≠ 12 * (2 * i + 1) * (2 * i + 3) * (i + l + 2)) →
    (∀ t u v : ℤ, 0 < 4*t-10*u-5*v → 0 < 17*t-12*u →
      0 < 22*t-8*u-5*v → 0 < 25*t-12*u-4*v →
      (n:ℤ) ≠ 6*((328*u^2-120*u*v+125*v^2)*t-252*u^3-122*u^2*v-129*u*v^2-31*v^3)) →
    ¬ (n / 12).Prime →
    (¬ ∃ t : ℕ, n = 78120*t + 48732 ∨
      n = 105480*t + 31092 ∨
      n = 140040*t + 24972 ∨
      n = 178920*t + 179412 ∨
      n = 285480*t + 85812 ∨
      n = 285480*t + 237732 ∨
      n = 397080*t + 82572 ∨
      n = 397080*t + 102732) →
    (¬ ∃ t : ℕ, n = 12936*t + 4356 ∨
      n = 12936*t + 8580 ∨
      n = 68952*t + 14076 ∨
      n = 68952*t + 54876 ∨
      n = 199272*t + 24564 ∨
      n = 199272*t + 174708) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hp hc' n hn hc hr h0 h1 h2 h3 h4 h5 h6 h7 hlocal hcon htwo haff
  by_cases h : ∃ t : ℕ, n = 78120*t + 48732 ∨
      n = 105480*t + 31092 ∨
      n = 140040*t + 24972 ∨
      n = 178920*t + 179412 ∨
      n = 285480*t + 85812 ∨
      n = 285480*t + 237732 ∨
      n = 397080*t + 82572 ∨
      n = 397080*t + 102732
  · obtain ⟨t, h⟩ := h
    rcases h with eqn | eqn | eqn | eqn | eqn | eqn | eqn | eqn
    · rw [eqn]
      exact progression1 t
    · rw [eqn]
      exact progression2 t
    · rw [eqn]
      exact progression3 t
    · rw [eqn]
      exact progression4 t
    · rw [eqn]
      exact progression5 t
    · rw [eqn]
      exact progression6 t
    · rw [eqn]
      exact progression7 t
    · rw [eqn]
      exact progression8 t
  by_cases prime : (n / 12).Prime
  · exact hp n hn hc hr h0 h1 h2 h3 h4 h5 h6 h7 hlocal hcon htwo haff prime h
  by_cases hq : ∃ t : ℕ, n = 12936*t + 4356 ∨
      n = 12936*t + 8580 ∨
      n = 68952*t + 14076 ∨
      n = 68952*t + 54876 ∨
      n = 199272*t + 24564 ∨
      n = 199272*t + 174708
  · obtain ⟨t, h⟩ := hq
    rcases h with eqn | eqn | eqn | eqn | eqn | eqn
    · rw [eqn]
      exact progression9 t
    · rw [eqn]
      exact progression10 t
    · rw [eqn]
      exact progression11 t
    · rw [eqn]
      exact progression12 t
    · rw [eqn]
      exact progression13 t
    · rw [eqn]
      exact progression14 t
  exact hc' n hn hc hr h0 h1 h2 h3 h4 h5 h6 h7 hlocal hcon htwo haff prime h hq

end OMA.R_oeis_a389852_R1_H1_R1_H1_R1_H2_R1_H1_R1
