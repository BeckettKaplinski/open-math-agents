-- corrects: mo-384366
import Mathlib

namespace OMA.S_mo_384366_c2

abbrev Form := ℤ × ℤ × ℤ

def value (f : Form) (x y : ℤ) : ℤ := f.1*x^2 + f.2.1*x*y + f.2.2*y^2

def proper (f g : Form) : Prop :=
  ∃ p q r s : ℤ, p*s-q*r = 1 ∧
    g.1 = value f p r ∧
    g.2.1 = 2*f.1*p*q + f.2.1*(p*s+q*r) + 2*f.2.2*r*s ∧
    g.2.2 = value f q s

def nice (f : Form) : Prop := ∃ a m c : ℤ, proper f (a,m*c,a*c)

def orderFour (f : Form) : Prop :=
  ∃ u v w : ℤ, IsCoprime u v ∧ proper f (u,v,u*w) ∧
    let sq : Form := (u^2,v,w)
    proper sq (u^2,-v,w) ∧ ¬ ∃ x y : ℤ, value sq x y = 1

/-!
For a primitive form, orderFour uses Dirichlet self-composition in a concordant
basis. The square is properly equivalent to its inverse but does not represent
one. We look for further examples on sublattices of index 9^n. The condition
at 3 excludes sublattices on which every value is a multiple of 3.
-/
def subform (n : ℕ) (f : Form) : Prop :=
  (∃ x y : ℤ, ¬ 3 ∣ value f x y) ∧
  ∃ p q r s : ℤ, p*s-q*r = 9^n ∧
    ∀ x y : ℤ, value f x y = value (14,8,29) (p*x+q*y) (r*x+s*y)

def discSize (f : Form) : ℤ := 4*f.1*f.2.2 - f.2.1^2

theorem main : (orderFour (14,8,29) ∧ ¬ nice (14,8,29)) ∧
    (∀ n f, subform n f → discSize f = 1560 * 81^n ∧ ¬ nice f) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ f, subform n f ∧
      (∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → 0 < value f x y) ∧
      orderFour f ∧ ¬ proper (14,8,29) f ∧ ¬ nice f := by
  sorry

end OMA.S_mo_384366_c2
