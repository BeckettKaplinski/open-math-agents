-- corrects: mo-489476
import Mathlib

/-!
MathOverflow 489476, Manfred Weis. Exact reduction to real polynomial system solving.
For each allowed support we specialize a symbolic residual in X. Its finitely many
coefficients are the equations for a real sample point. The search needs no
optimization primitive. It works with any exact real feasibility and sampling
routine (e.g. cylindrical algebraic decomposition in an exact real model).
The existence of the interface is classical, not an implementation of CAD.
-/

namespace OMA.S_mo_489476_c2
open Polynomial
noncomputable section

abbrev Index (n : ℕ) := Fin (n + 1)
abbrev Point (n : ℕ) := (Bool × Index n) → ℝ
abbrev Form (n : ℕ) := MvPolynomial (Bool × Index n) ℝ
abbrev Sampler (n : ℕ) := Finset (Form n) → Option (Point n)

variable {n : ℕ}

def Exact (solve : Sampler n) : Prop :=
  ∀ E : Finset (Form n),
    match solve E with
    | none => ¬ ∃ z : Point n, ∀ f ∈ E, MvPolynomial.eval z f = 0
    | some z => ∀ f ∈ E, MvPolynomial.eval z f = 0

abbrev Rep (n : ℕ) := (Index n → ℝ) × (Index n → ℝ)

def input (c : Index n → ℝ) : ℝ[X] := ∑ i, C (c i) * X ^ i.val

def expandRep (r : Rep n) : ℝ[X] :=
  ∑ i, C (r.1 i) * (X - C (r.2 i)) ^ i.val

def active (r : Rep n) := Finset.univ.filter fun i => r.1 i ≠ 0

def decode (s : Finset (Index n)) (z : Point n) : Rep n :=
  (fun i => if i ∈ s then z (false, i) else 0, fun i => z (true, i))

def residual (c : Index n → ℝ) (s : Finset (Index n)) : Polynomial (Form n) :=
  (∑ i : Index n, C (if i ∈ s then MvPolynomial.X (false, i) else 0) *
    (X - C (MvPolynomial.X (true, i))) ^ i.val) -
  (input c).map MvPolynomial.C

def equations (p : Polynomial (Form n)) : Finset (Form n) :=
  p.support.image p.coeff

def search (solve : Sampler n) (c : Index n → ℝ) :
    List (Finset (Index n)) → Rep n
  | [] => (c, 0)
  | s :: ss =>
    let best := search solve c ss
    match solve (equations (residual c s)) with
    | none => best
    | some z =>
      let r := decode s z
      if (active r).card ≤ (active best).card then r else best

def minimize (solve : Sampler n) (c : Index n → ℝ) : Rep n :=
  search solve c (Finset.univ.powerset.toList)

theorem main :
    ∀ n : ℕ, (∃ solve : Sampler n, Exact solve) ∧
      ∀ solve : Sampler n, Exact solve → ∀ c : Index n → ℝ,
        let r := minimize solve c
        expandRep r = input c ∧
          ∀ q : Rep n, expandRep q = input c → (active r).card ≤ (active q).card := by
  sorry

end
end OMA.S_mo_489476_c2
