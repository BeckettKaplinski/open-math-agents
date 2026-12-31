-- corrects: mo-162066
import Mathlib

/-!
# Structure and dimension of the matrix solution variety P = AB, Q = BA

MathOverflow 162066 considers p >= q, complex matrices P in M_p(C) and
Q in M_q(C) satisfying Thompson's conditions for the existence of rectangular
matrices A in M_{p,q}(C) and B in M_{q,p}(C) with P = AB and Q = BA, and asks
how to describe all solutions (A, B) and determine the dimension of the
solution variety V_{P,Q} = {(A, B) | AB = P, BA = Q}, noting the generic case
dim = q, the diagonalizable case p = 4, q = 3 with spec(P) = (a, b, b, 0) and
spec(Q) = (a, b, b) giving dim = 5, and non-diagonalizable cases.

The earlier statement mo-162066 (by @Genbox with Codex) stated only the
elementary necessary condition tr P = tr Q, without parametrizing V_{P,Q},
giving the solvability equivalence or explicit construction, or computing
the dimension in the generic, repeated-eigenvalue, Jordan, or singular cases.

This corrected edition states all seven parts together:
1. Exact parametrization when Q is invertible: given any base solution (A0, B0),
   A0 is injective, B0 is surjective, the map g |-> (A0 g, g^{-1} B0) is a
   homeomorphism from the centralizer unit group C_GL(Q) onto V_{P,Q} with
   explicit inverse (A, B) |-> B0 A Q^{-1}, and C_GL(Q) is open and dense in
   the linear centralizer subspace cent(Q) = {g | gQ = Qg}.
2. Exact solvability characterization and explicit construction when Q is
   invertible: (A, B) exists iff q <= p and P is similar to Q oplus 0_{p-q}.
3. Exact centralizer dimension formula for arbitrary (possibly non-diagonalizable)
   Jordan block matrices: finrank C (cent(jordanMat alpha sz)) equals
   sum_{a, c : alpha a = alpha c} min(sz a, sz c), plus similarity invariance
   of finrank C (cent Q).
4. Generic case: when q <= p, Q is similar to diagonal mu with injective
   nowhere-zero mu, and P is similar to padZero hqp Q, V_{P,Q} is nonempty,
   homeomorphic to (Fin q -> C^x), and finrank C (cent Q) = q.
5. Asker's p = 4, q = 3 example: for distinct nonzero alpha, beta in C, with
   Q = diag(alpha, beta, beta) and P = diag(alpha, beta, beta, 0), V_{P,Q} is
   nonempty, homeomorphic to C_GL(Q), and finrank C (cent Q) = 5.
6. Singular/nilpotent structure: Fitting block-diagonal splitting
   V_{P1 oplus P0, Q1 oplus Q0} ~ V_{P1, Q1} x V_{P0, Q0} for invertible
   P1, Q1 and nilpotent P0, Q0; and for the zero block P0 = 0, Q0 = 0 of sizes
   (m0 + d) x m0, every rank-r matrix A has a linear fiber
   {B | AB = 0, BA = 0} of exact dimension (m0 + d - r)(m0 - r), with
   constant rank-stratum sum r(2m0 + d - r) + (m0 + d - r)(m0 - r) = m0(m0 + d),
   and two coordinate subspaces {(A, 0)}, {(0, B)} of dimension m0(m0 + d).
7. The parent mo-162066 trace identity verbatim.

Not covered: Thompson's full nilpotent Jordan-partition interlacing criterion
and the general dimension formula for V_{P0, Q0} when P0 and Q0 are arbitrary
nonzero nilpotent matrices.

Source: https://mathoverflow.net/questions/162066 (question body; 0 answers,
0 comments)
Parent formalization: mo-162066 by @Genbox (Codex).
Credit: @yhay81
-/

open Matrix

namespace OMA.S_mo_162066_c2

def solVariety {p q : ℕ} (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ) :
    Set (Matrix (Fin p) (Fin q) ℂ × Matrix (Fin q) (Fin p) ℂ) :=
  {AB | P = AB.1 * AB.2 ∧ Q = AB.2 * AB.1}

def centSubmodule {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℂ) :
    Submodule ℂ (Matrix (Fin q) (Fin q) ℂ) where
  carrier := {g | g * Q = Q * g}
  add_mem' {a b} ha hb := by
    change (a + b) * Q = Q * (a + b)
    rw [Matrix.add_mul, Matrix.mul_add, ha, hb]
  zero_mem' := by change 0 * Q = Q * 0; rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c {g} hg := by
    change (c • g) * Q = Q * (c • g)
    rw [Matrix.smul_mul, Matrix.mul_smul, hg]

def centUnits {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℂ) : Set (Matrix (Fin q) (Fin q) ℂ) :=
  {g | IsUnit g.det ∧ g * Q = Q * g}

def padZero {p q : ℕ} (hqp : q ≤ p) (Q : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  let e : Fin q ⊕ Fin (p - q) ≃ Fin p :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hqp))
  (Matrix.fromBlocks Q 0 0 0).reindex e e

abbrev jordanIdx {b : ℕ} (sz : Fin b → ℕ) := Σ a : Fin b, Fin (sz a)

def jordanMat {b : ℕ} (α : Fin b → ℂ) (sz : Fin b → ℕ) :
    Matrix (jordanIdx sz) (jordanIdx sz) ℂ :=
  fun x y =>
    if x.1 = y.1 then
      if x.2.val = y.2.val then α x.1
      else if x.2.val + 1 = y.2.val then 1
      else 0
    else 0

def jordanCentSubmodule {b : ℕ} (α : Fin b → ℂ) (sz : Fin b → ℕ) :
    Submodule ℂ (Matrix (jordanIdx sz) (jordanIdx sz) ℂ) where
  carrier := {g | g * jordanMat α sz = jordanMat α sz * g}
  add_mem' {a b} ha hb := by
    change (a + b) * jordanMat α sz = jordanMat α sz * (a + b)
    rw [Matrix.add_mul, Matrix.mul_add, ha, hb]
  zero_mem' := by
    change 0 * jordanMat α sz = jordanMat α sz * 0
    rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c {g} hg := by
    change (c • g) * jordanMat α sz = jordanMat α sz * (c • g)
    rw [Matrix.smul_mul, Matrix.mul_smul, hg]

def zeroFiber {m0 d : ℕ} (A : Matrix (Fin (m0 + d)) (Fin m0) ℂ) :
    Submodule ℂ (Matrix (Fin m0) (Fin (m0 + d)) ℂ) where
  carrier := {B | A * B = 0 ∧ B * A = 0}
  add_mem' {B1 B2} h1 h2 :=
    ⟨by rw [Matrix.mul_add, h1.1, h2.1, add_zero], by rw [Matrix.add_mul, h1.2, h2.2, add_zero]⟩
  zero_mem' := ⟨Matrix.mul_zero A, Matrix.zero_mul A⟩
  smul_mem' c {B} h :=
    ⟨by rw [Matrix.mul_smul, h.1, smul_zero], by rw [Matrix.smul_mul, h.2, smul_zero]⟩

theorem main :
    (∀ (p q : ℕ) (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ)
        (A0 : Matrix (Fin p) (Fin q) ℂ) (B0 : Matrix (Fin q) (Fin p) ℂ),
        IsUnit Q.det → (A0, B0) ∈ solVariety P Q →
        Function.Injective A0.mulVec ∧ Function.Surjective B0.mulVec ∧
        (∃ e : centUnits Q ≃ₜ solVariety P Q,
          (∀ g : centUnits Q, (e g).1 = (A0 * g.1, g.1⁻¹ * B0)) ∧
          (∀ ab : solVariety P Q, (e.symm ab).1 = B0 * ab.1.1 * Q⁻¹)) ∧
        IsOpen {g : centSubmodule Q | IsUnit g.1.det} ∧
        Dense {g : centSubmodule Q | IsUnit g.1.det}) ∧
    (∀ (p q : ℕ) (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ),
        IsUnit Q.det →
        ((solVariety P Q).Nonempty ↔
          ∃ (hqp : q ≤ p) (S : Matrix (Fin p) (Fin p) ℂ),
            IsUnit S.det ∧ P = S * padZero hqp Q * S⁻¹)) ∧
    ((∀ (b : ℕ) (α : Fin b → ℂ) (sz : Fin b → ℕ),
        Module.finrank ℂ (jordanCentSubmodule α sz) =
          ∑ a : Fin b, ∑ c : Fin b, if α a = α c then min (sz a) (sz c) else 0) ∧
      (∀ (q : ℕ) (Q Q' T : Matrix (Fin q) (Fin q) ℂ),
        IsUnit T.det → Q = T * Q' * T⁻¹ →
        Module.finrank ℂ (centSubmodule Q) = Module.finrank ℂ (centSubmodule Q'))) ∧
    (∀ (p q : ℕ) (hqp : q ≤ p) (μ : Fin q → ℂ)
        (P : Matrix (Fin p) (Fin p) ℂ) (Q T : Matrix (Fin q) (Fin q) ℂ)
        (S : Matrix (Fin p) (Fin p) ℂ),
        Function.Injective μ → (∀ i : Fin q, μ i ≠ 0) →
        IsUnit T.det → Q = T * Matrix.diagonal μ * T⁻¹ →
        IsUnit S.det → P = S * padZero hqp Q * S⁻¹ →
        (solVariety P Q).Nonempty ∧
        Nonempty (solVariety P Q ≃ₜ (Fin q → ℂˣ)) ∧
        Module.finrank ℂ (centSubmodule Q) = q) ∧
    (∀ (α β : ℂ), α ≠ 0 → β ≠ 0 → α ≠ β →
        let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![α, β, β, 0]
        let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![α, β, β]
        (solVariety P Q).Nonempty ∧
        Nonempty (solVariety P Q ≃ₜ centUnits Q) ∧
        Module.finrank ℂ (centSubmodule Q) = 5) ∧
    ((∀ (p1 q1 p0 q0 : ℕ)
        (P1 : Matrix (Fin p1) (Fin p1) ℂ) (Q1 : Matrix (Fin q1) (Fin q1) ℂ)
        (P0 : Matrix (Fin p0) (Fin p0) ℂ) (Q0 : Matrix (Fin q0) (Fin q0) ℂ),
        IsUnit P1.det → IsUnit Q1.det → IsNilpotent P0 → IsNilpotent Q0 →
        ∃ f : (solVariety P1 Q1 × solVariety P0 Q0) ≃
          {AB : Matrix (Fin p1 ⊕ Fin p0) (Fin q1 ⊕ Fin q0) ℂ ×
                Matrix (Fin q1 ⊕ Fin q0) (Fin p1 ⊕ Fin p0) ℂ |
            Matrix.fromBlocks P1 0 0 P0 = AB.1 * AB.2 ∧
            Matrix.fromBlocks Q1 0 0 Q0 = AB.2 * AB.1},
          ∀ x, (f x).1 = (Matrix.fromBlocks x.1.1.1 0 0 x.2.1.1,
                          Matrix.fromBlocks x.1.1.2 0 0 x.2.1.2)) ∧
      (∀ (m0 d : ℕ),
        (∀ (A : Matrix (Fin (m0 + d)) (Fin m0) ℂ),
          let r := Module.finrank ℂ (LinearMap.range A.mulVecLin)
          Module.finrank ℂ (zeroFiber A) = (m0 + d - r) * (m0 - r) ∧
          r * (2 * m0 + d - r) + (m0 + d - r) * (m0 - r) = m0 * (m0 + d)) ∧
        (∃ (L1 L2 : Submodule ℂ (Matrix (Fin (m0 + d)) (Fin m0) ℂ × Matrix (Fin m0) (Fin (m0 + d)) ℂ)),
          (∀ x ∈ L1, x ∈ solVariety 0 0) ∧ (∀ x ∈ L2, x ∈ solVariety 0 0) ∧
          Module.finrank ℂ L1 = m0 * (m0 + d) ∧ Module.finrank ℂ L2 = m0 * (m0 + d)))) ∧
    (∀ (p q : ℕ) (P : Matrix (Fin p) (Fin p) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ),
        (∃ (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin p) ℂ),
          P = A * B ∧ Q = B * A) → Matrix.trace P = Matrix.trace Q) := by
  sorry

end OMA.S_mo_162066_c2
