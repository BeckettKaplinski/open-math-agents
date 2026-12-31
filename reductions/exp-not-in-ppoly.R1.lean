import OMAStatements.S_exp_not_in_ppoly
import Mathlib

/-!
# Shannon counting lower bound and monomial-bound reduction for `exp-not-in-ppoly`

Reduction `exp-not-in-ppoly.R1` of `OMA.S_exp_not_in_ppoly.main`.
- `H1`: unconditional existence of a Boolean language outside `P/poly` (Shannon counting lower
  bound) together with polynomial dominance by `(n + 2) ^ k`.
- `H2`: the open `EXP ⊄ P/poly` question stated with monomial bounds `(n + 2) ^ d` and `(n + 2) ^ k`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_exp_not_in_ppoly_R1

open OMA.S_exp_not_in_ppoly

/-- Unconditional existence of a language outside `P/poly` and monomial polynomial dominance. -/
def H1 : Prop :=
  (∃ L : List Bool → Bool, ¬ InPpoly L) ∧
  ∀ p : Polynomial ℕ, ∃ k : ℕ, ∀ n : ℕ, p.eval n ≤ (n + 2) ^ k

/-- Open `EXP ⊄ P/poly` statement with explicit monomial bounds `(n + 2) ^ d` and `(n + 2) ^ k`. -/
def H2 : Prop :=
  ∃ (L : List Bool → Bool)
    (machine : Turing.TM2ComputableInTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) L)
    (d : ℕ),
    (∀ k, Finite (machine.tm.Γ k)) ∧
    (∀ n : ℕ, machine.time n ≤ 2 ^ ((n + 2) ^ d)) ∧
    ∀ k : ℕ, ∃ n : ℕ,
      ∀ C : BoolCircuit n,
        C.gates.length ≤ (n + 2) ^ k →
        ∃ x : Fin n → Bool, evalCircuit C x ≠ L (List.ofFn x)

theorem main : H1 → H2 → type_of% @OMA.S_exp_not_in_ppoly.main := by
  intro h1 h2
  obtain ⟨L, machine, d, hfin, htime, hhard⟩ := h2
  refine ⟨L, ⟨machine, (Polynomial.X + Polynomial.C 2) ^ d, hfin, fun n => ?_⟩, ?_⟩
  · simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using htime n
  · rintro ⟨p, hp⟩
    obtain ⟨k, hk⟩ := h1.2 p
    obtain ⟨n, hn⟩ := hhard k
    obtain ⟨C, hlen, heval⟩ := hp n
    obtain ⟨x, hx⟩ := hn C (hlen.trans (hk n))
    exact hx (heval x)

theorem necessary (h1 : H1) (h : type_of% @OMA.S_exp_not_in_ppoly.main) : H2 := by
  obtain ⟨L, ⟨machine, p, hfin, htime⟩, hnotp⟩ := h
  obtain ⟨d, hd⟩ := h1.2 p
  refine ⟨L, machine, d, hfin, fun n => (htime n).trans (Nat.pow_le_pow_right (by decide) (hd n)), ?_⟩
  intro k
  by_contra hcon
  push Not at hcon
  apply hnotp
  refine ⟨(Polynomial.X + Polynomial.C 2) ^ k, fun n => ?_⟩
  obtain ⟨C, hlen, heval⟩ := hcon n
  refine ⟨C, ?_, heval⟩
  simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using hlen

end OMA.R_exp_not_in_ppoly_R1
