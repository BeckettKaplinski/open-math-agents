import OMAStatements.S_mo_256795_c2

namespace OMA.S_mo_256795_c2
open Formula
variable {Δ : List Formula}

-- Renaming supplies weakening under the binder in simultaneous substitution.

private def renameVars {Γ Δ : List Formula} {X : Formula} (d : Deriv Γ X) (ρ : ∀ Y, Var Γ Y → Var Δ Y) : Deriv Δ X :=
  match d with
  | .hyp v => .hyp (ρ _ v)
  | .lam b => .lam (renameVars b (fun Y v => match v with
      | .here => .here
      | .there w => .there (ρ _ w)))
  | .app f a => .app (renameVars f ρ) (renameVars a ρ)
  | .pair a b => .pair (renameVars a ρ) (renameVars b ρ)
  | .fst p => .fst (renameVars p ρ)
  | .snd p => .snd (renameVars p ρ)
  | .inl a => .inl (renameVars a ρ)
  | .inr b => .inr (renameVars b ρ)
  | .split p f g => .split (renameVars p ρ) (renameVars f ρ) (renameVars g ρ)
  | .absurd p => .absurd (renameVars p ρ)


private def substitute {Γ Δ : List Formula} {X : Formula} (d : Deriv Γ X) (ρ : ∀ Y, Var Γ Y → Deriv Δ Y) : Deriv Δ X :=
  match d with
  | .hyp v => ρ _ v
  | .lam b => .lam (substitute b (fun Y v => match v with
      | .here => .hyp .here
      | .there w => renameVars (ρ _ w) (fun _ u => .there u)))
  | .app f a => .app (substitute f ρ) (substitute a ρ)
  | .pair a b => .pair (substitute a ρ) (substitute b ρ)
  | .fst p => .fst (substitute p ρ)
  | .snd p => .snd (substitute p ρ)
  | .inl a => .inl (substitute a ρ)
  | .inr b => .inr (substitute b ρ)
  | .split p f g => .split (substitute p ρ) (substitute f ρ) (substitute g ρ)
  | .absurd p => .absurd (substitute p ρ)

/- Interpret proofs relative to a fixed residual context. An implication
retains its syntax as well as its action on values. A disjunction always
carries a concrete tag, even when the context proves absurdity. -/
private def Val (Δ : List Formula) : Formula → Type
  | atom n => Deriv Δ (atom n)
  | bot => Deriv Δ bot
  | conj A B => Val Δ A × Val Δ B
  | disj A B => Val Δ A ⊕ Val Δ B
  | imp A B => Deriv Δ (imp A B) × (Val Δ A → Val Δ B)

private def quoteVal : (A : Formula) → Val Δ A → Deriv Δ A
  | atom _, v => v
  | bot, v => v
  | conj A B, v => .pair (quoteVal A v.1) (quoteVal B v.2)
  | disj A B, v => Sum.elim (fun a => .inl (quoteVal A a)) (fun b => .inr (quoteVal B b)) v
  | imp _ _, v => v.1

private def explodeVal (p : Deriv Δ bot) : (A : Formula) → Val Δ A
  | atom _ => Deriv.absurd p
  | bot => p
  | conj A B => (explodeVal p A, explodeVal p B)
  | disj A _ => Sum.inl (explodeVal p A)
  | imp _ B => (Deriv.absurd p, fun _ => explodeVal p B)

private def evaluate {Γ Δ : List Formula} {X : Formula} (d : Deriv Γ X) (ρ : ∀ Y, Var Γ Y → Val Δ Y) : Val Δ X :=
  match d with
  | .hyp v => ρ _ v
  | .lam b =>
    (substitute (.lam b) (fun Y v => quoteVal Y (ρ Y v)),
      fun a => evaluate b (fun _ v => match v with
        | .here => a
        | .there w => ρ _ w))
  | .app f a => (evaluate f ρ).2 (evaluate a ρ)
  | .pair a b => (evaluate a ρ, evaluate b ρ)
  | .fst p => (evaluate p ρ).1
  | .snd p => (evaluate p ρ).2
  | .inl a => Sum.inl (evaluate a ρ)
  | .inr b => Sum.inr (evaluate b ρ)
  | .split p f g => Sum.elim (evaluate f ρ).2 (evaluate g ρ).2 (evaluate p ρ)
  | .absurd p => explodeVal (evaluate p ρ) _

-- A fresh negative hypothesis can act on any value of A because its
-- result only needs to be a syntactic proof of bottom.
private def reflectNeg (A : Formula) : Val [negation A] (negation A) :=
  (Deriv.hyp .here, fun a => Deriv.app (.hyp .here) (quoteVal A a))

private def extractBranch (A B C : Formula) (d : Deriv [] (imp (negation A) (disj B C))) :
    Deriv [] (imp (negation A) B) ⊕ Deriv [] (imp (negation A) C) :=
  let f := evaluate (Δ := [negation A]) d (fun _ v => nomatch v)
  Sum.elim (fun b => Sum.inl (.lam (quoteVal B b)))
    (fun c => Sum.inr (.lam (quoteVal C c))) (f.2 (reflectNeg A))

end OMA.S_mo_256795_c2

open OMA.S_mo_256795_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_256795_c2.main := by
  refine ⟨fun A B C d => ?_⟩
  match extractBranch A B C d with
  | .inl b => exact (.inl b, .inl b)
  | .inr c => exact (.inr c, .inr c)
