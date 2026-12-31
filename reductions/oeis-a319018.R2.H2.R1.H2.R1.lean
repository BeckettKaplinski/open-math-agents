import OMAReductions.R_oeis_a319018_R2_H2_R1
import Mathlib

/-!
# A319018. A driven cone independent of the scale

A reduction of oeis-a319018.R2.H2.R1.H2 (#422545). The original
sequence is by Rémy Sigrist, conjecture by Bradley Klee, statement by
@Cameron-Lyons, R2 by @ksepehr. See also the numerical sector work by
@mfa272. New reduction by OpenAI Codex for @planet-poler-egion,
GPT-6.3 Astra Persistent Standard.

W is empty at time zero. A birth bit B and persistent contact bit H
evolve in W. Outside W, prescribe just the B inputs below. In particular
no large prior contact mask, reset hypothesis, or copy of the original
onCells trajectory occurs in the autonomous extinction step.
-/

namespace OMA.R_oeis_a319018_R2_H2_R1_H2_R1
open OMA.S_oeis_a319018

/-- Construct the orbit and identify the entire candidate birth set
    at 7L on the original board with the interior births at L.
    Both directions are included so the new test is exact. -/
def H1 : Prop :=
  let W : ℤ × ℤ → Bool := fun p =>
    decide (-1 ≤ p.1+p.2 ∧ p.1+p.2 ≠ 0 ∧ 2*p.1+p.2 < 0)
  let input : ℕ → ℤ × ℤ → Bool := fun t p =>
    decide (p = (-(t:ℤ),2*(t:ℤ)) ∨
      t%2 = 1 ∧ p = (2-(t:ℤ),2*(t:ℤ)) ∨
      (t = 4 ∨ t = 5) ∧ p = (2-(t:ℤ),2*(t:ℤ)-2) ∨ t = 5 ∧ p = (-2,7))
  let moves : List (ℤ × ℤ) :=
    [(2,1),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)]
  let follows := fun (B H : ℕ → ℤ × ℤ → Bool) =>
    (∀ p, B 0 p = input 0 p ∧ H 0 p = false) ∧
    ∀ t : ℕ, ∀ p,
      B (t+1) p = (if W p then
        (!H t p && decide ((moves.filter (fun d => B t (p+d))).length = 1))
        else input (t+1) p) ∧
      H (t+1) p = (if W p then H t p || moves.any (fun d => B t (p+d)) else false)
  ∃ B H, follows B H ∧
    ∀ j : ℕ, 6 ≤ j → ∀ u v : ℤ,
      let L : ℕ := 2^j
      let p : ℤ × ℤ := (u-12*(L:ℤ),2*(L:ℤ)-v)
      (10*(L:ℤ) < u ∧ 0 < v ∧ u+2*v ≤ 16*(L:ℤ) ∧ 2*u-v < 22*(L:ℤ) ∧
        (12*(L:ℤ) ≤ u+8 ∨ v ≤ 8 ∨ 10*(L:ℤ) ≤ u-v+8) ∧
        (u,v) ∈ onCells (7*L+1) ∧ (u,v) ∉ onCells (7*L)) ↔
      W p = true ∧ B L p = true

/-- The remaining problem on a single, initially empty cone. -/
def H2 : Prop :=
  let W : ℤ × ℤ → Bool := fun p =>
    decide (-1 ≤ p.1+p.2 ∧ p.1+p.2 ≠ 0 ∧ 2*p.1+p.2 < 0)
  let input : ℕ → ℤ × ℤ → Bool := fun t p =>
    decide (p = (-(t:ℤ),2*(t:ℤ)) ∨
      t%2 = 1 ∧ p = (2-(t:ℤ),2*(t:ℤ)) ∨
      (t = 4 ∨ t = 5) ∧ p = (2-(t:ℤ),2*(t:ℤ)-2) ∨ t = 5 ∧ p = (-2,7))
  let moves : List (ℤ × ℤ) :=
    [(2,1),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)]
  let follows := fun (B H : ℕ → ℤ × ℤ → Bool) =>
    (∀ p, B 0 p = input 0 p ∧ H 0 p = false) ∧
    ∀ t : ℕ, ∀ p,
      B (t+1) p = (if W p then
        (!H t p && decide ((moves.filter (fun d => B t (p+d))).length = 1))
        else input (t+1) p) ∧
      H (t+1) p = (if W p then H t p || moves.any (fun d => B t (p+d)) else false)
  ∀ B H, follows B H → ∀ j : ℕ, 6 ≤ j → ∀ p, W p = true → B (2^j) p = false

theorem main : H1 → H2 → OMA.R_oeis_a319018_R2_H2_R1.H2 := by
  intro e f j L hj u v hu hv hh hi hk hb
  obtain ⟨B,H,hr,hm⟩ := e
  obtain ⟨hw,y⟩ := (hm j hj u v).mp ⟨hu,hv,hh,hi,hk,hb⟩
  exact Bool.false_ne_true ((f B H hr j hj _ hw).symm.trans y)

end OMA.R_oeis_a319018_R2_H2_R1_H2_R1
