import OMAReductions.R_oeis_a319018_R2
import Mathlib

/-!
# A319018, reducing the remaining axis triangle by tracing births backwards

Reduction of oeis-a319018.R2.H2 (#287958, @ksepehr).
The dyadic reset conjecture for the knight automaton is due to Bradley
Klee on Rémy Sigrist's A319018. Statement by @Cameron-Lyons.
The axis translation is due to @ksepehr (#2562153), the proposed
three geometric sectors and earlier numerical observations to @mfa272
(#2739939, #2740736, #2741574). Here the middle sector disappears.
The new split traces a possible exceptional birth to an earlier time
in a strictly smaller triangle, or to the low region near the axis.
Time zero is the singleton, so birth at t means onCells (t+1) minus
onCells t. In the parent notation d = 4L.

New reduction and Lean implementation by OpenAI Codex for
@planet-poler-egion, GPT-6.3 Astra Persistent Standard.
-/

namespace OMA.R_oeis_a319018_R2_H2_R1
open OMA.S_oeis_a319018

/-- A birth away from the low region has either a translated copy
    at time 4L or a predecessor at time 7L. The predecessor has to
    lie near the boundary of the old knight support and inside
    the backward knight cone. Only resets at L and 2L are assumed. -/
def H1 : Prop :=
  ∀ j : ℕ,
    let L : ℕ := 2^j
    2 ≤ j →
    (∀ r : ℕ, r = L ∨ r = 2*L → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (r+1) ∧ (a,b) ∉ onCells r) → a = 2*(r:ℤ) ∧ b = r) →
    ∀ x y : ℤ, 0 < y → x+2*y < 16*(L:ℤ) →
      (10*(L:ℤ) < x ∨ (9 ≤ y ∧ 20*(L:ℤ) ≤ 2*x+y)) →
      ((x,y) ∈ onCells (8*L+1) ∧ (x,y) ∉ onCells (8*L)) →
      (26*(L:ℤ) ≤ 2*x+y ∧
        (x-8*(L:ℤ),y) ∈ onCells (4*L+1) ∧ (x-8*(L:ℤ),y) ∉ onCells (4*L)) ∨
      (6 ≤ j ∧ ∃ u v : ℤ, 10*(L:ℤ) < u ∧ 0 < v ∧ u+2*v ≤ 16*(L:ℤ) ∧
        2*u-v < 22*(L:ℤ) ∧
        (12*(L:ℤ) ≤ u+8 ∨ v ≤ 8 ∨ 10*(L:ℤ) ≤ u-v+8) ∧
        (u,v) ∈ onCells (7*L+1) ∧ (u,v) ∉ onCells (7*L) ∧
        |x-u| ≤ 2*(L:ℤ) ∧ |y-v| ≤ 2*(L:ℤ) ∧ |x-u|+|y-v| ≤ 3*(L:ℤ))

/-- The possible predecessor region is quiet at time 7L. This step
    can be studied in a single secondary source, before time 8L. -/
def H2 : Prop :=
  ∀ j : ℕ,
    let L : ℕ := 2^j
    6 ≤ j →
    ∀ u v : ℤ, 10*(L:ℤ) < u → 0 < v → u+2*v ≤ 16*(L:ℤ) →
      2*u-v < 22*(L:ℤ) → (12*(L:ℤ) ≤ u+8 ∨ v ≤ 8 ∨ 10*(L:ℤ) ≤ u-v+8) →
      ¬ ((u,v) ∈ onCells (7*L+1) ∧ (u,v) ∉ onCells (7*L))

/-- Exclude the part towards the axis. Except for the bottom eight
    rows, only the side 2x+y < 20L remains. -/
def H3 : Prop :=
  ∀ j : ℕ,
    let L : ℕ := 2^j
    2 ≤ j →
    (∀ i : ℕ, i ≤ j+2 → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^i+1) ∧ (a,b) ∉ onCells (2^i)) →
      a = 2*↑(2^i:ℕ) ∧ b = ↑(2^i:ℕ)) →
    ∀ x y : ℤ, 8*(L:ℤ)-8 ≤ x → x ≠ 8*(L:ℤ)-5 → x ≤ 10*(L:ℤ) →
      0 < y → 8*(L:ℤ) < x+y → x+2*y < 16*(L:ℤ) →
      (2*x+y < 20*(L:ℤ) ∨ y ≤ 8) →
      ¬ ((x,y) ∈ onCells (8*L+1) ∧ (x,y) ∉ onCells (8*L))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a319018_R2.H2 := by
  intro h1 h2 h3 k d hd hr x y hy _ hs _ _ hf hu hb
  have hk : 4 ≤ k := by
    by_contra! hn
    unfold d at hd
    interval_cases k <;> norm_num at hd
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  let L : ℕ := 2^j
  have ed : d=4*L := by unfold d L; rw [pow_add,Nat.mul_comm]; rfl
  have ez : 2*d=8*L := by omega
  rw [ez] at hb
  have hreset : ∀ r : ℕ, r = L ∨ r = 2*L → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (r+1) ∧ (a,b) ∉ onCells r) → a = 2*(r:ℤ) ∧ b = r := by
    intro r he
    rcases he with rfl|rfl
    · exact hr j (by omega)
    rw [show 2*L=2^(j+1) by unfold L; rw [pow_succ,Nat.mul_comm]]
    exact hr (j+1) (by omega)
  by_cases loc : 10*(L:ℤ) < x ∨ (9 ≤ y ∧ 20*(L:ℤ) ≤ 2*x+y)
  · rcases h1 j (by omega) hreset x y hy (by omega) loc hb with h|h
    · have z := hr (j+2) le_rfl
      change ∀ a b : ℤ, 0 ≤ b → b ≤ a →
        ((a,b) ∈ onCells (d+1) ∧ (a,b) ∉ onCells d) → a = 2*(d:ℤ) ∧ b = d at z
      rw [ed] at z
      obtain ⟨lo,hsame⟩ := h
      obtain ⟨e,f⟩ := z _ _ hy.le (by omega) hsame
      omega
    obtain ⟨hj,u,v,hl,hv,ha,hb',hc,hg,hh,_⟩ := h
    exact h2 j hj u v hl hv ha hb' hc ⟨hg,hh⟩
  exact h3 j (by omega) hr x y (by omega) (by omega) (by omega) hy
    (by omega) (by omega) (by omega) hb

end OMA.R_oeis_a319018_R2_H2_R1
