-- corrects: mo-209080
import Mathlib

namespace OMA.S_mo_209080_c2

noncomputable section

abbrev PathR (n : ℕ) := Fin (n+1) → ℝ
def rest {n : ℕ} (x : PathR (n+1)) : PathR n := fun i => x i.succ

/-- One coordinate, including all residuals and all internal edges. -/
def cost : {n : ℕ} → PathR n → PathR n → ℝ
  | 0, z, x => (x 0 - z 0)^2
  | _+1, z, x => (x 0 - z 0)^2 + (x 0 - rest x 0)^2 + cost (rest z) (rest x)

/-- Eliminate the first variable with incoming penalty w (x₀ - y)². -/
def smooth : {n : ℕ} → PathR n → ℝ → ℝ → ℝ
  | 0, z, w, y => w / (1+w) * (z 0-y)^2
  | _+1, z, w, y => w / (1+w) * (z 0-y)^2 +
      smooth (rest z) ((1+w)/(2+w)) ((z 0+w*y)/(1+w))

/-- Suffix DP for signed correlation. The state fixes the initial sign s
and allows at most k changes. Tabulate each suffix for s = ±1 and k = 0,…,n.
Store the maximizing branch for backtracking. -/
def corr : {n : ℕ} → PathR n → ℕ → ℝ → ℝ
  | 0, z, _, s => s * z 0
  | _+1, z, 0, s => s * z 0 + corr (rest z) 0 s
  | _+1, z, k+1, s => s * z 0 +
      max (corr (rest z) (k+1) s) (corr (rest z) k (-s))

def peak {n : ℕ} (z : PathR n) (k : ℕ) := max (corr z k 1) (corr z k (-1))

def trial {n : ℕ} (z : PathR n) (k : ℕ) : ℝ :=
  cost z 0 - (peak z k)^2 / ((n:ℝ)+1+4*k)

def constrained {n : ℕ} (z : PathR n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n+1) => trial z k.val)

/-- Coordinates 0,1 and 3,4 are the two Boolean-indexed pairs.
The remaining coordinates are 2 and 5 onwards. Samples are columns. -/
abbrev Coord (d : ℕ) := (Bool × Bool) ⊕ Fin (d+1)
abbrev Data (n d : ℕ) := Matrix (Coord d) (Fin (n+1)) ℝ

variable {n d : ℕ}

def gap (X : Data n d) (b : Bool) : PathR n :=
  X (.inl (b,false)) - X (.inl (b,true))

def total (X : Data n d) (b : Bool) : PathR n :=
  X (.inl (b,false)) + X (.inl (b,true))

def feasible (X : Data n d) : Prop :=
  ∀ b i j, gap X b i ^ 2 = gap X b j ^ 2

/-- u is the free final neighbor in the last summand of the source. -/
def objective (Z X : Data n d) (u : Coord d → ℝ) : ℝ :=
  ∑ a, (cost (Z a) (X a) + (X a (Fin.last n) - u a)^2)

def optimum (Z : Data n d) : ℝ :=
  (∑ b : Bool, (smooth (total Z b) 0 0 + constrained (gap Z b))/2) +
  ∑ j : Fin (d+1), smooth (Z (.inr j)) 0 0

/-- Exact minimum and attainment for full-rank data. With tabulation the
two difference paths need O((n+1)²) states altogether, the other paths
O((d+3)(n+1)) eliminations. Recover differences by scaling the winning signs
by peak/(n+1+4k), and back-substitute in the scalar eliminations. -/
theorem main :
    ∀ (n d : ℕ) (Z : Data n d), Z.rank = min (d+5) (n+1) →
      (∃ X u, feasible X ∧ objective Z X u = optimum Z) ∧
      ∀ X u, feasible X → optimum Z ≤ objective Z X u := by
  sorry

end
end OMA.S_mo_209080_c2
