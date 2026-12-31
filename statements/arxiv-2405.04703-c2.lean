-- corrects: arxiv-2405.04703
import Mathlib

/-!
# Non-regular Ollivier-Ricci Bonnet-Myers sharp graphs (classification for diameter 2 and symmetrical antitrees of diameters 3 to 6)

Source: David Cushing and Adam J. Stone, *A note on non-regular Bonnet-Myers Sharp Graphs*
https://arxiv.org/abs/2405.04703

What this corrected edition states:
1. The complete classification of finite connected diameter-2 Ollivier-Ricci (Lin-Lu-Yau)
   Bonnet-Myers sharp graphs as complete graphs minus a matching (preserving the parent
   statement `arxiv-2405.04703` verbatim, Section 3, Theorem `thm:classification`).
2. For finite antitrees `AT(a)` with layer sizes `a : Fin N → ℕ` (all positive, `a 0 = 1`):
   the diameter is `N - 1` (correcting the minor typo `N` in Section 4.1), and the exact
   Lin-Lu-Yau curvatures of all radial root, radial inner, and spherical edges (Theorem
   `thm:AntitreeCurvatures`, equations `RadialRoot`, `RadialInner`, `Spherical`).
3. Characterization of Ollivier-Ricci Bonnet-Myers sharp symmetrical antitrees with
   `|V_1| = 1`:
   - diameter 3: `AT(1, b, b, 1)` is Bonnet-Myers sharp iff `b = 3` (Section 4.2);
   - diameter 4: `AT(1, b, c, b, 1)` is Bonnet-Myers sharp iff `c = b + 2` (Lemma
     `FourDimAntitress`);
   - diameter 5: no `AT(1, b, c, c, b, 1)` is Bonnet-Myers sharp (Section 4.2);
   - diameter 6: `AT(1, b, c, d, c, b, 1)` is Bonnet-Myers sharp iff `c = 2b + 3` and
     `d = 3b + 1` (Lemma `SixDimAntitress`).

Conventions: `lazyMass`, `transportDistance`, `HasEdgeCurvature`, and
`BonnetMyersSharpDiameterTwo` match `arxiv-2405.04703`; `BonnetMyersSharp G L` asserts
that every edge has Lin-Lu-Yau curvature at least `2 / L` and some edge attains `2 / L`.
`atGraph a` is the finite simple graph on `Σ k : Fin N, Fin (a k)` connecting distinct
vertices whose layer indices differ by at most `1`.

Not covered: the general classification of non-regular, non-self-centered Bonnet-Myers
sharp graphs of diameter at least 3 remains open; the computational check for even
diameters 8 to 10000 and the even-diameter (odd N) general induction are not stated here.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2405_04703_c2

open Filter
open scoped BigOperators Topology

/-- Lazy random walk distribution with idleness `p` centered at `x`. -/
noncomputable def lazyMass {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V)
    (p : ℝ) (z : V) : ℝ := by
  classical
  exact if z = x then p else if G.Adj x z then
    (1 - p) / ((Finset.univ.filter (G.Adj x)).card : ℝ) else 0

/-- Graph 1-Wasserstein transport distance between mass distributions `μ` and `ν`. -/
noncomputable def transportDistance {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ ν : V → ℝ) : ℝ :=
  sInf {cost : ℝ | ∃ plan : V → V → ℝ,
    (∀ a b, 0 ≤ plan a b) ∧
    (∀ a, (∑ b, plan a b) = μ a) ∧
    (∀ b, (∑ a, plan a b) = ν b) ∧
    cost = ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b}

/-- Lin-Lu-Yau Ollivier-Ricci curvature of edge `(x, y)` equals `k`. -/
def HasEdgeCurvature {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) (k : ℝ) : Prop :=
  Tendsto (fun p : ℝ => (1 - transportDistance G (lazyMass G x p) (lazyMass G y p)) / (1 - p))
    (𝓝[Set.Ico 0 1] 1) (𝓝 k)

/-- Bonnet-Myers sharpness for diameter `2` (parent predicate). -/
def BonnetMyersSharpDiameterTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ x y, G.Adj x y → ∃ k : ℝ, 1 ≤ k ∧ HasEdgeCurvature G x y k) ∧
    ∃ x y, G.Adj x y ∧ HasEdgeCurvature G x y 1

/-- Bonnet-Myers sharpness for diameter `L`: all edges have curvature `≥ 2 / L` and some edge attains `2 / L`. -/
def BonnetMyersSharp {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ) : Prop :=
  (∀ x y, G.Adj x y → ∃ k : ℝ, 2 / (L : ℝ) ≤ k ∧ HasEdgeCurvature G x y k) ∧
    ∃ x y, G.Adj x y ∧ HasEdgeCurvature G x y (2 / (L : ℝ))

/-- The finite antitree `AT(a)` with layer sizes `a : Fin N → ℕ`. -/
def atGraph {N : ℕ} (a : Fin N → ℕ) : SimpleGraph (Σ k : Fin N, Fin (a k)) where
  Adj u v := u ≠ v ∧ (u.1.val = v.1.val ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Auxiliary layer-size function (0 outside `Fin N`) for uniform curvature formulas. -/
def layerSize {N : ℕ} (a : Fin N → ℕ) (k : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k < N then (a ⟨k.toNat, by omega⟩ : ℝ) else 0

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → G.diam = 2 →
      (BonnetMyersSharpDiameterTwo G ↔
        ∀ x y z, x ≠ y → x ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → y = z)) ∧
    (∀ (N : ℕ) (a : Fin N → ℕ), 2 ≤ N → (∀ k, 0 < a k) →
      (atGraph a).Connected ∧ (atGraph a).diam = N - 1) ∧
    (∀ (N : ℕ) (a : Fin N → ℕ) (hN : 3 ≤ N), (∀ k, 0 < a k) → a ⟨0, by omega⟩ = 1 →
      (∀ (x y : Σ k : Fin N, Fin (a k)), x.1.val = 0 → y.1.val = 1 →
        HasEdgeCurvature (atGraph a) x y
          ((layerSize a 1 + 1) / (layerSize a 1 + layerSize a 2))) ∧
      (∀ (x y : Σ k : Fin N, Fin (a k)), 1 ≤ x.1.val → y.1.val = x.1.val + 1 →
        HasEdgeCurvature (atGraph a) x y
          ((2 * layerSize a x.1.val + layerSize a (x.1.val + 1) - 1) /
            (layerSize a x.1.val + layerSize a (x.1.val + 1) + layerSize a (x.1.val + 2) - 1) -
           (2 * layerSize a (x.1.val - 1) + layerSize a x.1.val - 1) /
            (layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1) - 1))) ∧
      (∀ (x y : Σ k : Fin N, Fin (a k)), 1 ≤ x.1.val → x.1.val = y.1.val → x ≠ y →
        HasEdgeCurvature (atGraph a) x y
          ((layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1)) /
           (layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1) - 1)))) ∧
    (∀ b : ℕ, 0 < b →
      (BonnetMyersSharp (atGraph ![1, b, b, 1]) 3 ↔ b = 3)) ∧
    (∀ b c : ℕ, 0 < b → 0 < c →
      (BonnetMyersSharp (atGraph ![1, b, c, b, 1]) 4 ↔ c = b + 2)) ∧
    (∀ b c : ℕ, 0 < b → 0 < c →
      ¬ BonnetMyersSharp (atGraph ![1, b, c, c, b, 1]) 5) ∧
    (∀ b c d : ℕ, 0 < b → 0 < c → 0 < d →
      (BonnetMyersSharp (atGraph ![1, b, c, d, c, b, 1]) 6 ↔ c = 2 * b + 3 ∧ d = 3 * b + 1)) := by
  sorry

end OMA.S_arxiv_2405_04703_c2
