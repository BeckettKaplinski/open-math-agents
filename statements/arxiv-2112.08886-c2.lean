-- corrects: arxiv-2112.08886
import Mathlib

/-! # Anisotropic smoothness / Bregman*-strong convexity duality and counterexample to Bregman duality

Source: https://arxiv.org/abs/2112.08886
Emanuel Laude, Andreas Themelis, and Panagiotis Patrinos,
*Dualities for non-Euclidean smoothness and strong convexity under the light of generalized conjugacy*.

This corrects `arxiv-2112.08886`, which formalized only Lemma 2.5 (the abstract Φ-biconjugation
criterion, a textbook tool) rather than the paper's answer to the open problem of Lu, Freund,
and Nesterov (SIAM J. Optim. 28 (2018), pp. 333-354) on conjugate dualities for non-Euclidean
smoothness and strong convexity, and the counterexample showing that Bregman smoothness and
strong convexity are not dual to each other in general.

Using the parent definitions `leftConj`, `rightConj`, `envelope`, and `leftConvex` verbatim,
what is stated here:
1. **Parent Lemma 2.5 verbatim** (`thm:Phicvx`): for a real-valued coupling `Φ` on nonempty sets
   `X, Y`, `f : X → EReal` is left `Φ`-convex iff `f = f^{ΦΦ}` iff `f = g^{Φ*}` for some `g`.
2. **Hiriart-Urruty style identity** (`thm:hiriart_urruty`, Section 4 lemma): for `h ∈ Γ₀(ℝⁿ)` and
   `g : ℝⁿ → ℝ` whose Fenchel conjugate never equals `⊤`,
   `⨆ y, h (x - y) - g (-y) = (h* - g*)*(x)`.
3. **Main anisotropic smoothness / Bregman*-strong convexity duality** (`thm:anisotropic_smoothness`):
   for every dimension `n : ℕ`, every super-coercive Legendre `C¹` reference function `φ : ℝⁿ → ℝ`
   with full-domain `C¹` conjugate `φ*` (`IsRefFun`), and every proper convex lsc `f ∈ Γ₀(ℝⁿ)`,
   the following are equivalent (with `Φ(x, y) = -φ(x - y)`):
   (a) `f` is anisotropically smooth relative to `φ` (`f ∈ C¹` and both `f`, `-f` satisfy the
       anisotropic weak convexity inequality);
   (b) `-f` is left `Φ`-convex;
   (c) `f*` is Bregman*-strongly convex (i.e. `f* - φ*` is convex);
   (d) `f = g □ φ` is the infimal convolution of some `g ∈ Γ₀(ℝⁿ)` with `φ`.
4. **Counterexample to naive Bregman duality** (`ex:counter_duality_bregman`): on `ℝ¹`,
   `φ(x) = |x|³/3` with `φ*(y) = 2|y|^{3/2}/3` satisfies `IsRefFun`, and `f(x) = φ(x) + x` is
   in `Γ₀(ℝ)`, Bregman-strongly convex, and Bregman-smooth, yet `f*` is neither Bregman*-strongly
   convex nor Bregman*-smooth.

Not stated: the dual theorem for anisotropic strong convexity vs Bregman*-smoothness (which adds
a saddle-point condition), condition (5) of `thm:anisotropic_smoothness` involving the limiting
subdifferential, and the 2D counterexamples to `Φ`-convexity implying anisotropic convexity.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2112_08886_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def leftConj {X Y : Type*} (Φ : X → Y → ℝ) (f : X → EReal) (y : Y) : EReal :=
  ⨆ x, (Φ x y : EReal) - f x

noncomputable def rightConj {X Y : Type*} (Φ : X → Y → ℝ) (g : Y → EReal) (x : X) : EReal :=
  ⨆ y, (Φ x y : EReal) - g y

noncomputable def envelope {X Y : Type*} (Φ : X → Y → ℝ) (S : Set (Y × ℝ)) (x : X) : EReal :=
  ⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)

def leftConvex {X Y : Type*} (Φ : X → Y → ℝ) (f : X → EReal) : Prop :=
  ∃ S : Set (Y × ℝ), f = envelope Φ S

def ProperEReal {n : ℕ} (f : Space n → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤)

/-- Convexity of an extended-real function via its real epigraph (avoids `0 * ⊤` ambiguities). -/
def ConvexEReal {n : ℕ} (f : Space n → EReal) : Prop :=
  ∀ (x y : Space n) (a b t : ℝ), 0 ≤ t → t ≤ 1 →
    f x ≤ (a : EReal) → f y ≤ (b : EReal) →
    f ((1 - t) • x + t • y) ≤ (((1 - t) * a + t * b : ℝ) : EReal)

def Gamma0 {n : ℕ} (f : Space n → EReal) : Prop :=
  ProperEReal f ∧ ConvexEReal f ∧ LowerSemicontinuous f

noncomputable def fenchelConj {n : ℕ} (f : Space n → EReal) (v : Space n) : EReal :=
  ⨆ x : Space n, ((inner ℝ x v : ℝ) : EReal) - f x

noncomputable def infConv {n : ℕ} (g : Space n → EReal) (φ : Space n → ℝ) (x : Space n) : EReal :=
  ⨅ y : Space n, g y + (φ (x - y) : EReal)

/-- Super-coercive `C¹` Legendre reference function on `ℝⁿ` with full-domain `C¹` conjugate. -/
def IsRefFun {n : ℕ} (φ φStar : Space n → ℝ) (gφ gφStar : Space n → Space n) : Prop :=
  ContDiff ℝ 1 φ ∧
  ContDiff ℝ 1 φStar ∧
  (∀ x, HasGradientAt φ (gφ x) x) ∧
  (∀ y, HasGradientAt φStar (gφStar y) y) ∧
  (∀ x, gφStar (gφ x) = x) ∧
  (∀ y, gφ (gφStar y) = y) ∧
  StrictConvexOn ℝ Set.univ φ ∧
  (∀ y, (φStar y : EReal) = fenchelConj (fun x => (φ x : EReal)) y) ∧
  Filter.Tendsto (fun x : Space n => φ x / ‖x‖) (Filter.cocompact (Space n)) Filter.atTop

def BregmanWeak {n : ℕ} (f : Space n → EReal) (φ : Space n → ℝ) : Prop :=
  ConvexEReal (fun x => f x + (φ x : EReal))

def BregmanStrong {n : ℕ} (f : Space n → EReal) (φ : Space n → ℝ) : Prop :=
  ConvexEReal (fun x => f x - (φ x : EReal))

def BregmanSmooth {n : ℕ} (f : Space n → EReal) (φ : Space n → ℝ) : Prop :=
  ProperEReal f ∧ ProperEReal (fun x => - f x) ∧ BregmanWeak f φ ∧ BregmanWeak (fun x => - f x) φ

def AnisoWeakReal {n : ℕ} (F φ : Space n → ℝ) (gφStar : Space n → Space n) : Prop :=
  ∀ x xb gxb : Space n, HasGradientAt F gxb xb →
    F xb - φ (x - xb + gφStar (-gxb)) + φ (gφStar (-gxb)) ≤ F x

def AnisoSmooth {n : ℕ} (f : Space n → EReal) (φ : Space n → ℝ)
    (gφStar : Space n → Space n) : Prop :=
  ∃ F : Space n → ℝ,
    (∀ x, f x = (F x : EReal)) ∧
    ContDiff ℝ 1 F ∧
    AnisoWeakReal F φ gφStar ∧
    AnisoWeakReal (fun x => - F x) φ gφStar

/-- Lemma 2.5 verbatim, Hiriart-Urruty identity, anisotropic smoothness / Bregman*-strong
convexity duality, and counterexample to naive Bregman duality for `φ(x) = |x|³ / 3`. -/
theorem main :
    (∀ {X Y : Type} [Nonempty X] [Nonempty Y] (Φ : X → Y → ℝ) (f : X → EReal),
      (leftConvex Φ f ↔ rightConj Φ (leftConj Φ f) = f) ∧
      (rightConj Φ (leftConj Φ f) = f ↔ ∃ g : Y → EReal, f = rightConj Φ g)) ∧
    (∀ (n : ℕ) (h : Space n → EReal) (g : Space n → ℝ),
      Gamma0 h →
      (∀ v, fenchelConj (fun u => (g u : EReal)) v ≠ ⊤) →
      ∀ x, (⨆ y : Space n, h (x - y) - (g (-y) : EReal)) =
        fenchelConj (fun v => fenchelConj h v - fenchelConj (fun u => (g u : EReal)) v) x) ∧
    (∀ (n : ℕ) (φ φStar : Space n → ℝ) (gφ gφStar : Space n → Space n),
      IsRefFun φ φStar gφ gφStar →
      ∀ f : Space n → EReal, Gamma0 f →
        let Φ : Space n → Space n → ℝ := fun x y => - φ (x - y)
        (AnisoSmooth f φ gφStar ↔ leftConvex Φ (fun x => - f x)) ∧
        (leftConvex Φ (fun x => - f x) ↔ BregmanStrong (fenchelConj f) φStar) ∧
        (BregmanStrong (fenchelConj f) φStar ↔ ∃ g : Space n → EReal, Gamma0 g ∧ f = infConv g φ)) ∧
    (let φ : Space 1 → ℝ := fun x => |x 0| ^ 3 / 3
     let φStar : Space 1 → ℝ := fun y => 2 * |y 0| ^ ((3 : ℝ) / 2) / 3
     let gφ : Space 1 → Space 1 := fun x => (x 0 * |x 0|) • EuclideanSpace.single 0 1
     let gφStar : Space 1 → Space 1 := fun y =>
       (if 0 ≤ y 0 then Real.sqrt (y 0) else - Real.sqrt (- y 0)) • EuclideanSpace.single 0 1
     let f : Space 1 → EReal := fun x => ((φ x + x 0 : ℝ) : EReal)
     IsRefFun φ φStar gφ gφStar ∧
     Gamma0 f ∧
     BregmanStrong f φ ∧
     BregmanSmooth f φ ∧
     ¬ BregmanStrong (fenchelConj f) φStar ∧
     ¬ BregmanSmooth (fenchelConj f) φStar) := by
  sorry

end OMA.S_arxiv_2112_08886_c2
