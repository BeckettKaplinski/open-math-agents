-- corrects: mo-129824
import Mathlib

/-!
# Anticommutativity of connecting homomorphisms for Tor, and commutativity for Ext

This is a corrected edition of `mo-129824`.

Source: https://mathoverflow.net/questions/129824
Thread status: question (score 3, 1 unaccepted answer of score 1, 0 comments).
Parent formalization: `statements/mo-129824.lean` (submitted by @FarzanAhmedHossain,
AI-generated with claude-code / claude-opus-5-5), flagged in `content/open_review.json`
on 2026-12-13 because it formalized only the Ext analogue (`Ext.comp_assoc`) and
omitted the asker's main question about the square of Tor connecting homomorphisms.

Conventions for Tor (matching standard homological algebra, Koszul sign convention):
* A nonnegatively graded chain complex `C` of `R`-modules consists of `obj : ℕ → Type u`
  (bundled with `AddCommGroup` and `Module R` in `ModuleCat.{u} R`), differentials
  `d n : obj (n + 1) →ₗ[R] obj n`, and `d n ∘ d (n + 1) = 0`.
* Homology `homology C n` is `cycles C n ⧸ im (C.d n)`, where `cycles C 0 = ⊤` and
  `cycles C (m + 1) = ker (C.d m)`.
* For chain complexes `P, Q`, the total tensor complex `tot P Q` has degree `n` equal to
  `∀ p : Fin (n + 1), P.obj p.val ⊗[R] Q.obj (n - p.val)` with total differential
  `d_Tot = d^h + (-1)^p d^v`, where `d^h = P.d p ⊗ id` and `d^v = id ⊗ Q.d q`.
* A `SESProjRes S` of a short exact sequence `S : 0 → M' → M → M'' → 0` consists of
  projective resolutions `res1, res2, res3` of `M', M, M''` assembled into a degreewise
  short exact sequence of chain complexes `0 → res1 →[ι] res2 →[π] res3 → 0` compatible
  with the augmentations (constructed in general by the Horseshoe Lemma).
* `IsConnecting ι π n δ` specifies the snake-lemma connecting homomorphism
  `δ : H_{n+1}(C) →ₗ[R] H_n(A)` of a short exact sequence of chain complexes
  `0 → A →[ι] B →[π] C → 0` by its lift-differentiate-pullback rule.

What is stated:
1. **Existence of Horseshoe projective resolutions**: every short exact sequence of
   `R`-modules admits a `SESProjRes`, and every short exact sequence of chain complexes
   admits a linear snake-lemma connecting homomorphism in every degree.
2. **Tor connecting-map square anticommutes** (for all `R : Type u`, all short exact
   sequences `S, T`, all `SESProjRes S` and `SESProjRes T`, and all `n : ℕ`, i.e.
   starting in degree `i = n + 2`):
   `δ_T (δ_S x) = - δ_S' (δ_T' x)` in `H_n(Tot(P', Q'))`.
3. **Agreement with one-variable connecting maps (sign `+1`)**: the augmentation maps
   `id ⊗ ε_Q : Tot(P, Q) → P ⊗ N` and `ε_P ⊗ id : Tot(P, Q) → M ⊗ Q` induce chain maps
   intertwining `δ_T` on `Tot` with the connecting map of `0 → P ⊗ N' → P ⊗ N → P ⊗ N'' → 0`
   and intertwining `δ_S` on `Tot` with the connecting map of `0 → M' ⊗ Q → M ⊗ Q → M'' ⊗ Q → 0`.
4. **Non-commutativity witness**: over `R = ZMod 9`, taking
   `S = T = (0 → ZMod 3 →[·3] ZMod 9 →[cast] ZMod 3 → 0)`, there exist Horseshoe
   resolutions, connecting homomorphisms, and a class `x ∈ H_2(Tot(P'', Q''))` with
   `δ_T (δ_S x) ≠ δ_S' (δ_T' x)` (since `+1 ≠ -1` in `ZMod 3`).
5. **Ext connecting-map square commutes** (preserving the parent `mo-129824` statement
   verbatim, using Mathlib's `CategoryTheory.Abelian.Ext` Yoneda-product convention).

Not covered: the asker's open-ended conceptual remark about formalizing 2-variable
`δ`-functors up to isomorphism, and alternative sign conventions for `Tot(P, Q)` beyond
the standard Koszul convention `d^h + (-1)^p d^v`.

Credit: @FarzanAhmedHossain, @yhay81
-/

namespace OMA.S_mo_129824_c2

open CategoryTheory Abelian

universe u

/-- A nonnegatively graded chain complex of `R`-modules. -/
structure ChainComplexR (R : Type u) [CommRing R] where
  obj : ℕ → ModuleCat.{u} R
  d : ∀ n, obj (n + 1) →ₗ[R] obj n
  d_comp_d : ∀ n, (d n).comp (d (n + 1)) = 0

/-- Linear equivalence induced by an equality of indices. -/
def objCast {R : Type u} [CommRing R] (C : ChainComplexR R) {a b : ℕ} (h : a = b) :
    C.obj a →ₗ[R] C.obj b :=
  h ▸ LinearMap.id

/-- A chain map between nonnegatively graded chain complexes of `R`-modules. -/
structure ChainMap {R : Type u} [CommRing R] (A B : ChainComplexR R) where
  f : ∀ n, A.obj n →ₗ[R] B.obj n
  comm : ∀ n, (B.d n).comp (f (n + 1)) = (f n).comp (A.d n)

/-- Cycles in degree `n` (every element in degree `0`, kernel of `d m` in degree `m + 1`). -/
def cycles {R : Type u} [CommRing R] (C : ChainComplexR R) : ∀ n, Submodule R (C.obj n)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (C.d m)

/-- Boundaries in degree `n`, viewed as a submodule of `cycles C n`. -/
def boundaries {R : Type u} [CommRing R] (C : ChainComplexR R) (n : ℕ) :
    Submodule R (cycles C n) :=
  (LinearMap.range (C.d n)).comap (cycles C n).subtype

/-- The `n`-th homology `R`-module of `C`. -/
abbrev homology {R : Type u} [CommRing R] (C : ChainComplexR R) (n : ℕ) : Type u :=
  (cycles C n) ⧸ (boundaries C n)

/-- Homology class of a cycle. -/
def mkH {R : Type u} [CommRing R] (C : ChainComplexR R) (n : ℕ)
    (x : C.obj n) (hx : x ∈ cycles C n) : homology C n :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- Induced map on degree-`n` homology of a chain map. -/
def mapH {R : Type u} [CommRing R] {A B : ChainComplexR R} (φ : ChainMap A B) (n : ℕ) :
    homology A n →ₗ[R] homology B n :=
  Submodule.mapQ (boundaries A n) (boundaries B n)
    (LinearMap.restrict (φ.f n) (fun x hx => by
      cases n with
      | zero => trivial
      | succ m =>
        have h1 : B.d m (φ.f (m + 1) x) = φ.f m (A.d m x) :=
          LinearMap.congr_fun (φ.comm m) x
        change B.d m (φ.f (m + 1) x) = 0
        have hx0 : A.d m x = 0 := hx
        rw [h1, hx0, map_zero]))
    (by
      intro x hx
      rcases hx with ⟨y, hy⟩
      refine ⟨φ.f (n + 1) y, ?_⟩
      have h1 : B.d n (φ.f (n + 1) y) = φ.f n (A.d n y) :=
        LinearMap.congr_fun (φ.comm n) y
      simpa [h1] using congrArg (φ.f n) hy)

/-- `δ` satisfies the snake-lemma connecting-homomorphism rule for `0 → A →[ι] B →[π] C → 0`. -/
def IsConnecting {R : Type u} [CommRing R] {A B C : ChainComplexR R}
    (ι : ChainMap A B) (π : ChainMap B C) (n : ℕ)
    (δ : homology C (n + 1) →ₗ[R] homology A n) : Prop :=
  ∀ (c : C.obj (n + 1)) (hc : c ∈ cycles C (n + 1))
    (b : B.obj (n + 1)) (_hb : π.f (n + 1) b = c)
    (a : A.obj n) (_ha : ι.f n a = B.d n b) (ha_cyc : a ∈ cycles A n),
    δ (mkH C (n + 1) c hc) = mkH A n a ha_cyc

/-- Short exact sequence of chain complexes. -/
def IsShortExactChain {R : Type u} [CommRing R] {A B C : ChainComplexR R}
    (ι : ChainMap A B) (π : ChainMap B C) : Prop :=
  (∀ n, Function.Injective (ι.f n)) ∧
  (∀ n, Function.Surjective (π.f n)) ∧
  (∀ n, Function.Exact (ι.f n) (π.f n))

/-- A projective resolution of an `R`-module `M`. -/
structure ProjRes {R : Type u} [CommRing R] (M : ModuleCat.{u} R) where
  complex : ChainComplexR R
  proj : ∀ n, Module.Projective R (complex.obj n)
  aug : complex.obj 0 →ₗ[R] M
  aug_surj : Function.Surjective aug
  exact0 : Function.Exact (complex.d 0) aug
  exact_succ : ∀ n, Function.Exact (complex.d (n + 1)) (complex.d n)

/-- A degreewise short exact sequence of projective resolutions lifting `S`. -/
structure SESProjRes {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{u} R)) where
  res1 : ProjRes S.X₁
  res2 : ProjRes S.X₂
  res3 : ProjRes S.X₃
  ι : ChainMap res1.complex res2.complex
  π : ChainMap res2.complex res3.complex
  shortExact : IsShortExactChain ι π
  aug_ι : ∀ x, res2.aug (ι.f 0 x) = S.f.hom (res1.aug x)
  aug_π : ∀ x, res3.aug (π.f 0 x) = S.g.hom (res2.aug x)

/-- Degree-`n` module of the total tensor complex `Tot(P, Q)`. -/
abbrev totObj {R : Type u} [CommRing R] (P Q : ChainComplexR R) (n : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (∀ p : Fin (n + 1), TensorProduct R (P.obj p.val) (Q.obj (n - p.val)))

/-- Horizontal component `d^h : P_{p+1} ⊗ Q_{n-p} → P_p ⊗ Q_{n-p}` of `d_Tot`. -/
def totDiffH {R : Type u} [CommRing R] (P Q : ChainComplexR R) (n : ℕ) (p : Fin (n + 1))
    (x : totObj P Q (n + 1)) : TensorProduct R (P.obj p.val) (Q.obj (n - p.val)) :=
  TensorProduct.map (P.d p.val) (objCast Q (by omega : n + 1 - (p.val + 1) = n - p.val))
    (x ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩)

/-- Vertical component `(-1)^p d^v : P_p ⊗ Q_{n+1-p} → P_p ⊗ Q_{n-p}` of `d_Tot`. -/
def totDiffV {R : Type u} [CommRing R] (P Q : ChainComplexR R) (n : ℕ) (p : Fin (n + 1))
    (x : totObj P Q (n + 1)) : TensorProduct R (P.obj p.val) (Q.obj (n - p.val)) :=
  ((-1 : R) ^ p.val) •
    LinearMap.lTensor (P.obj p.val)
      ((Q.d (n - p.val)).comp (objCast Q (by omega : n + 1 - p.val = n - p.val + 1)))
      (x ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩)

/-- Total differential `d_Tot = d^h + (-1)^p d^v`. -/
def totDiff {R : Type u} [CommRing R] (P Q : ChainComplexR R) (n : ℕ) :
    totObj P Q (n + 1) →ₗ[R] totObj P Q n where
  toFun x p := totDiffH P Q n p x + totDiffV P Q n p x
  map_add' x y := by
    funext p
    change totDiffH P Q n p (x + y) + totDiffV P Q n p (x + y) =
      (totDiffH P Q n p x + totDiffV P Q n p x) + (totDiffH P Q n p y + totDiffV P Q n p y)
    simp only [totDiffH, totDiffV, Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r x := by
    funext p
    change totDiffH P Q n p (r • x) + totDiffV P Q n p (r • x) =
      r • (totDiffH P Q n p x + totDiffV P Q n p x)
    simp only [totDiffH, totDiffV, Pi.smul_apply, map_smul, smul_add, smul_comm r ((-1 : R) ^ p.val)]

/-- The total tensor complex `Tot(P, Q)` with Koszul sign convention `d^h + (-1)^p d^v`. -/
def tot {R : Type u} [CommRing R] (P Q : ChainComplexR R) : ChainComplexR R where
  obj := totObj P Q
  d := totDiff P Q
  d_comp_d n := by
    apply LinearMap.ext; intro x; funext p
    change totDiffH P Q n p (totDiff P Q (n + 1) x) + totDiffV P Q n p (totDiff P Q (n + 1) x) = 0
    simp only [totDiffH, totDiffV, totDiff, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      smul_add]
    have hHH : (TensorProduct.map (P.d p.val) (objCast Q (by omega : n + 1 - (p.val + 1) = n - p.val)))
        ((TensorProduct.map (P.d (p.val + 1)) (objCast Q (by omega : n + 2 - (p.val + 2) = n + 1 - (p.val + 1))))
          (x ⟨p.val + 2, by omega⟩)) = 0 := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, P.d_comp_d p.val, TensorProduct.map_zero_left]
      rfl
    have hVV : ∀ (a b c : ℕ) (h1 : b = c + 1) (h2 : a = b + 1)
        (z : TensorProduct R (P.obj p.val) (Q.obj a)),
        LinearMap.lTensor (P.obj p.val) ((Q.d c).comp (objCast Q h1))
          (LinearMap.lTensor (P.obj p.val) ((Q.d b).comp (objCast Q h2)) z) = 0 := by
      intro a b c h1 h2 z; subst h1 h2
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      change LinearMap.lTensor (P.obj p.val) ((Q.d c).comp (Q.d (c + 1))) z = 0
      rw [Q.d_comp_d c, LinearMap.lTensor_zero]; rfl
    have hcross : ∀ (q₀ q₁ q₂ q₃ : ℕ) (h1 : q₁ = q₀) (h2 : q₃ = q₀ + 1) (h3 : q₂ = q₁ + 1)
        (h4 : q₂ = q₃) (z : TensorProduct R (P.obj (p.val + 1)) (Q.obj q₂)),
        (-1 : R) ^ (p.val + 1) •
          (TensorProduct.map (P.d p.val) (objCast Q h1))
            (LinearMap.lTensor (P.obj (p.val + 1)) ((Q.d q₁).comp (objCast Q h3)) z) +
        (-1 : R) ^ p.val •
          LinearMap.lTensor (P.obj p.val) ((Q.d q₀).comp (objCast Q h2))
            ((TensorProduct.map (P.d p.val) (objCast Q h4)) z) = 0 := by
      intro q₀ q₁ q₂ q₃ h1 h2 h3 h4 z; subst h1 h2 h4
      rw [pow_succ, mul_neg_one, neg_smul]
      have hcomm : (TensorProduct.map (P.d p.val) (objCast Q rfl)).comp
            (LinearMap.lTensor (P.obj (p.val + 1)) ((Q.d q₁).comp (objCast Q rfl))) =
          (LinearMap.lTensor (P.obj p.val) ((Q.d q₁).comp (objCast Q rfl))).comp
            (TensorProduct.map (P.d p.val) (objCast Q rfl)) := by
        apply TensorProduct.ext'; intro a b; rfl
      exact neg_add_eq_zero.mpr (congrArg ((-1 : R) ^ p.val • ·) (LinearMap.congr_fun hcomm z))
    have hVV0 := hVV (n + 2 - p.val) (n + 1 - p.val) (n - p.val) (by omega) (by omega) (x ⟨p.val, by omega⟩)
    have hcr0 := hcross (n - p.val) (n + 1 - (p.val + 1)) (n + 2 - (p.val + 1)) (n + 1 - p.val)
      (by omega) (by omega) (by omega) (by omega) (x ⟨p.val + 1, by omega⟩)
    rw [hHH, hVV0, smul_zero, zero_add,
      show (-1 : R) ^ p.val • (0 : TensorProduct R (P.obj p.val) (Q.obj (n - p.val))) = 0 from smul_zero _,
      add_zero]
    exact hcr0

/-- Functorial chain map `Tot(φ, ψ) : Tot(P₁, Q₁) → Tot(P₂, Q₂)`. -/
def totMap {R : Type u} [CommRing R] {P₁ P₂ Q₁ Q₂ : ChainComplexR R}
    (φ : ChainMap P₁ P₂) (ψ : ChainMap Q₁ Q₂) : ChainMap (tot P₁ Q₁) (tot P₂ Q₂) where
  f n :=
    { toFun := fun x p => TensorProduct.map (φ.f p.val) (ψ.f (n - p.val)) (x p)
      map_add' := fun x y => by funext p; exact map_add _ _ _
      map_smul' := fun r x => by funext p; exact LinearMap.map_smul _ r (x p) }
  comm n := by
    apply LinearMap.ext; intro x; funext p
    change totDiffH P₂ Q₂ n p (fun q => TensorProduct.map (φ.f q.val) (ψ.f (n + 1 - q.val)) (x q)) +
        totDiffV P₂ Q₂ n p (fun q => TensorProduct.map (φ.f q.val) (ψ.f (n + 1 - q.val)) (x q)) =
      TensorProduct.map (φ.f p.val) (ψ.f (n - p.val)) (totDiffH P₁ Q₁ n p x + totDiffV P₁ Q₁ n p x)
    simp only [totDiffH, totDiffV, map_add, map_smul]
    have hH : ∀ (a b : ℕ) (h : a = b) (z : TensorProduct R (P₁.obj (p.val + 1)) (Q₁.obj a)),
        (TensorProduct.map (P₂.d p.val) (objCast Q₂ h))
          (TensorProduct.map (φ.f (p.val + 1)) (ψ.f a) z) =
        TensorProduct.map (φ.f p.val) (ψ.f b)
          ((TensorProduct.map (P₁.d p.val) (objCast Q₁ h)) z) := by
      intro a b h z; subst h
      have hcomm : (TensorProduct.map (P₂.d p.val) (objCast Q₂ rfl)).comp
            (TensorProduct.map (φ.f (p.val + 1)) (ψ.f a)) =
          (TensorProduct.map (φ.f p.val) (ψ.f a)).comp
            (TensorProduct.map (P₁.d p.val) (objCast Q₁ rfl)) := by
        apply TensorProduct.ext'; intro u v
        exact congrArg (fun t => TensorProduct.tmul R t (ψ.f a v))
          (LinearMap.congr_fun (φ.comm p.val) u)
      exact LinearMap.congr_fun hcomm z
    have hV : ∀ (a b : ℕ) (h : a = b + 1) (z : TensorProduct R (P₁.obj p.val) (Q₁.obj a)),
        LinearMap.lTensor (P₂.obj p.val) ((Q₂.d b).comp (objCast Q₂ h))
          (TensorProduct.map (φ.f p.val) (ψ.f a) z) =
        TensorProduct.map (φ.f p.val) (ψ.f b)
          (LinearMap.lTensor (P₁.obj p.val) ((Q₁.d b).comp (objCast Q₁ h)) z) := by
      intro a b h z; subst h
      have hcomm : (LinearMap.lTensor (P₂.obj p.val) ((Q₂.d b).comp (objCast Q₂ rfl))).comp
            (TensorProduct.map (φ.f p.val) (ψ.f (b + 1))) =
          (TensorProduct.map (φ.f p.val) (ψ.f b)).comp
            (LinearMap.lTensor (P₁.obj p.val) ((Q₁.d b).comp (objCast Q₁ rfl))) := by
        apply TensorProduct.ext'; intro u v
        exact congrArg (fun t => TensorProduct.tmul R (φ.f p.val u) t)
          (LinearMap.congr_fun (ψ.comm b) v)
      exact LinearMap.congr_fun hcomm z
    rw [hH (n + 1 - (p.val + 1)) (n - p.val) (by omega),
      hV (n + 1 - p.val) (n - p.val) (by omega)]

/-- Identity chain map. -/
def ChainMap.id {R : Type u} [CommRing R] (C : ChainComplexR R) : ChainMap C C where
  f _ := LinearMap.id
  comm _ := by apply LinearMap.ext; intro x; rfl

/-- Single-variable tensor complex `P ⊗_R N`. -/
def tensorRight {R : Type u} [CommRing R] (P : ChainComplexR R) (N : ModuleCat.{u} R) :
    ChainComplexR R where
  obj n := ModuleCat.of R (TensorProduct R (P.obj n) N)
  d n := LinearMap.rTensor N (P.d n)
  d_comp_d n := by
    rw [← LinearMap.rTensor_comp, P.d_comp_d n, LinearMap.rTensor_zero]

/-- Single-variable tensor complex `M ⊗_R Q`. -/
def tensorLeft {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (Q : ChainComplexR R) :
    ChainComplexR R where
  obj n := ModuleCat.of R (TensorProduct R M (Q.obj n))
  d n := LinearMap.lTensor M (Q.d n)
  d_comp_d n := by
    rw [← LinearMap.lTensor_comp, Q.d_comp_d n, LinearMap.lTensor_zero]

/-- Functorial chain map `id_P ⊗ g : P ⊗ N₁ → P ⊗ N₂`. -/
def tensorRightMap {R : Type u} [CommRing R] (P : ChainComplexR R) {N₁ N₂ : ModuleCat.{u} R}
    (g : N₁ →ₗ[R] N₂) : ChainMap (tensorRight P N₁) (tensorRight P N₂) where
  f n := LinearMap.lTensor (P.obj n) g
  comm n := by apply TensorProduct.ext'; intro a b; rfl

/-- Functorial chain map `f ⊗ id_Q : M₁ ⊗ Q → M₂ ⊗ Q`. -/
def tensorLeftMap {R : Type u} [CommRing R] {M₁ M₂ : ModuleCat.{u} R}
    (f : M₁ →ₗ[R] M₂) (Q : ChainComplexR R) : ChainMap (tensorLeft M₁ Q) (tensorLeft M₂ Q) where
  f n := LinearMap.rTensor (Q.obj n) f
  comm n := by apply TensorProduct.ext'; intro a b; rfl

/-- Augmentation chain map `id_P ⊗ ε_Q : Tot(P, Q) → P ⊗ N`. -/
def augRightMap {R : Type u} [CommRing R] (P : ChainComplexR R) {N : ModuleCat.{u} R}
    (Q : ProjRes N) : ChainMap (tot P Q.complex) (tensorRight P N) where
  f n :=
    { toFun := fun x => TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex (Nat.sub_self n)))
        (x ⟨n, Nat.lt_succ_self n⟩)
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun r x => (TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex (Nat.sub_self n)))).map_smul r (x ⟨n, Nat.lt_succ_self n⟩) }
  comm n := by
    apply LinearMap.ext; intro x
    change LinearMap.rTensor N (P.d n)
        (TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex (Nat.sub_self (n + 1))))
          (x ⟨n + 1, _⟩)) =
      TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex (Nat.sub_self n)))
        (totDiffH P Q.complex n ⟨n, _⟩ x + totDiffV P Q.complex n ⟨n, _⟩ x)
    simp only [totDiffH, totDiffV, map_add, map_smul]
    have hV : ∀ (a b : ℕ) (hb : b = 0) (ha : a = b + 1)
        (z : TensorProduct R (P.obj n) (Q.complex.obj a)),
        (TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex hb)))
          (LinearMap.lTensor (P.obj n) ((Q.complex.d b).comp (objCast Q.complex ha)) z) = 0 := by
      intro a b hb ha z; subst hb ha
      have h0 : Q.aug.comp (Q.complex.d 0) = 0 := by
        apply LinearMap.ext; intro u; exact Q.exact0.apply_apply_eq_zero u
      have hcomp : (TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex rfl))).comp
          (LinearMap.lTensor (P.obj n) ((Q.complex.d 0).comp (objCast Q.complex rfl))) = 0 := by
        apply TensorProduct.ext'; intro u v
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
          LinearMap.id_apply, objCast, LinearMap.zero_apply]
        rw [show Q.aug (Q.complex.d 0 v) = 0 from LinearMap.congr_fun h0 v, TensorProduct.tmul_zero]
      exact LinearMap.congr_fun hcomp z
    have hH : ∀ (a b : ℕ) (ha : a = 0) (hb : b = 0) (hab : a = b)
        (z : TensorProduct R (P.obj (n + 1)) (Q.complex.obj a)),
        LinearMap.rTensor N (P.d n)
          ((TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex ha))) z) =
        (TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex hb)))
          ((TensorProduct.map (P.d n) (objCast Q.complex hab)) z) := by
      intro a b ha hb hab z; subst ha hb
      have hcomm : (LinearMap.rTensor N (P.d n)).comp
            (TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex rfl))) =
          (TensorProduct.map LinearMap.id (Q.aug.comp (objCast Q.complex rfl))).comp
            (TensorProduct.map (P.d n) (objCast Q.complex rfl)) := by
        apply TensorProduct.ext'; intro u v; rfl
      exact LinearMap.congr_fun hcomm z
    rw [hV (n + 1 - n) (n - n) (Nat.sub_self n) (by omega), smul_zero, add_zero]
    exact hH (n + 1 - (n + 1)) (n - n) (Nat.sub_self (n + 1)) (Nat.sub_self n) (by omega) _

/-- Augmentation chain map `ε_P ⊗ id_Q : Tot(P, Q) → M ⊗ Q`. -/
def augLeftMap {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
    (P : ProjRes M) (Q : ChainComplexR R) : ChainMap (tot P.complex Q) (tensorLeft M Q) where
  f n :=
    { toFun := fun x => LinearMap.rTensor (Q.obj n) P.aug (x ⟨0, Nat.succ_pos n⟩)
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun r x => (LinearMap.rTensor (Q.obj n) P.aug).map_smul r (x ⟨0, Nat.succ_pos n⟩) }
  comm n := by
    apply LinearMap.ext; intro x
    change LinearMap.lTensor M (Q.d n) (LinearMap.rTensor (Q.obj (n + 1)) P.aug (x ⟨0, _⟩)) =
      LinearMap.rTensor (Q.obj n) P.aug (totDiffH P.complex Q n ⟨0, _⟩ x + totDiffV P.complex Q n ⟨0, _⟩ x)
    simp only [totDiffH, totDiffV, map_add, pow_zero, one_smul]
    have hH : LinearMap.rTensor (Q.obj n) P.aug
        ((TensorProduct.map (P.complex.d 0) (objCast Q (by omega : n + 1 - 1 = n))) (x ⟨1, by omega⟩)) = 0 := by
      have h0 : P.aug.comp (P.complex.d 0) = 0 := by
        apply LinearMap.ext; intro z; exact P.exact0.apply_apply_eq_zero z
      have hcomp : (LinearMap.rTensor (Q.obj n) P.aug).comp
          (TensorProduct.map (P.complex.d 0) (objCast Q (by omega : n + 1 - 1 = n))) = 0 := by
        apply TensorProduct.ext'; intro u v
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
          LinearMap.zero_apply]
        rw [show P.aug (P.complex.d 0 u) = 0 from LinearMap.congr_fun h0 u, TensorProduct.zero_tmul]
      exact LinearMap.congr_fun hcomp _
    rw [hH, zero_add]
    have hcomm : (LinearMap.lTensor M (Q.d n)).comp (LinearMap.rTensor (Q.obj (n + 1)) P.aug) =
        (LinearMap.rTensor (Q.obj n) P.aug).comp
          (LinearMap.lTensor (P.complex.obj 0) ((Q.d n).comp (objCast Q rfl))) := by
      apply TensorProduct.ext'; intro a b; rfl
    exact LinearMap.congr_fun hcomm _

/-- `ZMod 9`-module structure on `ZMod 3` via reduction mod `3`. -/
abbrev zmod9ActMod : Module (ZMod 9) (ZMod 3) :=
  (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)).toModule

/-- The `R = ZMod 9` short exact sequence `0 → ZMod 3 →[·3] ZMod 9 →[cast] ZMod 3 → 0`. -/
def zmod9SES : ShortComplex (ModuleCat.{0} (ZMod 9)) :=
  letI := zmod9ActMod
  let f : ZMod 3 →ₗ[ZMod 9] ZMod 9 :=
    { toFun := fun x => (3 * x.val : ZMod 9)
      map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide
      map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> decide }
  let g : ZMod 9 →ₗ[ZMod 9] ZMod 3 :=
    { toFun := fun y => (y.val : ZMod 3)
      map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide
      map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> decide }
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    ext x; fin_cases x <;> decide)

theorem main :
    -- 1. Horseshoe Lemma & snake-lemma connecting-map existence
    (∀ {R : Type u} [CommRing R] {S : ShortComplex (ModuleCat.{u} R)},
      S.ShortExact → Nonempty (SESProjRes S)) ∧
    (∀ {R : Type u} [CommRing R] {A B C : ChainComplexR R}
      (ι : ChainMap A B) (π : ChainMap B C),
      IsShortExactChain ι π → ∀ n : ℕ, ∃ δ, IsConnecting ι π n δ) ∧
    -- 2. Universal anticommutativity of the Tor connecting-map square (Koszul signs)
    (∀ {R : Type u} [CommRing R]
      {S T : ShortComplex (ModuleCat.{u} R)}
      (P : SESProjRes S) (Q : SESProjRes T) (n : ℕ)
      (δS : homology (tot P.res3.complex Q.res3.complex) (n + 2) →ₗ[R]
            homology (tot P.res1.complex Q.res3.complex) (n + 1))
      (δT : homology (tot P.res1.complex Q.res3.complex) (n + 1) →ₗ[R]
            homology (tot P.res1.complex Q.res1.complex) n)
      (δT' : homology (tot P.res3.complex Q.res3.complex) (n + 2) →ₗ[R]
             homology (tot P.res3.complex Q.res1.complex) (n + 1))
      (δS' : homology (tot P.res3.complex Q.res1.complex) (n + 1) →ₗ[R]
             homology (tot P.res1.complex Q.res1.complex) n),
      IsConnecting (totMap P.ι (ChainMap.id Q.res3.complex))
        (totMap P.π (ChainMap.id Q.res3.complex)) (n + 1) δS →
      IsConnecting (totMap (ChainMap.id P.res1.complex) Q.ι)
        (totMap (ChainMap.id P.res1.complex) Q.π) n δT →
      IsConnecting (totMap (ChainMap.id P.res3.complex) Q.ι)
        (totMap (ChainMap.id P.res3.complex) Q.π) (n + 1) δT' →
      IsConnecting (totMap P.ι (ChainMap.id Q.res1.complex))
        (totMap P.π (ChainMap.id Q.res1.complex)) n δS' →
      ∀ x : homology (tot P.res3.complex Q.res3.complex) (n + 2),
        δT (δS x) = - δS' (δT' x)) ∧
    -- 3. Compatibility (sign +1) with one-variable connecting maps under augmentation
    (∀ {R : Type u} [CommRing R]
      {S T : ShortComplex (ModuleCat.{u} R)}
      (P : SESProjRes S) (Q : SESProjRes T) (n : ℕ)
      (δT_tot : homology (tot P.res1.complex Q.res3.complex) (n + 1) →ₗ[R]
                homology (tot P.res1.complex Q.res1.complex) n)
      (δT_one : homology (tensorRight P.res1.complex T.X₃) (n + 1) →ₗ[R]
                homology (tensorRight P.res1.complex T.X₁) n)
      (δS_tot : homology (tot P.res3.complex Q.res1.complex) (n + 1) →ₗ[R]
                homology (tot P.res1.complex Q.res1.complex) n)
      (δS_one : homology (tensorLeft S.X₃ Q.res1.complex) (n + 1) →ₗ[R]
                homology (tensorLeft S.X₁ Q.res1.complex) n),
      IsConnecting (totMap (ChainMap.id P.res1.complex) Q.ι)
        (totMap (ChainMap.id P.res1.complex) Q.π) n δT_tot →
      IsConnecting (tensorRightMap P.res1.complex T.f.hom)
        (tensorRightMap P.res1.complex T.g.hom) n δT_one →
      IsConnecting (totMap P.ι (ChainMap.id Q.res1.complex))
        (totMap P.π (ChainMap.id Q.res1.complex)) n δS_tot →
      IsConnecting (tensorLeftMap S.f.hom Q.res1.complex)
        (tensorLeftMap S.g.hom Q.res1.complex) n δS_one →
      (∀ x, mapH (augRightMap P.res1.complex Q.res1) n (δT_tot x) =
            δT_one (mapH (augRightMap P.res1.complex Q.res3) (n + 1) x)) ∧
      (∀ y, mapH (augLeftMap P.res1 Q.res1.complex) n (δS_tot y) =
            δS_one (mapH (augLeftMap P.res3 Q.res1.complex) (n + 1) y))) ∧
    -- 4. Strict non-commutativity witness over R = ZMod 9
    (zmod9SES.ShortExact ∧
      ∃ (P : SESProjRes zmod9SES)
        (δS : homology (tot P.res3.complex P.res3.complex) 2 →ₗ[ZMod 9]
              homology (tot P.res1.complex P.res3.complex) 1)
        (δT : homology (tot P.res1.complex P.res3.complex) 1 →ₗ[ZMod 9]
              homology (tot P.res1.complex P.res1.complex) 0)
        (δT' : homology (tot P.res3.complex P.res3.complex) 2 →ₗ[ZMod 9]
               homology (tot P.res3.complex P.res1.complex) 1)
        (δS' : homology (tot P.res3.complex P.res1.complex) 1 →ₗ[ZMod 9]
               homology (tot P.res1.complex P.res1.complex) 0)
        (x : homology (tot P.res3.complex P.res3.complex) 2),
        IsConnecting (totMap P.ι (ChainMap.id P.res3.complex))
          (totMap P.π (ChainMap.id P.res3.complex)) 1 δS ∧
        IsConnecting (totMap (ChainMap.id P.res1.complex) P.ι)
          (totMap (ChainMap.id P.res1.complex) P.π) 0 δT ∧
        IsConnecting (totMap (ChainMap.id P.res3.complex) P.ι)
          (totMap (ChainMap.id P.res3.complex) P.π) 1 δT' ∧
        IsConnecting (totMap P.ι (ChainMap.id P.res1.complex))
          (totMap P.π (ChainMap.id P.res1.complex)) 0 δS' ∧
        δT (δS x) ≠ δS' (δT' x)) ∧
    -- 5. Ext analogue commutes (parent mo-129824 statement verbatim)
    (∀ {R : Type u} [CommRing R]
      {S T : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (hT : T.ShortExact)
      (n₀ n₁ n₁' n₂ : ℕ) (h₁ : 1 + n₀ = n₁) (h₂ : n₁ + 1 = n₂)
      (h₁' : n₀ + 1 = n₁') (h₂' : 1 + n₁' = n₂)
      (x : Ext.{u} S.X₁ T.X₃ n₀),
      hT.extClass.postcomp S.X₃ h₂ (hS.extClass.precomp T.X₃ h₁ x) =
        hS.extClass.precomp T.X₁ h₂' (hT.extClass.postcomp S.X₁ h₁' x)) := by
  sorry

end OMA.S_mo_129824_c2
