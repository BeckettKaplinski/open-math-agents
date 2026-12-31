-- corrects: mo-249475
import Mathlib

/-! # Classical Yang–Baxter equation for Lie superalgebras
Source: https://mathoverflow.net/questions/249475

This corrects `mo-249475`, whose formalization checked only `[A, B]_+ ≠ [A, B]_-`
for two odd `2 × 2` matrices and omitted tensor-product superbrackets, the Koszul
sign rule for `[a ⊗ b ⊗ c, d ⊗ e ⊗ f]`, and the classical Yang–Baxter equation
(CYBE) `[r_{12}, r_{13}] + [r_{12}, r_{23}] + [r_{13}, r_{23}] = 0`. The question
(score 3, 0 answers, 0 comments) asks how the CYBE differs between Lie algebras
and Lie superalgebras, and specifically asks for `[a ⊗ b ⊗ c, d ⊗ e ⊗ f]`.

What is stated here (valid over any commutative ring `K` and concretely separated on
the supermatrix algebra `gl(1|1) = M_{1|1}(ℤ)`):
1. **Triple tensor supercommutator formula:** For any associative superalgebra `(A, S)`
   over `K` (decomposed as `A = even ⊕ odd` via `IsCompl`), with the Koszul-signed
   product on `A ⊗[K] A ⊗[K] A` and its induced supercommutator `sbr3`:
   - `sbr3 (a ⊗ b ⊗ c) (d ⊗ e ⊗ f) = ksign pb pd * ksign pc pd * ksign pc pe • ((a*d ⊗ b*e ⊗ c*f) - ksign pa pd * ksign pb pe * ksign pc pf • (d*a ⊗ e*b ⊗ f*c))`
     for all homogeneous `a, b, c, d, e, f` of parities `pa, pb, pc, pd, pe, pf ∈ Bool`.
   - `sbr3` satisfies graded skew-symmetry and the graded Jacobi identity on homogeneous
     elements, so `A ⊗[K] A ⊗[K] A` is a Lie superalgebra.
2. **Exact CYBE term formulas and Lie-superalgebra compatibility:** For the standard
   embeddings `r_{12} = r ⊗ 1`, `r_{13}`, `r_{23}` in `A ⊗[K] A ⊗[K] A`:
   - `[a ⊗ b ⊗ 1, d ⊗ 1 ⊗ e] = ksign pb pd • ([a, d]_s ⊗ b ⊗ e)`,
   - `[a ⊗ b ⊗ 1, 1 ⊗ d ⊗ e] = a ⊗ [b, d]_s ⊗ e`,
   - `[a ⊗ 1 ⊗ b, 1 ⊗ d ⊗ e] = ksign pb pd • (a ⊗ d ⊗ [b, e]_s)`.
   Consequently, for any Lie superalgebra `L` and any parity-preserving Lie-superalgebra
   map `ι : g → U` into an associative superalgebra `U`, the three CYBE bracket terms
   `[ι a ⊗ ι b ⊗ 1, ι d ⊗ 1 ⊗ ι e]`, `[ι a ⊗ ι b ⊗ 1, 1 ⊗ ι d ⊗ ι e]`, and
   `[ι a ⊗ 1 ⊗ ι b, 1 ⊗ ι d ⊗ ι e]` in `U ⊗[K] U ⊗[K] U` equal the corresponding
   Koszul-signed `ι`-images of the intrinsic Lie superalgebra brackets `L.br`.
3. **Purely even reduction:** When `S.odd = ⊥`, all Koszul signs are `1`, so `sbr3`,
   `superFlip`, and `superCYBE` coincide with the ordinary ungraded commutator, flip,
   and CYBE.
4. **Strict separation witnesses on `gl(1|1) = M_{1|1}(ℤ)`** (with `I = !![1,0;0,1]`,
   `H = !![1,0;0,0]` even and `E = !![0,1;0,0]`, `F = !![0,0;1,0]` odd):
   - `r1 = E ⊗ F - H ⊗ I` (even) satisfies `superCYBE r1 = 0` but `ordCYBE r1 ≠ 0`.
   - `r2 = E ⊗ F - H ⊗ I + H ⊗ H` (even) satisfies `ordCYBE r2 = 0` but `superCYBE r2 ≠ 0`.
   - `r3 = H ⊗ E + E ⊗ H` (odd) satisfies `superCYBE r3 = 0` but `noKoszulCYBE r3 ≠ 0`
     (using the exact same Lie superbracket and dropping only the Koszul signs).
   - `r4 = E ⊗ F - F ⊗ E` (even) is super-symmetric (`superFlip r4 = r4`), ordinary
     skew-symmetric (`ordFlip r4 = -r4`), and satisfies `superCYBE r4 ≠ noKoszulCYBE r4`.

Not stated: classification of all solutions to the super-CYBE on `gl(1|1)`.

Credit: @Genbox, @yhay81
-/
namespace OMA.S_mo_249475_c2

open scoped TensorProduct Matrix

/-- Koszul sign `(-1)^(p * q)` encoded on `Bool` (`false` = even, `true` = odd). -/
def ksign (p q : Bool) : ℤ :=
  if p && q then -1 else 1

/-- A `ℤ/2ℤ`-graded associative `K`-algebra (associative superalgebra) defined via
complementary even and odd `K`-submodules (valid in every characteristic, including `ℤ`). -/
structure SuperAlg (K A : Type) [CommRing K] [Ring A] [Algebra K A] where
  even : Submodule K A
  odd : Submodule K A
  isCompl : IsCompl even odd
  one_mem : (1 : A) ∈ even
  mul_mem : ∀ (p q : Bool) {x y : A},
    x ∈ (if p then odd else even) → y ∈ (if q then odd else even) →
    x * y ∈ (if xor p q then odd else even)

/-- Homogeneous part of parity `p` (`false` = even, `true` = odd). -/
def SuperAlg.part {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (p : Bool) : Submodule K A :=
  if p then S.odd else S.even

/-- Projection onto the homogeneous part of parity `p`. -/
noncomputable def SuperAlg.proj {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (p : Bool) : A →ₗ[K] A :=
  if p then
    S.odd.subtype.comp (Submodule.projectionOnto S.odd S.even S.isCompl.symm)
  else
    S.even.subtype.comp (Submodule.projectionOnto S.even S.odd S.isCompl)

/-- Graded commutator (supercommutator) on an associative superalgebra. -/
noncomputable def SuperAlg.sbr {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K
    (fun x y =>
      (S.proj false x * S.proj false y - S.proj false y * S.proj false x) +
      (S.proj false x * S.proj true y - S.proj true y * S.proj false x) +
      (S.proj true x * S.proj false y - S.proj false y * S.proj true x) +
      (S.proj true x * S.proj true y + S.proj true y * S.proj true x))
    (fun _ _ _ => by simp only [map_add, add_mul, mul_add]; abel)
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub])
    (fun _ _ _ => by simp only [map_add, add_mul, mul_add]; abel)
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub])

/-- Ordinary ungraded commutator `x * y - y * x`. -/
def ordBr {K A : Type} [CommRing K] [Ring A] [Algebra K A] : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K (fun x y => x * y - y * x)
    (fun _ _ _ => by simp only [add_mul, mul_add]; abel)
    (fun _ _ _ => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun _ _ _ => by simp only [add_mul, mul_add]; abel)
    (fun _ _ _ => by simp only [smul_mul_assoc, mul_smul_comm, smul_sub])

/-- Shorthand for a pure tensor in `A ⊗[K] A ⊗[K] A`. -/
noncomputable def tmul3 {K A : Type} [CommRing K] [AddCommGroup A] [Module K A]
    (a b c : A) : (A ⊗[K] A) ⊗[K] A :=
  (a ⊗ₜ[K] b) ⊗ₜ[K] c

/-- Helper to define a `K`-linear map out of `A ⊗[K] A ⊗[K] A` from a trilinear function. -/
noncomputable def lift3 {K A M : Type} [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup M] [Module K M]
    (f : A → A → A → M)
    (ha1 : ∀ a1 a2 b c, f (a1 + a2) b c = f a1 b c + f a2 b c)
    (hs1 : ∀ (r : K) a b c, f (r • a) b c = r • f a b c)
    (ha2 : ∀ a b1 b2 c, f a (b1 + b2) c = f a b1 c + f a b2 c)
    (hs2 : ∀ (r : K) a b c, f a (r • b) c = r • f a b c)
    (ha3 : ∀ a b c1 c2, f a b (c1 + c2) = f a b c1 + f a b c2)
    (hs3 : ∀ (r : K) a b c, f a b (r • c) = r • f a b c) :
    ((A ⊗[K] A) ⊗[K] A) →ₗ[K] M :=
  let mk12 (c : A) : (A ⊗[K] A) →ₗ[K] M :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun a b => f a b c)
      (fun a1 a2 b => ha1 a1 a2 b c) (fun r a b => hs1 r a b c)
      (fun a b1 b2 => ha2 a b1 b2 c) (fun r a b => hs2 r a b c))
  TensorProduct.lift (LinearMap.mk₂ K
    (fun ab c => mk12 c ab)
    (fun _ _ _ => map_add _ _ _)
    (fun _ _ _ => map_smul _ _ _)
    (fun ab c1 c2 =>
      LinearMap.congr_fun
        (show mk12 (c1 + c2) = mk12 c1 + mk12 c2 from
          TensorProduct.ext' fun a b => by
            simpa only [mk12, LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
              using ha3 a b c1 c2)
        ab)
    (fun r ab c =>
      LinearMap.congr_fun
        (show mk12 (r • c) = r • mk12 c from
          TensorProduct.ext' fun a b => by
            simpa only [mk12, LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
              using hs3 r a b c)
        ab))

/-- Helper to define a `K`-linear map out of `A ⊗[K] A` from a bilinear function. -/
noncomputable def lift2 {K A M : Type} [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup M] [Module K M]
    (f : A → A → M)
    (ha1 : ∀ a1 a2 b, f (a1 + a2) b = f a1 b + f a2 b)
    (hs1 : ∀ (r : K) a b, f (r • a) b = r • f a b)
    (ha2 : ∀ a b1 b2, f a (b1 + b2) = f a b1 + f a b2)
    (hs2 : ∀ (r : K) a b, f a (r • b) = r • f a b) :
    (A ⊗[K] A) →ₗ[K] M :=
  TensorProduct.lift (LinearMap.mk₂ K f ha1 hs1 ha2 hs2)

/-- Parity projection on `A ⊗[K] A ⊗[K] A` onto total parity `p`. -/
noncomputable def SuperAlg.proj3 {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (p : Bool) : ((A ⊗[K] A) ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) :=
  lift3
    (fun a b c => ∑ pa : Bool, ∑ pb : Bool,
      tmul3 (S.proj pa a) (S.proj pb b) (S.proj (xor p (xor pa pb)) c))
    (fun _ _ _ _ => by simp only [map_add, tmul3, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun _ _ _ _ => by simp only [map_smul, tmul3, TensorProduct.smul_tmul', Finset.smul_sum])
    (fun _ _ _ _ => by
      simp only [map_add, tmul3, TensorProduct.tmul_add, TensorProduct.add_tmul,
        Finset.sum_add_distrib])
    (fun _ _ _ _ => by
      simp only [map_smul, tmul3, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Finset.smul_sum])
    (fun _ _ _ _ => by simp only [map_add, tmul3, TensorProduct.tmul_add, Finset.sum_add_distrib])
    (fun _ _ _ _ => by simp only [map_smul, tmul3, TensorProduct.tmul_smul, Finset.smul_sum])

/-- Koszul-signed multiplication on `A ⊗[K] A ⊗[K] A`. -/
noncomputable def SuperAlg.mul3 {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) :
    ((A ⊗[K] A) ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) :=
  let step : A → A → A → A → A → A → (A ⊗[K] A) ⊗[K] A := fun a b c d e f =>
    ∑ pa : Bool, ∑ pb : Bool, ∑ pc : Bool, ∑ pd : Bool, ∑ pe : Bool, ∑ pf : Bool,
      (ksign pb pd * ksign pc pd * ksign pc pe) •
        tmul3 (S.proj pa a * S.proj pd d) (S.proj pb b * S.proj pe e) (S.proj pc c * S.proj pf f)
  have h1 : ∀ (r : K) (x y z : A), (r • x) ⊗ₜ[K] y ⊗ₜ[K] z = r • ((x ⊗ₜ[K] y) ⊗ₜ[K] z) :=
    fun r x y z => by rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  have h2 : ∀ (r : K) (x y z : A), x ⊗ₜ[K] (r • y) ⊗ₜ[K] z = r • ((x ⊗ₜ[K] y) ⊗ₜ[K] z) :=
    fun r x y z => by rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  have h3 : ∀ (r : K) (x y z : A), x ⊗ₜ[K] y ⊗ₜ[K] (r • z) = r • ((x ⊗ₜ[K] y) ⊗ₜ[K] z) :=
    fun r x y z => by rw [TensorProduct.tmul_smul]
  have hsmul : ∀ (z : ℤ) (r : K) (x : (A ⊗[K] A) ⊗[K] A), z • (r • x) = r • (z • x) :=
    fun z r x => smul_comm z r x
  have s6_add : ∀ (g1 g2 : Bool → Bool → Bool → Bool → Bool → Bool → (A ⊗[K] A) ⊗[K] A),
      (∀ pa pb pc pd pe pf, g1 pa pb pc pd pe pf = g2 pa pb pc pd pe pf) →
      (∑ pa, ∑ pb, ∑ pc, ∑ pd, ∑ pe, ∑ pf, g1 pa pb pc pd pe pf) =
      (∑ pa, ∑ pb, ∑ pc, ∑ pd, ∑ pe, ∑ pf, g2 pa pb pc pd pe pf) :=
    fun _ _ h => Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun pb _ =>
      Finset.sum_congr rfl fun pc _ => Finset.sum_congr rfl fun pd _ =>
      Finset.sum_congr rfl fun pe _ => Finset.sum_congr rfl fun pf _ => h pa pb pc pd pe pf
  have sum6_add : ∀ (g1 g2 : Bool → Bool → Bool → Bool → Bool → Bool → (A ⊗[K] A) ⊗[K] A),
      (∑ pa, ∑ pb, ∑ pc, ∑ pd, ∑ pe, ∑ pf, (g1 pa pb pc pd pe pf + g2 pa pb pc pd pe pf)) =
      (∑ pa, ∑ pb, ∑ pc, ∑ pd, ∑ pe, ∑ pf, g1 pa pb pc pd pe pf) +
      (∑ pa, ∑ pb, ∑ pc, ∑ pd, ∑ pe, ∑ pf, g2 pa pb pc pd pe pf) := fun _ _ => by
    simp only [Finset.sum_add_distrib]
  have sum6_smul : ∀ (r : K) (g : Bool → Bool → Bool → Bool → Bool → Bool → (A ⊗[K] A) ⊗[K] A),
      (∑ pa, ∑ pb, ∑ pc, ∑ pd, ∑ pe, ∑ pf, r • g pa pb pc pd pe pf) =
      r • (∑ pa, ∑ pb, ∑ pc, ∑ pd, ∑ pe, ∑ pf, g pa pb pc pd pe pf) := fun _ _ => by
    simp only [Finset.smul_sum]
  let mulR (a b c : A) : ((A ⊗[K] A) ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) :=
    lift3 (fun d e f => step a b c d e f)
      (fun _ _ _ _ => by
        dsimp only [step]; rw [← sum6_add]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
        rw [map_add, mul_add, tmul3, TensorProduct.add_tmul, TensorProduct.add_tmul, zsmul_add]; rfl)
      (fun _ _ _ _ => by
        dsimp only [step]; rw [← sum6_smul]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
        rw [map_smul, mul_smul_comm, tmul3, h1, hsmul]; rfl)
      (fun _ _ _ _ => by
        dsimp only [step]; rw [← sum6_add]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
        rw [map_add, mul_add, tmul3, TensorProduct.tmul_add, TensorProduct.add_tmul, zsmul_add]; rfl)
      (fun _ _ _ _ => by
        dsimp only [step]; rw [← sum6_smul]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
        rw [map_smul, mul_smul_comm, tmul3, h2, hsmul]; rfl)
      (fun _ _ _ _ => by
        dsimp only [step]; rw [← sum6_add]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
        rw [map_add, mul_add, tmul3, TensorProduct.tmul_add, zsmul_add]; rfl)
      (fun _ _ _ _ => by
        dsimp only [step]; rw [← sum6_smul]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
        rw [map_smul, mul_smul_comm, tmul3, h3, hsmul]; rfl)
  have hmulR : ∀ a b c d e f, mulR a b c ((d ⊗ₜ[K] e) ⊗ₜ[K] f) = step a b c d e f :=
    fun _ _ _ _ _ _ => by simp only [mulR, lift3, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  lift3 mulR
    (fun _ _ _ _ => TensorProduct.ext' fun de _ =>
      TensorProduct.induction_on de
        (by simp only [TensorProduct.zero_tmul, map_zero])
        (fun _ _ => by
          rw [LinearMap.add_apply, hmulR, hmulR, hmulR]
          dsimp only [step]; rw [← sum6_add]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
          rw [map_add, add_mul, tmul3, TensorProduct.add_tmul, TensorProduct.add_tmul, zsmul_add]; rfl)
        (fun _ _ hx hy => by simp only [TensorProduct.add_tmul, map_add, hx, hy]))
    (fun _ _ _ _ => TensorProduct.ext' fun de _ =>
      TensorProduct.induction_on de
        (by simp only [TensorProduct.zero_tmul, map_zero])
        (fun _ _ => by
          rw [LinearMap.smul_apply, hmulR, hmulR]
          dsimp only [step]; rw [← sum6_smul]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
          rw [map_smul, smul_mul_assoc, tmul3, h1, hsmul]; rfl)
        (fun _ _ hx hy => by simp only [TensorProduct.add_tmul, map_add, hx, hy]))
    (fun _ _ _ _ => TensorProduct.ext' fun de _ =>
      TensorProduct.induction_on de
        (by simp only [TensorProduct.zero_tmul, map_zero])
        (fun _ _ => by
          rw [LinearMap.add_apply, hmulR, hmulR, hmulR]
          dsimp only [step]; rw [← sum6_add]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
          rw [map_add, add_mul, tmul3, TensorProduct.tmul_add, TensorProduct.add_tmul, zsmul_add]; rfl)
        (fun _ _ hx hy => by simp only [TensorProduct.add_tmul, map_add, hx, hy]))
    (fun _ _ _ _ => TensorProduct.ext' fun de _ =>
      TensorProduct.induction_on de
        (by simp only [TensorProduct.zero_tmul, map_zero])
        (fun _ _ => by
          rw [LinearMap.smul_apply, hmulR, hmulR]
          dsimp only [step]; rw [← sum6_smul]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
          rw [map_smul, smul_mul_assoc, tmul3, h2, hsmul]; rfl)
        (fun _ _ hx hy => by simp only [TensorProduct.add_tmul, map_add, hx, hy]))
    (fun _ _ _ _ => TensorProduct.ext' fun de _ =>
      TensorProduct.induction_on de
        (by simp only [TensorProduct.zero_tmul, map_zero])
        (fun _ _ => by
          rw [LinearMap.add_apply, hmulR, hmulR, hmulR]
          dsimp only [step]; rw [← sum6_add]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
          rw [map_add, add_mul, tmul3, TensorProduct.tmul_add, zsmul_add]; rfl)
        (fun _ _ hx hy => by simp only [TensorProduct.add_tmul, map_add, hx, hy]))
    (fun _ _ _ _ => TensorProduct.ext' fun de _ =>
      TensorProduct.induction_on de
        (by simp only [TensorProduct.zero_tmul, map_zero])
        (fun _ _ => by
          rw [LinearMap.smul_apply, hmulR, hmulR]
          dsimp only [step]; rw [← sum6_smul]; refine s6_add _ _ fun _ _ _ _ _ _ => ?_
          rw [map_smul, smul_mul_assoc, tmul3, h3, hsmul]; rfl)
        (fun _ _ hx hy => by simp only [TensorProduct.add_tmul, map_add, hx, hy]))

/-- Graded commutator (supercommutator) on `A ⊗[K] A ⊗[K] A`. -/
noncomputable def SuperAlg.sbr3 {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) :
    ((A ⊗[K] A) ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) :=
  LinearMap.mk₂ K
    (fun X Y =>
      (S.mul3 (S.proj3 false X) (S.proj3 false Y) - S.mul3 (S.proj3 false Y) (S.proj3 false X)) +
      (S.mul3 (S.proj3 false X) (S.proj3 true Y) - S.mul3 (S.proj3 true Y) (S.proj3 false X)) +
      (S.mul3 (S.proj3 true X) (S.proj3 false Y) - S.mul3 (S.proj3 false Y) (S.proj3 true X)) +
      (S.mul3 (S.proj3 true X) (S.proj3 true Y) + S.mul3 (S.proj3 true Y) (S.proj3 true X)))
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ => by
      simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ => by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ => by
      simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])

/-- Embedding `r ↦ r_{12} = r ⊗ 1`. -/
noncomputable def embed12 {K A : Type} [CommRing K] [Ring A] [Algebra K A] :
    (A ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun a b => tmul3 a b 1)
    (fun _ _ _ => by simp only [tmul3, TensorProduct.add_tmul])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.smul_tmul'])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_smul, TensorProduct.smul_tmul']))

/-- Embedding `r ↦ r_{13}`. -/
noncomputable def embed13 {K A : Type} [CommRing K] [Ring A] [Algebra K A] :
    (A ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun a b => tmul3 a 1 b)
    (fun _ _ _ => by simp only [tmul3, TensorProduct.add_tmul])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.smul_tmul'])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_add])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_smul]))

/-- Embedding `r ↦ r_{23} = 1 ⊗ r`. -/
noncomputable def embed23 {K A : Type} [CommRing K] [Ring A] [Algebra K A] :
    (A ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun a b => tmul3 1 a b)
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_add, TensorProduct.add_tmul])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_add])
    (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_smul]))

/-- The super classical Yang–Baxter tensor `[r_{12}, r_{13}] + [r_{12}, r_{23}] + [r_{13}, r_{23}]`
evaluated in `A ⊗[K] A ⊗[K] A`. -/
noncomputable def SuperAlg.superCYBE {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (r : A ⊗[K] A) : (A ⊗[K] A) ⊗[K] A :=
  S.sbr3 (embed12 r) (embed13 r) + S.sbr3 (embed12 r) (embed23 r) + S.sbr3 (embed13 r) (embed23 r)

/-- Ordinary (ungraded) CYBE tensor formed from any bilinear bracket `br` with all Koszul signs `1`. -/
noncomputable def bracketCYBE {K A : Type} [CommRing K] [AddCommGroup A] [Module K A]
    (br : A →ₗ[K] A →ₗ[K] A) (r : A ⊗[K] A) : (A ⊗[K] A) ⊗[K] A :=
  let b1213 : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
    lift2
      (fun a b => lift2 (fun d e => tmul3 (br a d) b e)
        (fun _ _ _ => by simp only [tmul3, map_add, TensorProduct.add_tmul])
        (fun _ _ _ => by simp only [tmul3, map_smul, TensorProduct.smul_tmul'])
        (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_add])
        (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_smul]))
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul',
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, TensorProduct.tmul_add, TensorProduct.add_tmul,
          LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply])
  let b1223 : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
    lift2
      (fun a b => lift2 (fun d e => tmul3 a (br b d) e)
        (fun _ _ _ => by simp only [tmul3, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul])
        (fun _ _ _ => by simp only [tmul3, map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
        (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_add])
        (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_smul]))
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, TensorProduct.add_tmul, LinearMap.add_apply,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, TensorProduct.smul_tmul', LinearMap.smul_apply,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, map_add, LinearMap.add_apply, TensorProduct.tmul_add,
          TensorProduct.add_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', TensorProduct.lift.tmul, LinearMap.mk₂_apply])
  let b1323 : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
    lift2
      (fun a b => lift2 (fun d e => tmul3 a d (br b e))
        (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_add, TensorProduct.add_tmul])
        (fun _ _ _ => by simp only [tmul3, TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
        (fun _ _ _ => by simp only [tmul3, map_add, TensorProduct.tmul_add])
        (fun _ _ _ => by simp only [tmul3, map_smul, TensorProduct.tmul_smul]))
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, TensorProduct.add_tmul, LinearMap.add_apply,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, TensorProduct.smul_tmul', LinearMap.smul_apply,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, map_add, LinearMap.add_apply, TensorProduct.tmul_add,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
      (fun _ _ _ => TensorProduct.ext' fun _ _ => by
        simp only [lift2, tmul3, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply])
  b1213 r r + b1223 r r + b1323 r r

/-- Graded flip `a ⊗ b ↦ (-1)^(|a||b|) b ⊗ a`. -/
noncomputable def SuperAlg.superFlip {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun a b => ∑ pa : Bool, ∑ pb : Bool, ksign pa pb • (S.proj pb b ⊗ₜ[K] S.proj pa a))
    (fun _ _ _ => by simp only [map_add, TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul, TensorProduct.tmul_smul, smul_comm _ (ksign _ _), Finset.smul_sum])
    (fun _ _ _ => by simp only [map_add, TensorProduct.add_tmul, smul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul, TensorProduct.smul_tmul', smul_comm _ (ksign _ _), Finset.smul_sum]))

/-- Ordinary ungraded flip `a ⊗ b ↦ b ⊗ a`. -/
noncomputable def ordFlip {K A : Type} [CommRing K] [AddCommGroup A] [Module K A] :
    (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun a b => b ⊗ₜ[K] a)
    (fun _ _ _ => by simp only [TensorProduct.tmul_add])
    (fun _ _ _ => by simp only [TensorProduct.tmul_smul])
    (fun _ _ _ => by simp only [TensorProduct.add_tmul])
    (fun _ _ _ => by simp only [TensorProduct.smul_tmul']))

/-- Standard Lie superalgebra over a commutative ring `K`. -/
structure LieSuperAlg (K g : Type) [CommRing K] [AddCommGroup g] [Module K g] where
  even : Submodule K g
  odd : Submodule K g
  isCompl : IsCompl even odd
  br : g →ₗ[K] g →ₗ[K] g
  br_mem : ∀ (p q : Bool) {x y : g},
    x ∈ (if p then odd else even) → y ∈ (if q then odd else even) →
    br x y ∈ (if xor p q then odd else even)
  br_skew : ∀ (p q : Bool) {x y : g},
    x ∈ (if p then odd else even) → y ∈ (if q then odd else even) →
    br x y = -(ksign p q • br y x)
  br_jacobi : ∀ (p q r : Bool) {x y z : g},
    x ∈ (if p then odd else even) → y ∈ (if q then odd else even) → z ∈ (if r then odd else even) →
    br x (br y z) = br (br x y) z + ksign p q • br y (br x z)

/-- The concrete `1|1` supermatrix algebra `gl(1|1) = M_{1|1}(ℤ)`. -/
def gl11 : SuperAlg ℤ (Matrix (Fin 2) (Fin 2) ℤ) where
  even :=
    { carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
      add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨by simp [a, c], by simp [b, d]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r _ ⟨a, b⟩ => ⟨by simp [a], by simp [b]⟩ }
  odd :=
    { carrier := {M | M 0 0 = 0 ∧ M 1 1 = 0}
      add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨by simp [a, c], by simp [b, d]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r _ ⟨a, b⟩ => ⟨by simp [a], by simp [b]⟩ }
  isCompl := by
    refine ⟨Submodule.disjoint_def.mpr fun M ⟨h01, h10⟩ ⟨h00, h11⟩ => ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun M _ => ?_)⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp_all
    · refine Submodule.mem_sup.mpr
        ⟨!![M 0 0, 0; 0, M 1 1], ⟨rfl, rfl⟩, !![0, M 0 1; M 1 0, 0], ⟨rfl, rfl⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
  one_mem := ⟨rfl, rfl⟩
  mul_mem := by
    intro p q x y hx hy
    cases p <;> cases q
    · exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.1],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.2, hy.2]⟩
    · exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.1],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.2, hy.2]⟩
    · exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.2],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.2, hy.1]⟩
    · exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.2],
        by simp [Matrix.mul_apply, Fin.sum_univ_two, hx.2, hy.1]⟩

/-- Complete answer to MO 249475: general Koszul triple-tensor supercommutator formula,
Lie-superalgebra axioms for `sbr3`, exact CYBE term reductions (including compatibility with
every superalgebra realization of any Lie superalgebra), reduction to ordinary CYBE in the
purely even case, and four explicit separation witnesses on `gl(1|1) = M_{1|1}(ℤ)`. -/
theorem main :
    (∀ (K A : Type) [CommRing K] [Ring A] [Algebra K A] (S : SuperAlg K A),
      (∀ (pa pb pc pd pe pf : Bool) {a b c d e f : A},
        a ∈ S.part pa → b ∈ S.part pb → c ∈ S.part pc →
        d ∈ S.part pd → e ∈ S.part pe → f ∈ S.part pf →
        S.mul3 (tmul3 a b c) (tmul3 d e f) =
          (ksign pb pd * ksign pc pd * ksign pc pe) • tmul3 (a * d) (b * e) (c * f) ∧
        S.sbr3 (tmul3 a b c) (tmul3 d e f) =
          (ksign pb pd * ksign pc pd * ksign pc pe) •
            (tmul3 (a * d) (b * e) (c * f) -
              (ksign pa pd * ksign pb pe * ksign pc pf) • tmul3 (d * a) (e * b) (f * c))) ∧
      (∀ (p q : Bool) {X Y : (A ⊗[K] A) ⊗[K] A},
        S.proj3 p X = X → S.proj3 q Y = Y →
        S.proj3 (xor p q) (S.sbr3 X Y) = S.sbr3 X Y ∧
        S.sbr3 X Y = -(ksign p q • S.sbr3 Y X)) ∧
      (∀ (p q r : Bool) {X Y Z : (A ⊗[K] A) ⊗[K] A},
        S.proj3 p X = X → S.proj3 q Y = Y → S.proj3 r Z = Z →
        S.sbr3 X (S.sbr3 Y Z) = S.sbr3 (S.sbr3 X Y) Z + ksign p q • S.sbr3 Y (S.sbr3 X Z)) ∧
      (∀ (pa pb pd pe : Bool) {a b d e : A},
        a ∈ S.part pa → b ∈ S.part pb → d ∈ S.part pd → e ∈ S.part pe →
        S.sbr3 (embed12 (a ⊗ₜ[K] b)) (embed13 (d ⊗ₜ[K] e)) =
          ksign pb pd • tmul3 (S.sbr a d) b e ∧
        S.sbr3 (embed12 (a ⊗ₜ[K] b)) (embed23 (d ⊗ₜ[K] e)) =
          tmul3 a (S.sbr b d) e ∧
        S.sbr3 (embed13 (a ⊗ₜ[K] b)) (embed23 (d ⊗ₜ[K] e)) =
          ksign pb pd • tmul3 a d (S.sbr b e)) ∧
      (S.odd = ⊥ → ∀ r : A ⊗[K] A,
        S.superFlip r = ordFlip r ∧ S.superCYBE r = bracketCYBE (ordBr (K := K)) r)) ∧
    (∀ (K g U : Type) [CommRing K] [AddCommGroup g] [Module K g] [Ring U] [Algebra K U]
      (L : LieSuperAlg K g) (S : SuperAlg K U) (ι : g →ₗ[K] U),
      (∀ p : Bool, ∀ {x : g}, x ∈ (if p then L.odd else L.even) → ι x ∈ S.part p) →
      (∀ x y : g, S.sbr (ι x) (ι y) = ι (L.br x y)) →
      ∀ (pa pb pd pe : Bool) {a b d e : g},
        a ∈ (if pa then L.odd else L.even) → b ∈ (if pb then L.odd else L.even) →
        d ∈ (if pd then L.odd else L.even) → e ∈ (if pe then L.odd else L.even) →
        S.sbr3 (embed12 (ι a ⊗ₜ[K] ι b)) (embed13 (ι d ⊗ₜ[K] ι e)) =
          ksign pb pd • tmul3 (ι (L.br a d)) (ι b) (ι e) ∧
        S.sbr3 (embed12 (ι a ⊗ₜ[K] ι b)) (embed23 (ι d ⊗ₜ[K] ι e)) =
          tmul3 (ι a) (ι (L.br b d)) (ι e) ∧
        S.sbr3 (embed13 (ι a ⊗ₜ[K] ι b)) (embed23 (ι d ⊗ₜ[K] ι e)) =
          ksign pb pd • tmul3 (ι a) (ι d) (ι (L.br b e))) ∧
    (let I : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]
     let H : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
     let E : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
     let F : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
     let r1 := E ⊗ₜ[ℤ] F - H ⊗ₜ[ℤ] I
     let r2 := E ⊗ₜ[ℤ] F - H ⊗ₜ[ℤ] I + H ⊗ₜ[ℤ] H
     let r3 := H ⊗ₜ[ℤ] E + E ⊗ₜ[ℤ] H
     let r4 := E ⊗ₜ[ℤ] F - F ⊗ₜ[ℤ] E
     (gl11.superCYBE r1 = 0 ∧ bracketCYBE (ordBr (K := ℤ)) r1 ≠ 0) ∧
     (bracketCYBE (ordBr (K := ℤ)) r2 = 0 ∧ gl11.superCYBE r2 ≠ 0) ∧
     (gl11.superCYBE r3 = 0 ∧ bracketCYBE gl11.sbr r3 ≠ 0) ∧
     (gl11.superFlip r4 = r4 ∧ ordFlip r4 = -r4 ∧ gl11.superCYBE r4 ≠ bracketCYBE gl11.sbr r4)) := by
  sorry

end OMA.S_mo_249475_c2
