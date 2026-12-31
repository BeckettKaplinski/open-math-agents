-- corrects: arxiv-2503.04255
import Mathlib

/-!
# Explicit construction of orthonormal vector-valued wavelet bases in `L²(ℝ, ℝᵐ)` and `L²(ℝ², ℝ²)`

Source: https://arxiv.org/abs/2503.04255
Hicham Tarif and Nadir Maaroufi, *A Constructive Approach for Building Wavelet Bases in
`L²(ℝᵈ, ℝᵐ)` with Optimal Properties*.
Parent formalization: `statements/arxiv-2503.04255.lean`.

The parent statement formalizes only Proposition 3.2 (a Hadamard-product Fubini identity for
separable two-component functions on `ℝ²`). This corrected edition preserves `starPair`,
`separable`, and Proposition 3.2 verbatim, and states:
1. **Proposition 3.1 (continuity)** of the matrix-valued `*`-product on `L²(ℝ, ℝ²)`:
   every column `ℓ¹`-norm of `⟨f, g⟩_*` is bounded by `4 ‖f‖₂ ‖g‖₂`.
2. **Remark 3.3 (algebraic properties)** of the general `m × m` `*`-product `starPairM`:
   transpose symmetry `⟨f, g⟩_* = ⟨g, f⟩_*ᵀ` and matrix linearity
   `⟨f, A g⟩_* = ⟨f, g⟩_* Aᵀ`.
3. **Proposition 3.4 (construction in `L²(ℝ, ℝᵐ)` for every `m ≥ 2` and VMRA with dilation
   `A = 2^m`)**: from any scalar orthonormal MRA wavelet `(φ, ψ)` in `L²(ℝ)`, the explicit
   vector functions
   `Φ_k(x) = (φ(x - k), ψ(x - k), ..., 2^{(m-2)/2} ψ(2^{m-2} x - k))ᵀ` and
   `Ψ_{q,k}(x) = (2^{(qm+m-1)/2} ψ(2^{qm+m-1} x - k), ..., 2^{(qm+2m-2)/2} ψ(2^{qm+2m-2} x - k))ᵀ`
   (indexed by `q ∈ ℕ, k ∈ ℤ`, fixing the proof's index slip `2ℕ + 1` to `2ℕ` for `m = 2` and
   keeping unit-step shifts `- k` in each coordinate so no odd shifts are omitted) satisfy exact
   matrix orthonormality (`⟨Φ_k, Φ_{k'}⟩_* = δ_{k,k'} I_m`, `⟨Φ_k, Ψ_{q,k'}⟩_* = 0`,
   `⟨Ψ_{q,k}, Ψ_{q',k'}⟩_* = δ_{q,q'} δ_{k,k'} I_m`), admit unique `L²`-convergent matrix
   expansions `f = ∑_k C_k Φ_k + ∑_{q,k} C_{q,k} Ψ_{q,k}` with `C_k = ⟨f, Φ_k⟩_*` and
   `C_{q,k} = ⟨f, Ψ_{q,k}⟩_*`, and generate a VMRA with dilation `A = 2^m` (`V_j ≤ V_{j+1}`,
   `⋂_j V_j = {0}`, `⋃_j V_j` dense, dilation invariance, scaled shift invariance
   `h ∈ V_j ↔ h(· - k 2^{-mj}) ∈ V_j` — and integer shift invariance for `j ≥ 0` —
   `W_0 ⊥ V_0` under `⟨·, ·⟩_*`, and `(V_0 ⊔ W_0)` dense in `V_1`).
4. **Unconditional instantiation via the Haar MRA** (`haarPhi = 1_{[0,1)}`,
   `haarPsi = 1_{[0,1/2)} - 1_{[1/2,1)}`), proving `IsScalarMRA haarPhi haarPsi` unconditionally
   so Proposition 3.4 yields a concrete compactly supported orthonormal vector-valued wavelet
   basis in `L²(ℝ, ℝᵐ)` for every `m ≥ 2`.
5. **Corollary 5.2 (2D construction in `L²(ℝ², ℝ²)` via Hadamard products)**: from any
   two-component orthonormal wavelet family on `ℝ`, the eight paired families
   `Φ¹, Φ², Ψ¹, ..., Ψ⁶` on `ℝ²` satisfy exact `2 × 2` matrix orthonormality (using
   `I_2 ⊙ antiDiag = 0`).

Not covered: the general `d`-dimensional tensor-product partition Theorem 5.1 for `d ≥ 3` or
`m ≥ 3`, smooth/high-regularity scalar wavelets such as Daubechies wavelets (beyond the general
conditional Proposition 3.4 and the Haar instantiation), and the equivalence `(2) ↔ (3)` of
Corollary 3.5 with general multiwavelets.

Credit: @yhay81
-/

open MeasureTheory

namespace OMA.S_arxiv_2503_04255_c2

noncomputable def starPair {X : Type*} [MeasureSpace X]
    (f g : Fin 2 → X → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ x, f i x * g j x

def separable (f g : Fin 2 → ℝ → ℝ) (i : Fin 2) (z : ℝ × ℝ) : ℝ :=
  f i z.1 * g i z.2

/-- General `m × m` matrix-valued inner product `⟨f, g⟩_*` on `X`. -/
noncomputable def starPairM {m : ℕ} {X : Type*} [MeasureSpace X]
    (f g : Fin m → X → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∫ x, f i x * g j x

/-- Apply an `m × m` real matrix pointwise to an `m`-component function. -/
def matApply {m : ℕ} {X : Type*} (A : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin m → X → ℝ) : Fin m → X → ℝ :=
  fun i x => ∑ k : Fin m, A i k * g k x

/-- Total embedding into `L²(ℝ)` (`0` if the function is not in `L²`). -/
noncomputable def toLp2 (f : ℝ → ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  by
    classical
    exact if h : MemLp f 2 (volume : Measure ℝ) then h.toLp f else 0

/-- Dyadic dilation and translation `2^{j/2} f(2^j x - k)`. -/
noncomputable def dilate (j k : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) / 2) * f ((2 : ℝ) ^ j * x - (k : ℝ))

/-- Closed linear span of `{2^{j/2} φ(2^j · - k) : k ∈ ℤ}` in `L²(ℝ)`. -/
noncomputable def mraV (φ : ℝ → ℝ) (j : ℤ) : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℝ (Set.range fun k : ℤ => toLp2 (dilate j k φ))).topologicalClosure

/-- Closed linear span of `{2^{j/2} ψ(2^j · - k) : k ∈ ℤ}` in `L²(ℝ)`. -/
noncomputable def mraW (ψ : ℝ → ℝ) (j : ℤ) : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℝ (Set.range fun k : ℤ => toLp2 (dilate j k ψ))).topologicalClosure

/-- Scalar orthonormal MRA wavelet axioms in `L²(ℝ)`. -/
structure IsScalarMRA (φ ψ : ℝ → ℝ) : Prop where
  memLp_phi : MemLp φ 2 (volume : Measure ℝ)
  memLp_psi : MemLp ψ 2 (volume : Measure ℝ)
  ortho_phi : ∀ k k' : ℤ,
    ∫ x : ℝ, dilate 0 k φ x * dilate 0 k' φ x = if k = k' then 1 else 0
  ortho_phi_psi : ∀ (k : ℤ) (j : ℕ) (k' : ℤ),
    ∫ x : ℝ, dilate 0 k φ x * dilate j k' ψ x = 0
  ortho_psi : ∀ (j : ℕ) (k : ℤ) (j' : ℕ) (k' : ℤ),
    ∫ x : ℝ, dilate j k ψ x * dilate j' k' ψ x = if j = j' ∧ k = k' then 1 else 0
  mra_mono : ∀ j : ℤ, mraV φ j ≤ mraV φ (j + 1)
  mra_iInf : ∀ f : Lp ℝ 2 (volume : Measure ℝ), (∀ j : ℤ, f ∈ mraV φ j) → f = 0
  mra_dense : (⨆ j : ℤ, mraV φ j).topologicalClosure = ⊤
  mra_split : ∀ j : ℤ, (mraV φ j ⊔ mraW ψ j).topologicalClosure = mraV φ (j + 1)
  complete : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
    HasSum (fun s : ℤ ⊕ (ℕ × ℤ) =>
      match s with
      | .inl k => (∫ x : ℝ, f x * dilate 0 k φ x) • toLp2 (dilate 0 k φ)
      | .inr (j, k) => (∫ x : ℝ, f x * dilate j k ψ x) • toLp2 (dilate j k ψ)) f

/-- Vector scaling function `Φ_k(x) = (φ(x - k), ψ(x - k), ..., 2^{(m-2)/2} ψ(2^{m-2} x - k))ᵀ`. -/
noncomputable def vecPhi (m : ℕ) (φ ψ : ℝ → ℝ) (k : ℤ) : Fin m → ℝ → ℝ :=
  fun i => if i.val = 0 then dilate 0 k φ else dilate ((i.val - 1 : ℕ) : ℤ) k ψ

/-- Vector mother wavelet `Ψ_{q,k}` at block scale `q ∈ ℕ` and shift `k ∈ ℤ`:
component `i` is `2^{(qm + m - 1 + i)/2} ψ(2^{qm + m - 1 + i} x - k)`. -/
noncomputable def vecPsi (m : ℕ) (ψ : ℝ → ℝ) (q : ℕ) (k : ℤ) : Fin m → ℝ → ℝ :=
  fun i => dilate ((q * m + (m - 1) + i.val : ℕ) : ℤ) k ψ

/-- Closed `M_{m×m}`-span of `{Φ_k}` dilated by `A^j = 2^{mj}` in `L²(ℝ, ℝᵐ)`. -/
noncomputable def vmraV (m : ℕ) (φ ψ : ℝ → ℝ) (j : ℤ) :
    Submodule ℝ (Fin m → Lp ℝ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℝ {h | ∃ (C : Matrix (Fin m) (Fin m) ℝ) (k : ℤ),
    ∀ r : Fin m, h r = toLp2 (fun x =>
      (2 : ℝ) ^ (((m : ℝ) * (j : ℝ)) / 2) *
        matApply C (vecPhi m φ ψ k) r ((2 : ℝ) ^ ((m : ℤ) * j) * x))}).topologicalClosure

/-- Closed `M_{m×m}`-span of `{Ψ_{0,k}}` in `L²(ℝ, ℝᵐ)`. -/
noncomputable def vmraW0 (m : ℕ) (ψ : ℝ → ℝ) :
    Submodule ℝ (Fin m → Lp ℝ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℝ {h | ∃ (C : Matrix (Fin m) (Fin m) ℝ) (k : ℤ),
    ∀ r : Fin m, h r = toLp2 (matApply C (vecPsi m ψ 0 k) r)}).topologicalClosure

/-- The Haar scaling function `1_{[0, 1)}`. -/
noncomputable def haarPhi (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 then 1 else 0

/-- The Haar mother wavelet `1_{[0, 1/2)} - 1_{[1/2, 1)}`. -/
noncomputable def haarPsi (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 / 2 then 1 else if 1 / 2 ≤ x ∧ x < 1 then -1 else 0

/-- The eight 2D paired families `Φ¹, Φ², Ψ¹, ..., Ψ⁶` of Corollary 5.2. -/
def pair2D (u v : Fin 2 → ℝ → ℝ) (swapSecond : Bool) : Fin 2 → ℝ × ℝ → ℝ :=
  fun i z => u i z.1 * v (if swapSecond then 1 - i else i) z.2

theorem main :
    /- (0) Parent Proposition 3.2 verbatim -/
    (∀ (f g r u : Fin 2 → Lp ℝ 2 (volume : Measure ℝ)),
      starPair (separable (fun i => f i) (fun i => g i))
          (separable (fun i => r i) (fun i => u i)) =
        (starPair (fun i => f i) (fun i => r i)).hadamard
          (starPair (fun i => g i) (fun i => u i))) ∧
    /- (1) Proposition 3.1: continuity of `starPair` -/
    (∀ (f g : Fin 2 → Lp ℝ 2 (volume : Measure ℝ)) (j : Fin 2),
      ∑ i : Fin 2, |starPair (fun a => f a) (fun b => g b) i j| ≤
        4 * Real.sqrt (∑ i : Fin 2, ‖f i‖ ^ 2) * Real.sqrt (∑ i : Fin 2, ‖g i‖ ^ 2)) ∧
    /- (2) Remark 3.3: transpose symmetry and matrix linearity for all `m` -/
    (∀ (m : ℕ) (f g : Fin m → Lp ℝ 2 (volume : Measure ℝ)) (A : Matrix (Fin m) (Fin m) ℝ),
      starPairM (fun i => f i) (fun j => g j) =
        Matrix.transpose (starPairM (fun i => g i) (fun j => f j)) ∧
      starPairM (fun i => f i) (matApply A (fun j => g j)) =
        starPairM (fun i => f i) (fun j => g j) * Matrix.transpose A) ∧
    /- (3) Proposition 3.4: construction and VMRA in `L²(ℝ, ℝᵐ)` for every `m ≥ 2` -/
    (∀ (m : ℕ), 2 ≤ m → ∀ (φ ψ : ℝ → ℝ), IsScalarMRA φ ψ →
      (∀ k : ℤ, ∀ i : Fin m, MemLp (vecPhi m φ ψ k i) 2 (volume : Measure ℝ)) ∧
      (∀ (q : ℕ) (k : ℤ) (i : Fin m), MemLp (vecPsi m ψ q k i) 2 (volume : Measure ℝ)) ∧
      (∀ k k' : ℤ, starPairM (vecPhi m φ ψ k) (vecPhi m φ ψ k') =
        if k = k' then 1 else 0) ∧
      (∀ (k : ℤ) (q : ℕ) (k' : ℤ), starPairM (vecPhi m φ ψ k) (vecPsi m ψ q k') = 0) ∧
      (∀ (q : ℕ) (k : ℤ) (q' : ℕ) (k' : ℤ),
        starPairM (vecPsi m ψ q k) (vecPsi m ψ q' k') =
          if q = q' ∧ k = k' then 1 else 0) ∧
      (∀ f : Fin m → Lp ℝ 2 (volume : Measure ℝ),
        let C : ℤ → Matrix (Fin m) (Fin m) ℝ := fun k => starPairM (fun r => f r) (vecPhi m φ ψ k)
        let D : ℕ × ℤ → Matrix (Fin m) (Fin m) ℝ :=
          fun p => starPairM (fun r => f r) (vecPsi m ψ p.1 p.2)
        (∀ r : Fin m, HasSum (fun s : ℤ ⊕ (ℕ × ℤ) =>
          match s with
          | .inl k => toLp2 (matApply (C k) (vecPhi m φ ψ k) r)
          | .inr p => toLp2 (matApply (D p) (vecPsi m ψ p.1 p.2) r)) (f r)) ∧
        (∀ (C' : ℤ → Matrix (Fin m) (Fin m) ℝ) (D' : ℕ × ℤ → Matrix (Fin m) (Fin m) ℝ),
          (∀ r : Fin m, HasSum (fun s : ℤ ⊕ (ℕ × ℤ) =>
            match s with
            | .inl k => toLp2 (matApply (C' k) (vecPhi m φ ψ k) r)
            | .inr p => toLp2 (matApply (D' p) (vecPsi m ψ p.1 p.2) r)) (f r)) →
          C' = C ∧ D' = D)) ∧
      (∀ j : ℤ, vmraV m φ ψ j ≤ vmraV m φ ψ (j + 1)) ∧
      (∀ f : Fin m → Lp ℝ 2 (volume : Measure ℝ), (∀ j : ℤ, f ∈ vmraV m φ ψ j) → f = 0) ∧
      ((⨆ j : ℤ, vmraV m φ ψ j).topologicalClosure = ⊤) ∧
      (∀ (j : ℤ) (f : Fin m → Lp ℝ 2 (volume : Measure ℝ)),
        f ∈ vmraV m φ ψ j ↔
          (fun r => toLp2 (fun x => f r ((2 : ℝ) ^ m * x))) ∈ vmraV m φ ψ (j + 1)) ∧
      (∀ (j k : ℤ) (f : Fin m → Lp ℝ 2 (volume : Measure ℝ)),
        f ∈ vmraV m φ ψ j ↔
          (fun r => toLp2 (fun x => f r (x - (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ) * j)))) ∈
            vmraV m φ ψ j) ∧
      (∀ f ∈ vmraV m φ ψ 0, ∀ g ∈ vmraW0 m ψ,
        starPairM (fun r => f r) (fun r => g r) = 0) ∧
      ((vmraV m φ ψ 0 ⊔ vmraW0 m ψ).topologicalClosure = vmraV m φ ψ 1)) ∧
    /- (4) Unconditional Haar MRA instantiation -/
    IsScalarMRA haarPhi haarPsi ∧
    /- (5) Corollary 5.2: exact 2 × 2 matrix orthonormality on `L²(ℝ², ℝ²)` -/
    (∀ (φ0 : ℤ → Fin 2 → ℝ → ℝ) (ψ1 : ℕ → ℤ → Fin 2 → ℝ → ℝ),
      (∀ k i, MemLp (φ0 k i) 2 (volume : Measure ℝ)) →
      (∀ j k i, MemLp (ψ1 j k i) 2 (volume : Measure ℝ)) →
      (∀ k k', starPairM (φ0 k) (φ0 k') = if k = k' then 1 else 0) →
      (∀ k j k', starPairM (φ0 k) (ψ1 j k') = 0) →
      (∀ j k j' k', starPairM (ψ1 j k) (ψ1 j' k') = if j = j' ∧ k = k' then 1 else 0) →
      (∀ (k k' : ℤ × ℤ) (b b' : Bool),
        starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (φ0 k'.1) (φ0 k'.2) b') =
          if k = k' ∧ b = b' then 1 else 0) ∧
      (∀ (k : ℤ × ℤ) (b : Bool) (j' : ℕ) (k' : ℤ × ℤ) (b' : Bool),
        starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (φ0 k'.1) (ψ1 j' k'.2) b') = 0 ∧
        starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (φ0 k'.2) b') = 0 ∧
        starPairM (pair2D (φ0 k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') = 0) ∧
      (∀ (j j' : ℕ) (k k' : ℤ × ℤ) (b b' : Bool),
        starPairM (pair2D (φ0 k.1) (ψ1 j k.2) b) (pair2D (φ0 k'.1) (ψ1 j' k'.2) b') =
          (if j = j' ∧ k = k' ∧ b = b' then 1 else 0) ∧
        starPairM (pair2D (ψ1 j k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (φ0 k'.2) b') =
          (if j = j' ∧ k = k' ∧ b = b' then 1 else 0) ∧
        starPairM (pair2D (ψ1 j k.1) (ψ1 j k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') =
          (if j = j' ∧ k = k' ∧ b = b' then 1 else 0) ∧
        starPairM (pair2D (φ0 k.1) (ψ1 j k.2) b) (pair2D (ψ1 j' k'.1) (φ0 k'.2) b') = 0 ∧
        starPairM (pair2D (φ0 k.1) (ψ1 j k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') = 0 ∧
        starPairM (pair2D (ψ1 j k.1) (φ0 k.2) b) (pair2D (ψ1 j' k'.1) (ψ1 j' k'.2) b') = 0)) := by
  sorry

end OMA.S_arxiv_2503_04255_c2
