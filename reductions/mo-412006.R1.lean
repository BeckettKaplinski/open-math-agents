import OMAStatements.S_mo_412006

-- Reduction mo-412006.R1 of Nash embedding for 3 manifolds
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_412006_R1

open scoped Manifold ContDiff
open Set Filter Topology Function Manifold

/-
The geometric inputs below are open in this reduction. The construction of
signed frames is suggested by Hass and Hughes, Immersions of surfaces in
3-manifolds, Lemma 1.3. The model, transfer and perturbation questions are
motivated by Yang and Wang, hexagon:2610.00690v1, Sections 3 to 8. Their
parallelizability assumption is absent here. Simultaneous conjugation of
three phases and reversal of a unit vector in four-space encode the twist.

The proof below constructs a single limit by separating successively larger
compact sets of pairs. A shrinking error budget protects earlier separations.
Smooth series in local coordinates give convergence of the differentials.
Decay to an omitted point makes the injection proper into punctured space.
The complement and inverse function argument for immersion uses the method
suggested by proofs/mo-368337.lean, immersionAtOfComplement_of_injective.
-/

-- A projective orthonormal coframe with a unit vector carrying its sign.
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let Q := EuclideanSpace ℝ (Fin 4)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    (G : TangentBundle (𝓡 3) M → ℝ),
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞ G →
    (∀ x : M, ∃ B : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ,
      (∀ v w, B v w = B w v) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      ∀ v, G ⟨x, v⟩ = B v v) →
    ∃ (A : ∀ x : M, TangentSpace (𝓡 3) x ≃L[ℝ] E) (q : M → Q),
    (∀ x, ‖q x‖ = 1) ∧
    (∀ x, ∃ s : M → ℝ, ∀ᶠ y in 𝓝 x, (s y = 1 ∨ s y = -1) ∧
      ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun z => s z • q z) y ∧
      ∀ i, ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
        (fun z => (⟨z, s z • (A z).symm i⟩ : TangentBundle (𝓡 3) M)) y) ∧
    ∀ x v, inner ℝ (A x v) (A x v) = G ⟨x,v⟩

-- A finite-order approximate isometry in the three Hopf directions.
-- The six columns are the three velocities and the Hessian on a two-plane.
-- One candidate for the twist uses three even and four odd output coordinates,
-- multiplying the latter by the unit quaternion r before gluing.
def H2 : Prop :=
  let Q := EuclideanSpace ℝ (Fin 4)
  let V := EuclideanSpace ℝ (Fin 7)
  ∀ n l K : ℕ, ∃ k > K,
    let Z := Fin 3 → EuclideanSpace ℂ (Fin (n+1))
    let X := fun (i : Fin 3) (z : Z) => (Pi.single i (Complex.I • z i) : Z)
    ∃ F : Q × Z → V, ContDiff ℝ ∞ F ∧
    (∀ r (z : Z), F (-r, fun i => WithLp.toLp 2 (fun j => star (z i j))) = F (r,z)) ∧
    (let D := fun i (p : Q × Z) => fderiv ℝ F p (0, X i p.2)
     let B := fun i j (p : Q × Z) => fderiv ℝ (D j) p (0, X i p.2)
     ∀ p : Q × Z, ‖p.1‖ = 1 → (∀ i, ‖p.2 i‖ = 1) →
      (∀ m ≤ l, ‖iteratedFDeriv ℝ m F p‖ ≤ (k:ℝ)^(m+1)) ∧
      (∀ i j m, m ≤ l → ‖iteratedFDeriv ℝ m (fun t =>
        inner ℝ (D i t) (D j t) - if i = j then 1 else 0) p‖ * (k:ℝ)^l ≤ 1) ∧
      ∀ c : Fin 6 → ℝ, ‖c‖ ≤ (k:ℝ)^3 *
        ‖∑ i, c i • ![D 0 p,D 1 p,D 2 p,B 0 0 p,B 0 1 p,B 1 1 p] i‖)

-- Transfer one sufficiently accurate model to an immersion. The last
-- estimates describe a uniform scale relative to the distance from zero.
def H3 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let Q := EuclideanSpace ℝ (Fin 4)
  let V := EuclideanSpace ℝ (Fin 7)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] (A : ∀ x : M, TangentSpace (𝓡 3) x ≃L[ℝ] E) (q : M → Q),
    (∀ x, ‖q x‖ = 1) →
    (∀ x, ∃ s : M → ℝ, ∀ᶠ y in 𝓝 x, (s y = 1 ∨ s y = -1) ∧
      ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun z => s z • q z) y ∧
      ∀ i, ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
        (fun z => (⟨z, s z • (A z).symm i⟩ : TangentBundle (𝓡 3) M)) y) →
    ∃ n l K : ℕ, ∀ k > K,
    let Z := Fin 3 → EuclideanSpace ℂ (Fin (n+1))
    let X := fun (i : Fin 3) (z : Z) => (Pi.single i (Complex.I • z i) : Z)
    ∀ F : Q × Z → V, ContDiff ℝ ∞ F →
    (∀ r (z : Z), F (-r, fun i => WithLp.toLp 2 (fun j => star (z i j))) = F (r,z)) →
    (let D := fun i (p : Q × Z) => fderiv ℝ F p (0, X i p.2)
     let B := fun i j (p : Q × Z) => fderiv ℝ (D j) p (0, X i p.2)
     ∀ p : Q × Z, ‖p.1‖ = 1 → (∀ i, ‖p.2 i‖ = 1) →
      (∀ m ≤ l, ‖iteratedFDeriv ℝ m F p‖ ≤ (k:ℝ)^(m+1)) ∧
      (∀ i j m, m ≤ l → ‖iteratedFDeriv ℝ m (fun t =>
        inner ℝ (D i t) (D j t) - if i = j then 1 else 0) p‖ * (k:ℝ)^l ≤ 1) ∧
      ∀ c : Fin 6 → ℝ, ‖c‖ ≤ (k:ℝ)^3 *
        ‖∑ i, c i • ![D 0 p,D 1 p,D 2 p,B 0 0 p,B 0 1 p,B 1 1 p] i‖) →
    ∃ f : M → V, ContMDiff (𝓡 3) (𝓡 7) ∞ f ∧ (∀ x, f x ≠ 0) ∧
    Tendsto f (cocompact M) (𝓝 0) ∧
    (∀ x v, ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x) (mfderiv (𝓡 3) (𝓡 7) f x v)‖ = ‖A x v‖) ∧
    (∃ C : ℕ → ℝ, ∀ x : M, ∃ a : E → M, a 0 = x ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ a ∧
      let b := f ∘ a
      let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
      let d := fun i => fderiv ℝ b 0 (e i)
      let h := fun i j => fderiv ℝ (fderiv ℝ b) 0 (e i) (e j)
      (∀ m y, ‖iteratedFDeriv ℝ m b y‖ ≤ C m * ‖f x‖) ∧
      ∀ c : Fin 6 → ℝ, ‖c‖ * ‖f x‖ ≤ C 0 * ‖∑ i, c i • ![d 0,d 1,d 2,h 0 0,h 0 1,h 1 1] i‖)

-- A single deformation should separate a compact set of distinct pairs.
-- The countably many parametrizations a have smooth local right inverses.
-- Only finitely many of their derivative bounds are imposed at a time.
def H4 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let V := EuclideanSpace ℝ (Fin 7)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] (f : M → V),
    ContMDiff (𝓡 3) (𝓡 7) ∞ f → (∀ x, f x ≠ 0) →
    Tendsto f (cocompact M) (𝓝 0) →
    (∃ C : ℕ → ℝ, ∀ x : M, ∃ a : E → M, a 0 = x ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ a ∧
      let b := f ∘ a
      let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
      let d := fun i => fderiv ℝ b 0 (e i)
      let h := fun i j => fderiv ℝ (fderiv ℝ b) 0 (e i) (e j)
      (∀ m y, ‖iteratedFDeriv ℝ m b y‖ ≤ C m * ‖f x‖) ∧
      ∀ c : Fin 6 → ℝ, ‖c‖ * ‖f x‖ ≤ C 0 * ‖∑ i, c i • ![d 0,d 1,d 2,h 0 0,h 0 1,h 1 1] i‖) →
    ∃ (S : Set (M → V)) (a : ℕ → E → M), f ∈ S ∧
      (∀ x : M, ∃ (i : ℕ) (w : M → E), ContMDiffAt (𝓡 3) (𝓡 3) ∞ w x ∧
        a i ∘ w =ᶠ[𝓝 x] id) ∧
      (∀ g ∈ S, ContMDiff (𝓡 3) (𝓡 7) ∞ g ∧
        (∀ i, ContDiff ℝ ∞ (g ∘ a i)) ∧
        (∀ x, dist (g x) (f x) ≤ ‖f x‖ / 2) ∧
        ∀ x v, ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x) (mfderiv (𝓡 3) (𝓡 7) g x v)‖ =
          ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x) (mfderiv (𝓡 3) (𝓡 7) f x v)‖) ∧
      ∀ g ∈ S, ∀ K : Set (M × M), IsCompact K → (∀ z ∈ K, z.1 ≠ z.2) →
        ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ h ∈ S,
          (∀ z ∈ K, h z.1 ≠ h z.2) ∧ (∀ x, dist (g x) (h x) ≤ ε) ∧
          ∀ i ≤ n, ∀ m ≤ n, ∀ y, ‖iteratedFDeriv ℝ m (h ∘ a i - g ∘ a i) y‖ ≤ ε

/-
Possible routes to the four inputs

1. Smooth the projective frame and orthonormalize it. The common sign line
   can be realized in the trivial rank four bundle over a three-manifold.

2. In the two-generator construction of Section 3 of Yang and Wang, try
   the real and imaginary parts of sums of distinct odd powers. Conjugation
   reverses the zero-mean orbit primitive. After exchanging two coordinates
   in the first curve, the two planar parities are (+,-) and (-,-).
   Lifting to paraboloids gives binormals of opposite relative signs.
   Try complex multiplication for their two by two mixing matrix and
   an odd-odd last curve. In the one-circle-per-factor case the integer
   matrix with diagonal 1 and off-diagonal -2 mixes the angles. Its rows
   are orthogonal, and the three rows of quadratic coefficients of the
   first two columns have determinant 108.

3. Use a bounded geometry rescaling, local phases coloured by support
   and a frequency chosen as a large power of k. The sign acts on all
   three phases by conjugation. The finite differentiability budget l is
   to absorb polynomial losses in the metric repair of Sections 4 and 8.

4. Use weighted perturbations as in Section 8.4, with derivatives controlled
   in the finitely many requested parametrizations. No condition of
   compact support is imposed on the perturbation itself.
-/

section
variable {M : Type*} [TopologicalSpace M] {Y : Type*} [TopologicalSpace Y] [T2Space Y]

lemma embedding_at_infinity [LocallyCompactSpace Y] {f : M → Y} {o : Y}
    (hc : Continuous f) (hi : Injective f) (ho : ∀ x, f x ≠ o)
    (ht : Tendsto f (cocompact M) (𝓝 o)) : IsEmbedding f := by
  let V := ({o}ᶜ : Set Y)
  have hopen : IsOpen V := isClosed_singleton.isOpen_compl
  let : LocallyCompactSpace V := hopen.locallyCompactSpace
  let g : M → V := fun x => ⟨f x, ho x⟩
  have hg : Continuous g := hc.subtype_mk _
  have hp : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hg, fun {K} hK => ?_⟩
    have hk := (hK.image (continuous_subtype_val (p := fun y => y ∈ V))).isClosed
    have hn : o ∉ Subtype.val '' K := by
      rintro ⟨x, _, hx⟩
      exact x.2 hx
    obtain ⟨L, hL, hs⟩ := mem_cocompact.mp (ht.eventually (hk.isOpen_compl.eventually_mem hn))
    apply hL.of_isClosed_subset (hK.isClosed.preimage hg)
    intro x hx
    by_contra h
    exact hs h ⟨g x, hx, rfl⟩
  have hgi : Injective g := fun _ _ h => hi (congrArg Subtype.val h)
  exact IsEmbedding.subtypeVal.comp (IsClosedEmbedding.of_continuous_injective_isClosedMap hg hgi hp.isClosedMap).isEmbedding

lemma retain_decay {V : Type} [NormedAddCommGroup V] {f g : M → V}
    (h0 : ∀ x, f x ≠ 0) (ht : Tendsto f (cocompact M) (𝓝 0))
    (h : ∀ x, dist (g x) (f x) ≤ ‖f x‖ / 2) :
    (∀ x, g x ≠ 0) ∧ Tendsto g (cocompact M) (𝓝 0) := by
  constructor
  · intro x hx
    have hp := h x
    rw [hx, dist_zero_left] at hp
    linarith [norm_pos_iff.mpr (h0 x)]
  · rw [tendsto_iff_dist_tendsto_zero]
    have hn : Tendsto (fun x => 2 * ‖f x‖) (cocompact M) (𝓝 0) := by
      simpa using ht.norm.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun x => dist_nonneg)
      (Eventually.of_forall fun x => ?_) hn
    have he := dist_triangle (g x) (f x) 0
    rw [dist_zero_right (f x)] at he
    linarith [h x, norm_nonneg (f x)]
end

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

lemma separation_margin {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {d : X → ℝ} (hd : Continuous d) (hp : ∀ x ∈ K, 0 < d x)
    {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r / 2 ∧ ∀ x ∈ K, 4 * t < d x := by
  rcases K.eq_empty_or_nonempty with he | hn
  · exact ⟨r/2, by positivity, le_rfl, by simp [he]⟩
  obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hn hd.continuousOn
  have hx' := hp x hx
  refine ⟨min (r/2) (d x/8), by positivity, min_le_left _ _, fun y hy => ?_⟩
  have hy' : d x ≤ d y := hm hy
  linarith [min_le_right (r/2) (d x/8)]

lemma diagonal_limit {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [LocallyCompactSpace M] {a : ℕ → E → M} {S : Set (M → V)} {f : M → V}
    (hf : f ∈ S) (hc : ∀ g ∈ S, Continuous g)
    (step : ∀ g ∈ S, ∀ K : Set (M × M), IsCompact K → (∀ z ∈ K, z.1 ≠ z.2) →
      ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ h ∈ S,
        (∀ z ∈ K, h z.1 ≠ h z.2) ∧ (∀ x, dist (g x) (h x) ≤ ε) ∧
        ∀ i ≤ n, ∀ m ≤ n, ∀ y, ‖iteratedFDeriv ℝ m (h ∘ a i - g ∘ a i) y‖ ≤ ε) :
    ∃ (G : ℕ → M → V) (L : M → V), (∀ n, G n ∈ S) ∧ (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (L x))) ∧
      Injective L ∧ ∀ n, ∀ i ≤ n, ∀ m ≤ n, ∀ y,
        ‖iteratedFDeriv ℝ m (G (n+1) ∘ a i - G n ∘ a i) y‖ ≤ (1/2 : ℝ)^n := by
  let U := (diagonal M)ᶜ
  have hu : IsOpen U := isClosed_diagonal.isOpen_compl
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let B := CompactExhaustion.choice U
  let K := fun n => Subtype.val '' (B n : Set U)
  have hk : ∀ n, IsCompact (K n) := fun n => (B.isCompact n).image continuous_subtype_val
  let T := S × {r : ℝ // 0 < r}
  let val : T → M → V := fun p => p.1.val
  let rad : T → ℝ := fun p => p.2.val
  have one : ∀ (n : ℕ) (p : T), ∃ q : T,
      rad q ≤ rad p / 2 ∧
      (∀ z ∈ K n, 4 * rad q < dist (val q z.1) (val q z.2)) ∧
      (∀ x, dist (val p x) (val q x) ≤ min (rad p) ((1/2 : ℝ)^n)) ∧
      ∀ i ≤ n, ∀ m ≤ n, ∀ y,
        ‖iteratedFDeriv ℝ m (val q ∘ a i - val p ∘ a i) y‖ ≤ (1/2 : ℝ)^n := by
    intro n p
    have hr : 0 < rad p := p.2.2
    obtain ⟨h, hs, hi, hv, hj⟩ := step _ p.1.2 (K n) (hk n)
      (by rintro _ ⟨z, _, rfl⟩; exact z.2) n (min (rad p) ((1/2 : ℝ)^n)) (by positivity)
    obtain ⟨t, ht, hle, hsep⟩ := separation_margin (hk n)
      (((hc _ hs).comp continuous_fst).dist ((hc _ hs).comp continuous_snd))
      (fun z hz => dist_pos.mpr (hi z hz)) hr
    exact ⟨(⟨h, hs⟩, ⟨t, ht⟩), hle, hsep, hv, fun i j m k y =>
      (hj i j m k y).trans (min_le_right _ _)⟩
  choose nextState hs using one
  let s : ℕ → T := Nat.rec (motive := fun _ => T) (⟨f,hf⟩, ⟨1, one_pos⟩) nextState
  let G := fun n => val (s n)
  have hd (n) (x : M) : dist (G n x) (G (n+1) x) ≤ min (rad (s n)) ((1/2 : ℝ)^n) :=
    (hs n (s n)).2.2.1 x
  have hconv (x : M) : ∃ y, Tendsto (fun n => G n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric (1/2 : ℝ) 1 (by norm_num)
    intro n
    rw [one_mul]
    exact (hd n x).trans (min_le_right _ _)
  choose L hL using hconv
  have htail (x : M) (n : ℕ) : dist (G n x) (L x) ≤ 2 * rad (s n) := by
    have hbound (m : ℕ) (hm : n ≤ m) :
        dist (G n x) (G m x) + 2 * rad (s m) ≤ 2 * rad (s n) := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        have hle : rad (s (m+1)) ≤ rad (s m) / 2 := (hs m (s m)).1
        linarith [dist_triangle (G n x) (G m x) (G (m+1) x),
          (hd m x).trans (min_le_left _ _)]
    apply le_of_tendsto (tendsto_const_nhds.dist (hL x))
    filter_upwards [eventually_ge_atTop n] with m hm
    have hr : 0 < rad (s m) := (s m).2.2
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * rad (s m))).trans (hbound m hm)
  refine ⟨G, L, fun n => (s n).1.2, hL, ?_, fun n => (hs n (s n)).2.2.2⟩
  intro x y hxy
  by_contra hn
  let z : U := ⟨(x,y), hn⟩
  obtain ⟨n, hm⟩ := B.exists_mem z
  have hsep : 4 * rad (s (n+1)) < dist (G (n+1) x) (G (n+1) y) :=
    (hs n (s n)).2.1 (x,y) ⟨z, hm, rfl⟩
  have hh := htail x (n+1)
  rw [hxy] at hh
  linarith [dist_triangle_right (G (n+1) x) (G (n+1) y) (L y), htail y (n+1)]

lemma smooth_limit_deriv (G : ℕ → E → V) (L : E → V)
    (hg : ∀ n, ContDiff ℝ ∞ (G n))
    (ht : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (L x)))
    (h : ∀ n, ∀ m ≤ n + 1, ∀ y, ‖iteratedFDeriv ℝ m (G (n+1) - G n) y‖ ≤ (1/2 : ℝ)^n) :
    ContDiff ℝ ∞ L ∧ ∀ x, Tendsto (fun n => fderiv ℝ (G n) x) atTop (𝓝 (fderiv ℝ L x)) := by
  let U := fun n => G (n+1) - G n
  let w := fun n : ℕ => (1/2 : ℝ)^n
  have hw : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hu (n) : ContDiff ℝ ∞ (U n) := (hg _).sub (hg _)
  have hb (x) : Summable (fun n => ‖U n x‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hw
    intro n
    simpa only [norm_iteratedFDeriv_zero] using h n 0 (Nat.zero_le _) x
  have he : (fun y => ∑' n, U n y) = L - G 0 := by
    funext x
    apply HasSum.tsum_eq
    rw [hasSum_iff_tendsto_nat_of_summable_norm (hb x)]
    have ht' := (ht x).sub (tendsto_const_nhds (x := G 0 x))
    simpa only [U, Pi.sub_apply, Finset.sum_range_sub (fun i => G i x)] using ht'
  have hs : ContDiff ℝ ∞ (L - G 0) := by
    rw [← he]
    refine contDiff_tsum_of_eventually (v := fun _ => w) hu (fun _ _ => hw) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k] with n hn
    exact h n k (by omega)
  have hl : ContDiff ℝ ∞ L := by simpa using hs.add (hg 0)
  refine ⟨hl, fun x => ?_⟩
  let D := fun n => fderiv ℝ (U n)
  have hd (n y) : ‖D n y‖ ≤ w n := by
    simpa only [norm_iteratedFDeriv_one] using h n 1 (by omega) y
  have h' (n y) : HasFDerivAt (U n) (D n y) y :=
    ((hu n).differentiable (by simp) y).hasFDerivAt
  have hh := hasFDerivAt_tsum hw h' hd (hb x).of_norm x
  rw [he] at hh
  have hsum : Summable (fun n => D n x) := hw.of_norm_bounded (fun n => hd n x)
  have ht' := hsum.hasSum.tendsto_sum_nat
  have eqD (n : ℕ) : D n x = fderiv ℝ (G (n+1)) x - fderiv ℝ (G n) x :=
    fderiv_sub ((hg _).differentiable (by simp) _) ((hg _).differentiable (by simp) _)
  have eqSum (n : ℕ) : ∑ i ∈ Finset.range n, D i x = fderiv ℝ (G n) x - fderiv ℝ (G 0) x := by
    simp_rw [eqD]
    exact Finset.sum_range_sub (fun i => fderiv ℝ (G i) x) n
  have eq := hh.fderiv
  rw [fderiv_sub (hl.differentiable (by simp) _) ((hg _).differentiable (by simp) _)] at eq
  simp_rw [eqSum, ← eq] at ht'
  simpa using ht'.add (tendsto_const_nhds (x := fderiv ℝ (G 0) x))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

omit [CompleteSpace V] in
lemma derivative_by_lift {x : M} {a : E → M} {w : M → E}
    (hw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ w x) (ha : a ∘ w =ᶠ[𝓝 x] id)
    {g : M → V} (hg : ContDiff ℝ ∞ (g ∘ a)) (v : TangentSpace 𝓘(ℝ,E) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) g x v) =
    fderiv ℝ (g ∘ a) (w x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) w x v) := by
  have he : g =ᶠ[𝓝 x] ((g ∘ a) ∘ w) := ha.symm.fun_comp g
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,V))
  rw [mfderiv_comp x (hg.contMDiff.mdifferentiable (by simp) _) (hw.mdifferentiableAt (by simp))] at hd
  rw [mfderiv_eq_fderiv] at hd
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) g x : TangentSpace 𝓘(ℝ,E) x →L[ℝ] V) v = _
  exact DFunLike.congr_fun hd v

lemma smooth_limit_lifts {G : ℕ → M → V} {L : M → V} {a : ℕ → E → M}
    (ha : ∀ x : M, ∃ (i : ℕ) (w : M → E), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ w x ∧
      a i ∘ w =ᶠ[𝓝 x] id)
    (hg : ∀ n i, ContDiff ℝ ∞ (G n ∘ a i))
    (ht : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (L x)))
    (hj : ∀ n, ∀ i ≤ n, ∀ m ≤ n, ∀ y,
      ‖iteratedFDeriv ℝ m (G (n+1) ∘ a i - G n ∘ a i) y‖ ≤ (1/2 : ℝ)^n) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ L ∧ ∀ (x : M) (v : TangentSpace 𝓘(ℝ,E) x), Tendsto
      (fun n => ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (G n x)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) (G n) x v)‖) atTop
      (𝓝 ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) L x v)‖) := by
  have H (i : ℕ) : ContDiff ℝ ∞ (L ∘ a i) ∧ ∀ y,
      Tendsto (fun n => fderiv ℝ (G (n + (i+1)) ∘ a i) y) atTop (𝓝 (fderiv ℝ (L ∘ a i) y)) := by
    apply smooth_limit_deriv (fun n => G (n + (i+1)) ∘ a i) _ (fun n => hg _ i)
      (fun y => (ht (a i y)).comp (tendsto_add_atTop_nat _))
    intro n m hm y
    rw [show n + 1 + (i + 1) = n + (i + 1) + 1 by omega]
    refine (hj (n + (i+1)) i (by omega) m (by omega) y).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  constructor
  · intro x
    obtain ⟨i, w, hw, he⟩ := ha x
    exact (((H i).1.contMDiff (w x)).comp x hw).congr_of_eventuallyEq (he.symm.fun_comp L)
  · intro x v
    obtain ⟨i, w, hw, he⟩ := ha x
    rw [derivative_by_lift hw he (H i).1 v]
    simp_rw [derivative_by_lift hw he (hg _ i) v]
    rw [← tendsto_add_atTop_iff_nat (i+1)]
    have hc := (ContinuousLinearMap.apply ℝ V
      (show E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) w x v)).continuous
    exact (hc.continuousAt.tendsto.comp ((H i).2 (w x))).norm

end

open Module

lemma extend_injection {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]
    (L : E →L[ℝ] V) (hi : Injective L)
    (h : finrank ℝ E + finrank ℝ H = finrank ℝ V) :
    ∃ e : (E × H) ≃L[ℝ] V, ∀ x, e (x, 0) = L x := by
  let T := L.toLinearMap
  obtain ⟨S, hs⟩ := T.range.exists_isCompl
  have hdim : finrank ℝ H = finrank ℝ S := by
    have hw := Submodule.finrank_add_eq_of_isCompl hs
    rw [LinearMap.finrank_range_of_inj (f := T) hi] at hw
    exact Nat.add_left_cancel (h.trans hw.symm)
  let b := (LinearEquiv.ofInjective T hi).prodCongr (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim).some
  let d := b.trans (Submodule.prodEquivOfIsCompl _ _ hs)
  refine ⟨d.toContinuousLinearEquiv, fun x => ?_⟩
  change T x + (↑((FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim).some 0) : V) = T x
  simp

lemma inverse_chart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : V → V} {z : V}
    (hs : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y)
    (hd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap z) :
    ∃ d : OpenPartialHomeomorph V V, z ∈ d.source ∧ (⇑d = F) ∧
      d.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ V := by
  have hz := hs.self_of_nhds
  have hu : ∀ᶠ y in 𝓝 z, IsUnit (fderiv ℝ F y) := by
    apply (hz.continuousAt_fderiv (by simp)).eventually
    apply Units.isOpen.eventually_mem
    rw [hd.fderiv]
    exact isUnit_one
  obtain ⟨s, hsub, hopen, hmem⟩ := mem_nhds_iff.mp (hs.and hu)
  let d₀ := hz.toOpenPartialHomeomorph F hd (by simp)
  let d := d₀.restr s
  have hz' : z ∈ d.source :=
    ⟨hz.mem_toOpenPartialHomeomorph_source hd (by simp), by rwa [hopen.interior_eq]⟩
  have hf : ∀ y ∈ d.source, ContDiffAt ℝ ∞ F y ∧ IsUnit (fderiv ℝ F y) :=
    fun y hy => hsub (interior_subset hy.2)
  refine ⟨d, hz', rfl, d.symm.mem_maximalAtlas_of_contMDiffOn ?_ ?_⟩
  · rw [contMDiffOn_iff_contDiffOn]
    intro y hy
    obtain ⟨hs', hu'⟩ := hf _ (d.map_target hy)
    have hD := (hs'.differentiableAt (by simp)).hasFDerivAt
    apply ContDiffAt.contDiffWithinAt
    apply d.contDiffAt_symm (f₀' := ContinuousLinearEquiv.ofUnit hu'.unit) hy _ hs'
    exact hD
  · rw [contMDiffOn_iff_contDiffOn]
    exact fun y hy => (hf y hy).1.contDiffWithinAt

lemma straighten {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ V] {a : E → V} {b : E}
    (e : (E × H) ≃L[ℝ] V) (he : ∀ x, e (x, 0) = fderiv ℝ a b x)
    (hs : ∀ᶠ x in 𝓝 b, ContDiffAt ℝ ∞ a x) :
    ∃ d : OpenPartialHomeomorph V V, a b ∈ d.source ∧
      d ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ V ∧ ∀ᶠ x in 𝓝 b, d (a x) = e (x, 0) := by
  let L := fderiv ℝ a b
  let P := (ContinuousLinearMap.fst ℝ E H).comp e.symm.toContinuousLinearMap
  have hP (x : E) : P (e (x, 0)) = x := by simp [P]
  let F := fun z => z + (a (P z) - L (P z))
  have heq (x : E) : F (e (x, 0)) = a x := by
    dsimp [F]
    rw [hP, he]
    exact add_sub_cancel _ _
  have hF : ∀ᶠ z in 𝓝 (e (b, 0)), ContDiffAt ℝ ∞ F z := by
    have ht : Tendsto P (𝓝 (e (b, 0))) (𝓝 b) := by
      simpa only [hP] using P.continuous.tendsto (e (b,0))
    filter_upwards [ht.eventually hs] with z hz
    exact contDiffAt_id.add ((hz.comp z P.contDiff.contDiffAt).sub
      (L.contDiff.contDiffAt.comp z P.contDiff.contDiffAt))
  have hD : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap (e (b,0)) := by
    have hA : HasFDerivAt a L (P (e (b,0))) := by
      rw [hP]
      exact (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hZ := (hA.comp _ P.hasFDerivAt).sub ((L.hasFDerivAt).comp _ P.hasFDerivAt)
    rw [sub_self] at hZ
    have hId := (hasFDerivAt_id (𝕜 := ℝ) (e (b,0))).add hZ
    rw [add_zero] at hId
    exact hId
  obtain ⟨d, hb, hd, hmem⟩ := inverse_chart hF hD
  refine ⟨d.symm, ?_, hmem, ?_⟩
  · rw [← heq b, ← hd]
    exact d.map_source hb
  · have hc : Continuous (fun x : E => e (x, 0)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (d.open_source.eventually_mem hb)] with x hx
    rw [← heq x, ← hd, d.left_inv hx]

lemma immersion_of_differential
    {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {f : M → V} (h : finrank ℝ E + finrank ℝ H = finrank ℝ V)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) (x : M)
    (hi : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x)) :
    IsImmersionAtOfComplement H 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f x := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source _ _
  let a := f ∘ c.symm
  have ha : ContDiffOn ℝ ∞ a c.target :=
    (hf.comp_contMDiffOn (contMDiffOn_chart_symm (x := x))).contDiffOn
  have hs : ∀ᶠ t in 𝓝 (c x), ContDiffAt ℝ ∞ a t := by
    filter_upwards [c.open_target.eventually_mem (c.map_source hx)] with t ht
    exact ha.contDiffAt (c.open_target.mem_nhds ht)
  have hi' : Injective (fderiv ℝ a (c x)) := by
    classical
    change Injective (⇑(if MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) f x then
      fderivWithin ℝ a (range 𝓘(ℝ,E)) (c x) else 0)) at hi
    rw [if_pos (hf.mdifferentiable (by simp) x), modelWithCornersSelf_coe,
      Set.range_id, fderivWithin_univ] at hi
    exact hi
  obtain ⟨e, he⟩ := extend_injection _ hi' h
  obtain ⟨d, hd, hm, hw⟩ := straighten e he hs
  obtain ⟨s, hsub, hopen, hmem⟩ := mem_nhds_iff.mp hw
  let t := c.source ∩ c ⁻¹' s
  have ht : IsOpen t := c.continuousOn.isOpen_inter_preimage c.open_source hopen
  refine IsImmersionAtOfComplement.mk_of_continuousAt (hf.continuous.continuousAt)
    e (c.restr t) d ⟨hx, ?_⟩ ?_ ?_ hm ?_
  · rw [ht.interior_eq]
    exact ⟨hx, hmem⟩
  · simpa only [a, comp_apply, c.left_inv hx] using hd
  · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ,E))
      (IsManifold.chart_mem_maximalAtlas x) ht
  · intro y hy
    rw [OpenPartialHomeomorph.extend_target] at hy
    have hy' : y ∈ (c.restr t).target := hy.1
    rw [OpenPartialHomeomorph.restr_target, ht.interior_eq] at hy'
    have hy'' : c (c.symm y) ∈ s := hy'.2.2
    rw [c.right_inv hy'.1] at hy''
    exact hsub hy''

lemma inner_transfer {U E V : Type} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U ≃ₗ[ℝ] E) (L : U →ₗ[ℝ] V) (h : ∀ v, ‖L v‖ = ‖A v‖) :
    Injective L ∧ ∀ v w, inner ℝ (L v) (L w) = inner ℝ (A v) (A w) := by
  constructor
  · intro v w he
    apply A.injective
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← h, map_sub, he, sub_self, norm_zero]
  · let B : E →ₗᵢ[ℝ] V := ⟨L.comp A.symm.toLinearMap, fun y => by
      change ‖L (A.symm y)‖ = ‖y‖
      rw [h, A.apply_symm_apply]⟩
    intro v w
    have hb := B.inner_map_map (A v) (A w)
    simpa [B] using hb

section

-- A countable basis codes the points in a type in the first universe.
lemma countable_model (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] :
    ∃ (N : Type) (_ : TopologicalSpace N), Nonempty (N ≃ₜ M) := by
  obtain ⟨b, hb, _, hB⟩ := TopologicalSpace.exists_countable_basis M
  have hcount : (insert (∅ : Set M) b).Countable := hb.insert _
  obtain ⟨u, hu⟩ := hcount.exists_eq_range (insert_nonempty _ _)
  let p := fun x : M => {n | x ∈ u n}
  have hi : Injective p := by
    intro x y he
    by_contra hne
    obtain ⟨v, hv, hx, hsub⟩ := hB.exists_subset_of_mem_open
      (show x ∈ ({y}ᶜ : Set M) from hne) isClosed_singleton.isOpen_compl
    replace hv : v ∈ insert (∅ : Set M) b := mem_insert_of_mem _ hv
    rw [hu] at hv
    obtain ⟨n, rfl⟩ := hv
    have h : n ∈ p x := hx
    rw [he] at h
    exact hsub h rfl
  let d := (Equiv.ofInjective p hi).symm
  let t : TopologicalSpace (range p) := TopologicalSpace.induced d inferInstance
  exact ⟨range p, t, ⟨d.toHomeomorphOfIsInducing ⟨rfl⟩⟩⟩
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {N : Type} [TopologicalSpace N]

lemma transport_charts (e : N ≃ₜ M) :
    ∃ (_ : ChartedSpace E N) (_ : IsManifold 𝓘(ℝ,E) ∞ N),
      Nonempty (N ≃ₘ^∞⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M) := by
  let c := fun x : M => e.toOpenPartialHomeomorph.trans (chartAt E x)
  let C : ChartedSpace E N :=
    { atlas := range c
      chartAt := fun x => c (e x)
      mem_chart_source := fun x => ⟨trivial, mem_chart_source E (e x)⟩
      chart_mem_atlas := fun x => ⟨e x, rfl⟩ }
  have hN : IsManifold 𝓘(ℝ,E) ∞ N := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [modelWithCornersSelf_coe, range_id, inter_univ]
    change ContDiffOn ℝ ∞ (fun z => chartAt E y (e (e.symm ((chartAt E x).symm z)))) _
    simp only [e.apply_symm_apply]
    intro z hz
    have hx : z ∈ (chartAt E x).target := hz.1.1
    have hy : e (e.symm ((chartAt E x).symm z)) ∈ (chartAt E y).source := hz.2.2
    rw [e.apply_symm_apply] at hy
    have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt E x).open_target.mem_nhds hx)
    have h2 := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := y)).contMDiffAt
      ((chartAt E y).open_source.mem_nhds hy)
    exact (h2.comp z h1).contDiffAt.contDiffWithinAt
  refine ⟨C, hN, ⟨⟨e.toEquiv, ?_, ?_⟩⟩⟩
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun z => chartAt E (e x) (e (e.symm ((chartAt E (e x)).symm z)))) _ _
    simp only [e.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(ℝ,E)) (x := e x) (n := ∞))).2
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ (fun z => chartAt E (e (e.symm x)) (e (e.symm ((chartAt E x).symm z)))) _ _
    simp only [e.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(ℝ,E)) (x := x) (n := ∞))).2
end

section
open Bundle
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

lemma smooth_energy
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type)) :
    ContMDiff 𝓘(ℝ,E).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle 𝓘(ℝ,E) M => g.inner z.1 z.2 z.2) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E) : M → Type) := ⟨g.toRiemannianMetric⟩
  exact ContMDiff.inner_bundle (IB := 𝓘(ℝ,E)) (F := E)
    (E := (TangentSpace 𝓘(ℝ,E) : M → Type))
    (b := fun z : TangentBundle 𝓘(ℝ,E) M => z.1) (v := fun z => z.2) (w := fun z => z.2)
    contMDiff_id contMDiff_id
end

-- Pull back the quadratic form by the tangent map of the transported charts.
lemma transport_energy {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : M → Type)) :
    let G := (fun z : TangentBundle (𝓡 3) M => g.inner z.1 z.2 z.2) ∘ tangentMap (𝓡 3) (𝓡 3) e
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞ G ∧
    ∀ x : N, ∃ B : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ,
      (∀ v w, B v w = B w v) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      ∀ v, G ⟨x, v⟩ = B v v := by
  refine ⟨(smooth_energy g).comp (e.contMDiff.contMDiff_tangentMap (by simp)), fun x => ?_⟩
  let D := mfderiv (𝓡 3) (𝓡 3) e x
  have hi : Injective D := (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  let E := EuclideanSpace ℝ (Fin 3)
  let d : E →L[ℝ] E := D
  let b : E →L[ℝ] E →L[ℝ] ℝ := g.inner (e x)
  let B : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    ((b.comp d).flip.comp d).flip
  refine ⟨B, fun v w => g.symm (e x) (D v) (D w), ?_, fun v => rfl⟩
  intro v hv
  exact g.pos (e x) (D v) (fun h => hv (hi (h.trans D.map_zero.symm)))

set_option maxHeartbeats 2500000 in
lemma solution_on_model (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (G : TangentBundle (𝓡 3) M → ℝ)
    (hG : ContMDiff (𝓡 3).tangent 𝓘(ℝ,ℝ) ∞ G)
    (hb : ∀ x : M, ∃ B : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ,
      (∀ v w, B v w = B w v) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      ∀ v, G ⟨x, v⟩ = B v v) :
    ∃ L : M → EuclideanSpace ℝ (Fin 7), ContMDiff (𝓡 3) (𝓡 7) ∞ L ∧ IsEmbedding L ∧
    ∀ z : TangentBundle (𝓡 3) M, let y := tangentMap (𝓡 3) (𝓡 7) L z
      let u := NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1 y.2
      inner ℝ u u = G z := by
  obtain ⟨A, q, hq, hs, hg⟩ := h1 M G hG hb
  obtain ⟨n, l, K, hT⟩ := h3 M A q hq hs
  obtain ⟨k, hk, W, hw, he, hj⟩ := h2 n l K
  obtain ⟨f, hf, h0, ht, hn, hr⟩ := hT k hk W hw he hj
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have H : ∃ L : M → EuclideanSpace ℝ (Fin 7), ContMDiff (𝓡 3) (𝓡 7) ∞ L ∧
      IsEmbedding L ∧ ∀ x v, ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x)
        (mfderiv (𝓡 3) (𝓡 7) L x v)‖ = ‖A x v‖ := by
    cases isEmpty_or_nonempty M with
    | inl hempty =>
      exact ⟨f, hf, embedding_at_infinity hf.continuous (fun x => isEmptyElim x) h0 ht, hn⟩
    | inr hM =>
      obtain ⟨S, a, hS, ha, good, step⟩ := h4 M f hf h0 ht hr
      obtain ⟨G, L, hG, hL, hi, hj⟩ :=
        diagonal_limit (a := a) hS (fun g h => (good g h).1.continuous) step
      have hh := smooth_limit_lifts ha (fun n => (good _ (hG n)).2.1) hL hj
      obtain ⟨hz, he⟩ := retain_decay (g := L) h0 ht fun x =>
        le_of_tendsto ((hL x).dist tendsto_const_nhds)
          (Eventually.of_forall fun n => (good _ (hG n)).2.2.1 x)
      refine ⟨L, hh.1, embedding_at_infinity hh.1.continuous hi hz he, fun x v => ?_⟩
      apply tendsto_nhds_unique (hh.2 x v)
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => ((good _ (hG n)).2.2.2 x v |>.trans (hn x v)).symm
  obtain ⟨L, hs, ht, hd⟩ := H
  refine ⟨L, hs, ht, ?_⟩
  rintro ⟨x,v⟩
  exact ((inner_transfer (A x).toLinearEquiv
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x)).toContinuousLinearMap.comp
      (mfderiv (𝓡 3) (𝓡 7) L x)).toLinearMap (hd x)).2 v v).trans (hg x v)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_412006.main := by
  intro h1 h2 h3 h4 M _ _ _ _ _ g
  obtain ⟨N, tN, ⟨d⟩⟩ := countable_model M
  let : T2Space N := d.symm.t2Space
  let : SecondCountableTopology N := d.secondCountableTopology
  obtain ⟨C, I, ⟨e⟩⟩ := transport_charts (E := EuclideanSpace ℝ (Fin 3)) d
  let Q := fun z : TangentBundle (𝓡 3) M => g.inner z.1 z.2 z.2
  let G := Q ∘ tangentMap (𝓡 3) (𝓡 3) e
  obtain ⟨hs, hb⟩ := transport_energy e g
  obtain ⟨L, hl, htop, henergy⟩ := solution_on_model h1 h2 h3 h4 N G hs hb
  let f := L ∘ e.symm
  have hf : ContMDiff (𝓡 3) (𝓡 7) ∞ f := hl.comp e.symm.contMDiff
  let D := fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).toContinuousLinearMap.comp
      (mfderiv (𝓡 3) (𝓡 7) f x)
  have hq (x : M) (v : TangentSpace (𝓡 3) x) : inner ℝ (D x v) (D x v) = g.inner x v v := by
    let z : TangentBundle (𝓡 3) M := ⟨x,v⟩
    let sq := fun y : TangentBundle (𝓡 7) (EuclideanSpace ℝ (Fin 7)) =>
      let u := NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1 y.2
      inner ℝ u u
    change sq (tangentMap (𝓡 3) (𝓡 7) (L ∘ e.symm) z) = Q z
    rw [tangentMap_comp (hl.mdifferentiable (by simp)) (e.symm.contMDiff.mdifferentiable (by simp))]
    refine (henergy (tangentMap (𝓡 3) (𝓡 3) e.symm z)).trans ?_
    change Q ((tangentMap (𝓡 3) (𝓡 3) e ∘ tangentMap (𝓡 3) (𝓡 3) e.symm) z) = Q z
    rw [← tangentMap_comp (e.contMDiff.mdifferentiable (by simp))
      (e.symm.contMDiff.mdifferentiable (by simp))]
    rw [show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, tangentMap_id]
    rfl
  refine ⟨f, ⟨⟨EuclideanSpace ℝ (Fin 4), inferInstance, inferInstance, ?_⟩,
    htop.comp e.symm.toHomeomorph.isEmbedding⟩, ?_⟩
  · intro x
    apply immersion_of_differential (by simp) hf x
    intro v w he
    by_contra hne
    have hp := g.pos x (v-w) (sub_ne_zero.mpr hne)
    have hzero : D x (v-w) = 0 := by
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)
        (mfderiv (𝓡 3) (𝓡 7) f x (v-w)) = 0
      rw [map_sub, he, sub_self, map_zero]
    rw [← hq x (v-w), hzero, inner_zero_left] at hp
    exact hp.false
  · intro x v w
    change inner ℝ (D x v) (D x w) = g.inner x v w
    have h := hq x (v+w)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, real_inner_comm (D x v) (D x w),
      hq x v, hq x w] at h
    simp only [map_add, add_apply, g.symm x w v] at h
    linarith

end OMA.R_mo_412006_R1
