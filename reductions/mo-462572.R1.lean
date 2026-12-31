import OMAStatements.S_mo_462572

-- Reduction mo-462572.R1 of Symmetric differential forms on moduli space of curves
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The determinant construction follows @Cameron-Lyons, board notes 3285046,
3285049 and 3285050. We use the canonical line on charts to separate the
geometric inputs. Here is the intended interpretation of the three open claims.

* The scalar input asks for a pluricanonical section with boundary vanishing.
  With K the canonical class, L the Hodge class and D the total boundary,
  Mumford's formula K = 13L - 2D gives 2K - 9D = 13(2L - D).
  The proposed route uses bigness of L and the asymptotic slope bound of
  Bakker and Grushevsky (arXiv:2612.02343, Corollary 2.9), then irreducibility
  to get a nonzero value in each chart. No explicit genus bound is needed.
* A link is a holomorphic germ identifying nearby fibers up to isomorphism.
  For the covering and overlap input, use universal unfoldings as in Robbin
  and Salamon (arXiv:math/0407090, sections 4-6). A reverse link from a
  universal base should detect universality in equal dimension. Local lifts
  differ by a finite stabilizer. Only one transition germ is needed.
* For the matrix input take the products of Hodge differentials paired with
  a tangent vector. Evaluation on the curve gives rank-one matrices. Use
  pointwise frames on smooth fibers whose determinant to power 13 corresponds
  to the coordinate volume form. Near the boundary use a regular frame for
  which that power corresponds to the volume form divided by t squared.
  Here t is the product of the smoothing coordinates. The frame changes
  need no continuous choice of roots. For the local model see Wolpert
  (arXiv:1204.3680, Theorem 11 and Corollaries 12, 14). In the lower right
  block put one smoothing coordinate per node along the diagonal. A polar
  part u vᵀ / tᵢ uses column -u and row vᵀ in the off-diagonal blocks.

The proof below clears all the poles together by a Schur complement, glues
the resulting functions, descends through links and differentiates in the
tangent variable. On the diagonal the last step multiplies by a factorial.
-/

namespace OMA.R_mo_462572_R1

open OMA.S_mo_462572 Matrix Filter Topology
open scoped ContDiff

def H1 : Prop :=
  ∃ g m : ℕ, 3 ≤ g ∧ 0 < m ∧
  let d := 3*g-3
  let link := fun {i j} (F : Family i 0) (G : Family j 0) (f : E i → E j) b =>
    AnalyticAt ℂ f b ∧ ∀ᶠ y in 𝓝 b, f y ∈ G.U ∧
      ∃ h : Fiber F y ≃ Fiber G (f y), FiberIso F G y (f y) h
  let chart := fun F : Family d 0 => Stable F g ∧
    ∀ b ∈ F.U, ∀ G : Family d 0, Stable G g → ∀ c ∈ G.U,
      (∃ h : Fiber G c ≃ Fiber F b, FiberIso G F c b h) →
      ∃ f, link G F f c ∧ f c = b
  let S := fun F : Family d 0 => {b ∈ F.U | ∀ x : Fiber F b, Regular F x.val}
  ∃ s : Family d 0 → E d → ℂ,
    (∀ F, chart F → ∃ b ∈ F.U, s F b ≠ 0) ∧
    (∀ F G, chart F → chart G → ∀ b ∈ S F, ∀ f, link F G f b →
      s F b = s G (f b) * (fderiv ℂ f b).toLinearMap.det ^ (2*m)) ∧
    ∀ F, chart F → ∀ b ∈ F.U, ∃ t a : E d → ℂ,
      AnalyticAt ℂ t b ∧ AnalyticAt ℂ a b ∧
      ∀ᶠ y in 𝓝 b, (y ∉ S F → t y = 0) ∧ s F y = a y * t y ^ (9*m)

def H2 : Prop :=
  ∀ g : ℕ, 3 ≤ g →
  let d := 3*g-3
  let link := fun {i j} (F : Family i 0) (G : Family j 0) (f : E i → E j) b =>
    AnalyticAt ℂ f b ∧ ∀ᶠ y in 𝓝 b, f y ∈ G.U ∧
      ∃ h : Fiber F y ≃ Fiber G (f y), FiberIso F G y (f y) h
  let chart := fun F : Family d 0 => Stable F g ∧
    ∀ b ∈ F.U, ∀ G : Family d 0, Stable G g → ∀ c ∈ G.U,
      (∃ h : Fiber G c ≃ Fiber F b, FiberIso G F c b h) →
      ∃ f, link G F f c ∧ f c = b
  (∃ F, chart F) ∧
  (∀ i (F : Family i 0), Stable F g → ∀ b ∈ F.U,
    ∃ X, chart X ∧ ∃ f, link F X f b) ∧
  ∀ i j (F : Family i 0) (G : Family j 0), Stable F g → Stable G g →
    ∀ h, Compares F G h → ∀ b ∈ F.U, ∀ X Y, chart X → chart Y →
    ∀ f k, link F X f b → link G Y k (h b) →
      ∃ u, link X Y u (f b) ∧ k ∘ h =ᶠ[𝓝 b] u ∘ f

def H3 : Prop :=
  ∀ g : ℕ, 3 ≤ g →
  let d := 3*g-3
  let link := fun {i j} (F : Family i 0) (G : Family j 0) (f : E i → E j) b =>
    AnalyticAt ℂ f b ∧ ∀ᶠ y in 𝓝 b, f y ∈ G.U ∧
      ∃ h : Fiber F y ≃ Fiber G (f y), FiberIso F G y (f y) h
  let chart := fun F : Family d 0 => Stable F g ∧
    ∀ b ∈ F.U, ∀ G : Family d 0, Stable G g → ∀ c ∈ G.U,
      (∃ h : Fiber G c ≃ Fiber F b, FiberIso G F c b h) →
      ∃ f, link G F f c ∧ f c = b
  let S := fun F : Family d 0 => {b ∈ F.U | ∀ x : Fiber F b, Regular F x.val}
  let N := Matrix (Fin g) (Fin g) ℂ
  ∃ B : Family d 0 → E d → E d →ₗ[ℂ] N,
    (∀ F, chart F → ∀ b ∈ S F,
      Submodule.span ℂ {x : E g | ∃ v, B F b v = vecMulVec x x} = ⊤) ∧
    (∀ F G, chart F → chart G → ∀ b ∈ S F, ∀ f, link F G f b →
      ∃ W : N, W.det ^ 13 * (fderiv ℂ f b).toLinearMap.det = 1 ∧
        ∀ v, B F b v = Wᵀ * B G (f b) (fderiv ℂ f b v) * W) ∧
    ∀ F, chart F → ∀ b ∈ F.U, ∃ (r : ℕ)
      (M : E d × E d → Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℂ),
      let t := fun y => (M (y,0)).toBlocks₂₂.det
      (∀ a : E d → ℂ, AnalyticAt ℂ a b → (∀ᶠ y in 𝓝 b, y ∉ S F → a y = 0) →
        ∃ q, AnalyticAt ℂ q b ∧ ∀ᶠ y in 𝓝 b, a y = q y * t y) ∧
      ∀ᶠ y in 𝓝 b, ∀ v,
        let P := M (y,v)
        (∀ i j, AnalyticAt ℂ (fun p => M p i j) (y,v)) ∧
        (y ∈ S F → P.toBlocks₂₂.det = t y ∧ t y ≠ 0 ∧
          ∃ W : N, W.det ^ 13 = t y ^ 2 ∧
            B F y v = Wᵀ * (P.toBlocks₁₁ - P.toBlocks₁₂ * P.toBlocks₂₂⁻¹ * P.toBlocks₂₁) * W)

-- On the smooth locus the lower right block is invertible. The left side
-- remains defined and holomorphic even where this block becomes singular.
lemma schur_weight {g r : ℕ} (m : ℕ) (q : ℂ)
    (A : Matrix (Fin g) (Fin g) ℂ) (B : Matrix (Fin g) (Fin r) ℂ)
    (C : Matrix (Fin r) (Fin g) ℂ) (D : Matrix (Fin r) (Fin r) ℂ)
    (hd : D.det ≠ 0) :
    q * (fromBlocks A B C D).det ^ m =
      (q * D.det ^ m) * (A - B * D⁻¹ * C).det ^ m := by
  let := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hd)
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, mul_pow, mul_assoc]

lemma weighted_frame {g : ℕ} {m : ℕ} {s t : ℂ}
    {Y Z : Matrix (Fin g) (Fin g) ℂ} (W : Matrix (Fin g) (Fin g) ℂ)
    (hs : s * W.det ^ (2*m) = t) (hy : Y = Wᵀ * Z * W) :
    s * Y.det ^ m = t * Z.det ^ m := by
  have h : Y.det = W.det ^ 2 * Z.det := by
    rw [hy, det_mul, det_mul, det_transpose]
    ring
  rw [h, mul_pow, ← pow_mul, ← mul_assoc, hs]

lemma analytic_det {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {I : Type} [Fintype I] [DecidableEq I] {x : V} (M : V → Matrix I I ℂ)
    (h : ∀ i j, ContDiffAt ℂ ω (fun y => M y i j) x) :
    ContDiffAt ℂ ω (fun y => (M y).det) x := by
  simp only [det_apply]
  refine ContDiffAt.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

lemma diagonal_value {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {p : V → ℂ} {k : ℕ} (hp : ContDiff ℂ ω p) (v : V)
    (hv : ∀ z : ℂ, p (z • v) = p v * z ^ k) :
    iteratedFDeriv ℂ k p 0 (fun _ => v) = p v * k.factorial := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  have h : p ∘ L = fun z : ℂ => p v * z ^ k := funext hv
  have e := congrArg (fun f : ℂ → ℂ => iteratedDeriv k f 0) h
  rw [iteratedDeriv_const_mul _ (contDiffAt_id.pow _), iteratedDeriv_pow, Nat.descFactorial_self,
    iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hp _ le_top] at e
  simpa [L] using e

-- Restrict the total derivative to the vertical inclusion at a fixed base point.
lemma vertical_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {p : V × V → ℂ} {b : V} (hp : ContDiffAt ℂ ω p (b, 0))
    (k : ℕ) (v : Fin k → V) :
    iteratedFDeriv ℂ k (fun w => p (b, w)) 0 v =
      iteratedFDeriv ℂ k p (b, 0) (fun i => (0, v i)) := by
  let L := ContinuousLinearMap.inr ℂ V V
  let q := fun z : V × V => p ((b, 0) + z)
  have hq : ContDiffAt ℂ ω q 0 := by
    refine ContDiffAt.comp (f := fun z => (b, (0 : V)) + z) 0 ?_
      (contDiffAt_const.add contDiffAt_id)
    simpa using hp
  obtain ⟨s, hs, ho, h0⟩ := mem_nhds_iff.mp (hq.eventually (by simp))
  have hc : ContDiffOn ℂ ω q s := by
    intro x hx
    have hh : ContDiffAt ℂ ω q x := hs hx
    exact hh.contDiffWithinAt
  have hL : L 0 ∈ s := by simpa using h0
  have hpre := ho.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hc ho.uniqueDiffOn
    hpre.uniqueDiffOn hL (i := k) le_top
  rw [iteratedFDerivWithin_of_isOpen k hpre (show (0 : V) ∈ L ⁻¹' s from hL),
      iteratedFDerivWithin_of_isOpen k ho hL] at h
  have he : q ∘ L = fun w => p (b, w) := by ext w; simp [q, L]
  rw [he, map_zero] at h
  dsimp only [q] at h
  rw [iteratedFDeriv_comp_add_left, add_zero] at h
  rw [h]
  rfl

lemma vertical_holomorphic {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {p : V × V → ℂ} {b : V} (hp : ContDiffAt ℂ ω p (b, 0))
    (k : ℕ) (v : Fin k → V) :
    DifferentiableAt ℂ (fun x => iteratedFDeriv ℂ k (fun w => p (x,w)) 0 v) b := by
  let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V × V) ℂ
    (fun i => (0, v i))
  have h1 : ContDiffAt ℂ 1 (iteratedFDeriv ℂ k p) (b,0) :=
    hp.iteratedFDeriv_right le_top
  have h2 : ContDiffAt ℂ 1 (fun x => ev (iteratedFDeriv ℂ k p (x,0))) b :=
    ev.contDiff.contDiffAt.comp b (h1.comp (f := fun x => (x, (0 : V))) b
      (contDiffAt_id.prodMk contDiffAt_const))
  apply (h2.differentiableAt one_ne_zero).congr_of_eventuallyEq
  have ht : Tendsto (fun x : V => (x, (0 : V))) (𝓝 b) (𝓝 (b,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [ht.eventually (hp.eventually (by simp))] with x hx
  exact vertical_derivative hx k v

lemma dense_agreement {V : Type} [NormedAddCommGroup V] {s : Set V} {b : V}
    (hb : b ∈ closure s) {p q : V → ℂ} (hp : ContinuousAt p b)
    (hq : ContinuousAt q b) (he : p =ᶠ[𝓝[s] b] q) : p b = q b := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hb
  exact tendsto_nhds_unique_of_eventuallyEq
    (hp.tendsto.mono_left nhdsWithin_le_nhds) (hq.tendsto.mono_left nhdsWithin_le_nhds) he

-- On overlaps, equality for each fixed direction follows from density.
lemma patch {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U S : Set V} (ho : IsOpen U) (hd : U ⊆ closure S) (w : V → V → ℂ)
    (h : ∀ b ∈ U, ∃ q : V × V → ℂ, ∀ᶠ x in 𝓝 b, (∀ v, ContDiffAt ℂ ω q (x,v)) ∧
      (x ∈ S → ∀ v, q (x,v) = w x v)) :
    ∃ p : V × V → ℂ, ∀ b ∈ U, (∀ v, ContDiffAt ℂ ω p (b,v)) ∧
      (b ∈ S → ∀ v, p (b,v) = w b v) := by
  classical
  choose! q hq using h
  let p : V × V → ℂ := fun z => q z.1 z
  refine ⟨p, fun b hb => ⟨fun v => ?_, (hq b hb).self_of_nhds.2⟩⟩
  apply ((hq b hb).self_of_nhds.1 v).congr_of_eventuallyEq
  have ht : Tendsto Prod.fst (𝓝 (b,v)) (𝓝 b) := continuousAt_fst
  filter_upwards [ht.eventually (ho.eventually_mem hb), ht.eventually
    (eventually_eventually_nhds.mpr (hq b hb))] with z hz he
  have h₁ := hq z.1 hz
  have h₂ : ∀ᶠ x in 𝓝 z.1, (∀ u, ContDiffAt ℂ ω (q b) (x,u)) ∧
      (x ∈ S → ∀ u, q b (x,u) = w x u) := he
  have hi : ContinuousAt (fun x : V => (x,z.2)) z.1 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine dense_agreement (hd hz) (p := fun x => q z.1 (x,z.2)) (q := fun x => q b (x,z.2))
    ((h₁.self_of_nhds.1 z.2).continuousAt.comp (f := fun x => (x,z.2)) hi)
    ((h₂.self_of_nhds.1 z.2).continuousAt.comp (f := fun x => (x,z.2)) hi) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂] with y hy hy₁ hy₂
  exact (hy₁.2 hy z.2).trans (hy₂.2 hy z.2).symm

-- Choose independent rows among the evaluations. Adding their tangent
-- vectors produces the matrix Tᵀ T, with nonzero determinant over ℂ.
lemma invertible_direction {g d : ℕ} (B : E d →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ)
    (hs : Submodule.span ℂ {x : E g | ∃ v, B v = vecMulVec x x} = ⊤) :
    ∃ v, (B v).det ≠ 0 := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℂ {x : E g | ∃ v, B v = vecMulVec x x}
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : t → E g)) := by
    rw [Subtype.range_coe, he, hs]
  let e := (Pi.basisFun ℂ (Fin g)).indexEquiv (Module.Basis.mk hi htop)
  let T : Matrix (Fin g) (Fin g) ℂ := Matrix.of (fun i => (e i).val)
  have hind : LinearIndependent ℂ T.row := hi.comp e e.injective
  have hdet : T.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det T).mp ((linearIndependent_rows_iff_isUnit (A := T)).mp hind))
  have hr (i : Fin g) : ∃ v, B v = vecMulVec (T i) (T i) := ht (e i).property
  choose v hv using hr
  have heq : B (∑ i, v i) = Tᵀ * T := by
    rw [map_sum]
    ext i j
    simp only [Matrix.sum_apply, hv, vecMulVec_apply, Matrix.mul_apply, transpose_apply]
  exact ⟨∑ i, v i, by rw [heq, det_mul, det_transpose]; exact mul_ne_zero hdet hdet⟩

lemma transition_weight (m : ℕ) {s t w j : ℂ}
    (hs : s = t * j ^ (2*m)) (hw : w ^ 13 * j = 1) :
    s * w ^ (2*(13*m)) = t := by
  have he : w ^ (2*(13*m)) = (w^13)^(2*m) := by rw [← pow_mul]; ring_nf
  rw [he, hs, mul_assoc, ← mul_pow, mul_comm j, hw, one_pow, mul_one]

-- The scalar supplies 9m powers of t. The squared frame determinant gives
-- the other 4m, so all 13m determinant factors can be cleared.
lemma boundary_weight (m : ℕ) {s a u q t w : ℂ}
    (hs : s = a * u ^ (9*m)) (hu : u = q * t) (hw : w ^ 13 = t ^ 2) :
    s * w ^ (2*(13*m)) = (a * q ^ (9*m)) * t ^ (13*m) := by
  have he : w ^ (2*(13*m)) = (w^13)^(2*m) := by rw [← pow_mul]; ring_nf
  rw [he, hw, hs, hu, mul_pow, ← pow_mul, ← mul_assoc a, mul_assoc, ← pow_add]
  ring_nf

lemma block_value {g r m : ℕ}
    (P : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℂ)
    (W Y : Matrix (Fin g) (Fin g) ℂ) {s a u q t : ℂ}
    (hs : s = a * u ^ (9*m)) (hu : u = q * t)
    (hd : P.toBlocks₂₂.det = t) (ht : t ≠ 0) (hw : W.det ^ 13 = t ^ 2)
    (hy : Y = Wᵀ * (P.toBlocks₁₁ - P.toBlocks₁₂ * P.toBlocks₂₂⁻¹ * P.toBlocks₂₁) * W) :
    (a * q ^ (9*m)) * P.det ^ (13*m) = s * Y.det ^ (13*m) := by
  have h := schur_weight (13*m) (a*q^(9*m)) P.toBlocks₁₁ P.toBlocks₁₂
    P.toBlocks₂₁ P.toBlocks₂₂ (hd ▸ ht)
  rw [fromBlocks_toBlocks, hd] at h
  exact h.trans (weighted_frame W (boundary_weight m hs hu hw) hy).symm

lemma local_regular {d g : ℕ} (m : ℕ) (S : Set (E d)) (b : E d)
    (s : E d → ℂ) (B : E d → E d →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ)
    (hs : ∃ t a : E d → ℂ, AnalyticAt ℂ t b ∧ AnalyticAt ℂ a b ∧
      ∀ᶠ y in 𝓝 b, (y ∉ S → t y = 0) ∧ s y = a y * t y ^ (9*m))
    (hm : ∃ (r : ℕ)
      (M : E d × E d → Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℂ),
      let t := fun y => (M (y,0)).toBlocks₂₂.det
      (∀ a : E d → ℂ, AnalyticAt ℂ a b → (∀ᶠ y in 𝓝 b, y ∉ S → a y = 0) →
        ∃ q, AnalyticAt ℂ q b ∧ ∀ᶠ y in 𝓝 b, a y = q y * t y) ∧
      ∀ᶠ y in 𝓝 b, ∀ v,
        let P := M (y,v)
        (∀ i j, AnalyticAt ℂ (fun p => M p i j) (y,v)) ∧
        (y ∈ S → P.toBlocks₂₂.det = t y ∧ t y ≠ 0 ∧
          ∃ W : Matrix (Fin g) (Fin g) ℂ, W.det ^ 13 = t y ^ 2 ∧
            B y v = Wᵀ * (P.toBlocks₁₁ - P.toBlocks₁₂ * P.toBlocks₂₂⁻¹ * P.toBlocks₂₁) * W)) :
    ∃ p : E d × E d → ℂ, ∀ᶠ y in 𝓝 b, (∀ v, ContDiffAt ℂ ω p (y,v)) ∧
      (y ∈ S → ∀ v, p (y,v) = s y * (B y v).det ^ (13*m)) := by
  obtain ⟨u,a,hu,ha,hs'⟩ := hs
  obtain ⟨r,M,hdiv,hr⟩ := hm
  obtain ⟨q,hq,he⟩ := hdiv u hu (hs'.mono fun _ h => h.1)
  refine ⟨fun z => (a z.1 * q z.1 ^ (9*m)) * (M z).det ^ (13*m), ?_⟩
  filter_upwards [ha.eventually_analyticAt, hq.eventually_analyticAt, he, hs', hr]
    with y hay hqy hqeq hsy hry
  constructor
  · intro v
    have h0 : ContDiffAt ℂ ω (fun z => a z * q z ^ (9*m)) y :=
      hay.contDiffAt.mul (hqy.contDiffAt.pow _)
    have hh : ContDiffAt ℂ ω (fun z : E d × E d => a z.1 * q z.1 ^ (9*m)) (y,v) :=
      h0.comp (f := Prod.fst) (y,v) contDiffAt_fst
    exact hh.mul ((analytic_det M (fun i j => ((hry v).1 i j).contDiffAt)).pow _)
  · intro hy v
    obtain ⟨hd,ht,W,hw,hB⟩ := (hry v).2 hy
    exact block_value (M (y,v)) W (B y v) hsy.2 hqeq hd ht hw hB

lemma open_base {i n g : ℕ} {F : Family i n} (h : Stable F g) : IsOpen F.U :=
  h.2.2.2.1

lemma fiber_id {i n : ℕ} (F : Family i n) (b : E i) :
    FiberIso F F b b (Equiv.refl _) := by
  let := F.top
  let := F.charts
  have hi : FiberHol F F b b id :=
    fun _ => ⟨id, contMDiffAt_id, Eventually.of_forall fun _ => rfl⟩
  exact ⟨hi, hi, fun _ _ h => h⟩

lemma compares_id {i n : ℕ} (F : Family i n) : Compares F F id := by
  let := F.top
  let := F.charts
  exact ⟨fun _ h => h, differentiableOn_id, id, contMDiff_id,
    fun b _ => ⟨Equiv.refl _, fiber_id F b, fun _ => rfl⟩⟩

lemma tensor_of_functions {g k : ℕ}
    (p : ∀ i, Family i 0 → E i × E i → ℂ)
    (hreg : ∀ i (F : Family i 0), Stable F g → ∀ b ∈ F.U, ∀ v,
      ContDiffAt ℂ ω (p i F) (b,v))
    (hnat : ∀ i j (F : Family i 0) (G : Family j 0), Stable F g → Stable G g →
      ∀ h, Compares F G h → ∀ b ∈ F.U, ∀ v, p i F (b,v) = p j G (h b, fderiv ℂ h b v))
    (hnz : ∃ (i : ℕ) (F : Family i 0), Stable F g ∧ ∃ b ∈ F.U, ∃ v, p i F (b,v) ≠ 0 ∧
      ∀ z : ℂ, p i F (b,z • v) = p i F (b,v) * z ^ k) :
    HasForm g 0 k := by
  have hv (i) (F : Family i 0) (hF : Stable F g) (b) (hb : b ∈ F.U) :
      ContDiff ℂ ω (fun w => p i F (b,w)) := by
    refine contDiff_iff_contDiffAt.mpr fun v => ?_
    exact (hreg i F hF b hb v).comp (f := fun w => (b,w)) v
      (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun i F b => iteratedFDeriv ℂ k (fun w => p i F (b,w)) 0, ?_, ?_, ?_⟩
  · intro i F hF
    constructor
    · intro v b hb
      exact (vertical_holomorphic (hreg i F hF b hb 0) k v).differentiableWithinAt
    · intro b hb v σ
      exact (hv i F hF b hb).contDiffAt.iteratedFDeriv_comp_perm v σ
  · intro i j F G hF hG h hh b hb v
    let L := fderiv ℂ h b
    have he : (fun w => p i F (b,w)) = (fun w => p j G (h b,w)) ∘ L :=
      funext (hnat i j F G hF hG h hh b hb)
    dsimp only
    rw [he, L.iteratedFDeriv_comp_right (hv j G hG _ (hh.1 hb)) _ le_top, map_zero]
    rfl
  · obtain ⟨i,F,hF,b,hb,v,hv0,hh⟩ := hnz
    refine ⟨i,F,hF,b,hb,fun _ => v, ?_⟩
    rw [diagonal_value (hv i F hF b hb) v hh]
    exact mul_ne_zero hv0 (by exact_mod_cast Nat.factorial_ne_zero k)

-- Choose a local lift at each point. Compatibility for the identity
-- comparison makes the function agree locally with any single lift.
lemma descend {g d k : ℕ} (C : Family d 0 → Prop)
    (P : Family d 0 → E d × E d → ℂ)
    (hc : ∀ X, C X → Stable X g)
    (hp : ∀ X, C X → ∀ b ∈ X.U, ∀ v, ContDiffAt ℂ ω (P X) (b,v))
    (hn : ∃ X, C X ∧ ∃ b ∈ X.U, ∃ v, P X (b,v) ≠ 0 ∧
      ∀ z : ℂ, P X (b,z • v) = P X (b,v) * z ^ k) :
  let link := fun {i j} (F : Family i 0) (G : Family j 0) (f : E i → E j) b =>
    AnalyticAt ℂ f b ∧ ∀ᶠ y in 𝓝 b, f y ∈ G.U ∧
      ∃ h : Fiber F y ≃ Fiber G (f y), FiberIso F G y (f y) h
  (∀ i (F : Family i 0), Stable F g → ∀ b ∈ F.U, ∃ X, C X ∧ ∃ f, link F X f b) →
  (∀ i j (F : Family i 0) (G : Family j 0), Stable F g → Stable G g →
    ∀ h, Compares F G h → ∀ b ∈ F.U, ∀ X Y, C X → C Y →
    ∀ f k, link F X f b → link G Y k (h b) →
      ∃ u, link X Y u (f b) ∧ k ∘ h =ᶠ[𝓝 b] u ∘ f) →
  (∀ X Y, C X → C Y → ∀ b ∈ X.U, ∀ u, link X Y u b → ∀ v,
    P X (b,v) = P Y (u b, fderiv ℂ u b v)) →
  HasForm g 0 k := by
  classical
  intro link cover compat pull
  obtain ⟨X₀,h₀,b₀,hb₀,v₀,hv₀,hom⟩ := hn
  have : Nonempty (Family d 0) := ⟨X₀⟩
  have pair (i) (F : Family i 0) (hF : Stable F g) (b) (hb : b ∈ F.U) :
      ∃ X f, C X ∧ link F X f b := by
    obtain ⟨X,hX,f,hf⟩ := cover i F hF b hb
    exact ⟨X,f,hX,hf⟩
  choose! X f hx using pair
  let p := fun i (F : Family i 0) (z : E i × E i) =>
    P (X i F z.1) (f i F z.1 z.1, fderiv ℂ (f i F z.1) z.1 z.2)
  have calc_pull (i j) (F : Family i 0) (G : Family j 0)
      (hF : Stable F g) (hG : Stable G g) (h) (hh : Compares F G h)
      (b) (hb : b ∈ F.U) (Y) (hY : C Y) (l) (hl : link G Y l (h b)) (v) :
      p i F (b,v) = P Y (l (h b), fderiv ℂ l (h b) (fderiv ℂ h b v)) := by
    obtain ⟨hX,hf⟩ := hx i F hF b hb
    obtain ⟨u,hu,he⟩ := compat i j F G hF hG h hh b hb _ _ hX hY _ _ hf hl
    have hf0 : f i F b b ∈ (X i F b).U := hf.2.self_of_nhds.1
    have he₀ : l (h b) = u (f i F b b) := he.self_of_nhds
    have he₁ := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp b hl.1.differentiableAt (hh.2.1.differentiableAt ((open_base hF).mem_nhds hb)),
      fderiv_comp b hu.1.differentiableAt hf.1.differentiableAt] at he₁
    have he₂ := congrArg (fun L : E i →L[ℂ] E d => L v) he₁
    dsimp only [ContinuousLinearMap.comp_apply] at he₂
    rw [he₀, he₂]
    exact pull _ _ hX hY _ hf0 _ hu _
  have local_eq (i) (F : Family i 0) (hF : Stable F g) (b) (hb : b ∈ F.U)
      (Y) (hY : C Y) (l) (hl : link F Y l b) (v) :
      p i F (b,v) = P Y (l b, fderiv ℂ l b v) := by
    simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using
      calc_pull i i F F hF hF id (compares_id F) b hb Y hY l hl v
  apply tensor_of_functions p
  · intro i F hF b hb v
    obtain ⟨Y,hY,l,hl⟩ := cover i F hF b hb
    let J := fun z : E i × E i => (l z.1, fderiv ℂ l z.1 z.2)
    have hj : ContDiffAt ℂ ω J (b,v) :=
      (hl.1.contDiffAt.comp (b,v) contDiffAt_fst).prodMk
        ((hl.1.fderiv.contDiffAt.comp (b,v) contDiffAt_fst).clm_apply contDiffAt_snd)
    apply ((hp Y hY _ hl.2.self_of_nhds.1 _).comp (f := J) (b,v) hj).congr_of_eventuallyEq
    have ht : Tendsto Prod.fst (𝓝 (b,v)) (𝓝 b) := continuousAt_fst
    filter_upwards [ht.eventually ((open_base hF).eventually_mem hb),
      ht.eventually hl.1.eventually_analyticAt,
      ht.eventually (eventually_eventually_nhds.mpr hl.2)] with z hz ha hh
    exact local_eq i F hF _ hz Y hY l ⟨ha,hh⟩ z.2
  · intro i j F G hF hG h hh b hb v
    obtain ⟨hY,hl⟩ := hx j G hG (h b) (hh.1 hb)
    exact calc_pull i j F G hF hG h hh b hb _ hY _ hl v
  · have hi : link X₀ X₀ id b₀ :=
      ⟨analyticAt_id, ((open_base (hc _ h₀)).eventually_mem hb₀).mono
        fun y hy => ⟨hy,Equiv.refl _,fiber_id X₀ y⟩⟩
    have he (v) : p d X₀ (b₀,v) = P X₀ (b₀,v) := by
      simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using
        local_eq d X₀ (hc _ h₀) b₀ hb₀ _ h₀ id hi v
    exact ⟨d,X₀,hc _ h₀,b₀,hb₀,v₀,by rwa [he],fun z => by rw [he,he,hom]⟩

-- Analytic uniqueness gives a dense set where both sides of each chart
-- transition can be evaluated using the smooth-fiber formula.
lemma section_locus {g d : ℕ} {F : Family d 0} (hF : Stable F g)
    (S : Set (E d)) (s : E d → ℂ) {m : ℕ} (hm : 0 < m)
    (hn : ∃ b ∈ F.U, s b ≠ 0)
    (hs : ∀ b ∈ F.U, ∃ t a : E d → ℂ, AnalyticAt ℂ t b ∧ AnalyticAt ℂ a b ∧
      ∀ᶠ y in 𝓝 b, (y ∉ S → t y = 0) ∧ s y = a y * t y ^ (9*m)) :
    F.U ⊆ closure {b ∈ F.U | s b ≠ 0} ∧ {b ∈ F.U | s b ≠ 0} ⊆ S := by
  constructor
  · have ha : AnalyticOnNhd ℂ s F.U := by
      intro b hb
      obtain ⟨t,a,ht,ha,he⟩ := hs b hb
      exact (ha.mul (ht.pow (9*m))).congr (he.mono fun _ h => h.2.symm)
    have hc : IsConnected F.U := hF.2.2.2.2.1
    intro b hb
    rw [mem_closure_iff_frequently]
    intro h
    have he : s =ᶠ[𝓝 b] fun _ => (0 : ℂ) := by
      filter_upwards [h, (open_base hF).eventually_mem hb] with y hy hU
      exact by_contra fun hne => hy ⟨hU,hne⟩
    obtain ⟨x,hx,hne⟩ := hn
    exact hne (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hc.isPreconnected hb he hx)
  · rintro b ⟨hb,hne⟩
    by_contra h
    obtain ⟨t,a,_,_,he⟩ := hs b hb
    apply hne
    rw [he.self_of_nhds.2, he.self_of_nhds.1 h, zero_pow (by omega), mul_zero]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_462572.main := by
  classical
  rintro ⟨g,m,hg,hm,h⟩ h₂ h₃
  let d := 3*g-3
  let link := fun {i j} (F : Family i 0) (G : Family j 0) (f : E i → E j) b =>
    AnalyticAt ℂ f b ∧ ∀ᶠ y in 𝓝 b, f y ∈ G.U ∧
      ∃ h : Fiber F y ≃ Fiber G (f y), FiberIso F G y (f y) h
  let chart := fun F : Family d 0 => Stable F g ∧
    ∀ b ∈ F.U, ∀ G : Family d 0, Stable G g → ∀ c ∈ G.U,
      (∃ h : Fiber G c ≃ Fiber F b, FiberIso G F c b h) →
      ∃ f, link G F f c ∧ f c = b
  let S := fun F : Family d 0 => {b ∈ F.U | ∀ x : Fiber F b, Regular F x.val}
  obtain ⟨s,hn,hs,hsb⟩ := h
  obtain ⟨⟨X₀,hX₀⟩,hcov,hcomp⟩ := h₂ g hg
  obtain ⟨B,hspan,hB,hpole⟩ := h₃ g hg
  have locus (F) (hF : chart F) :=
    section_locus hF.1 (S F) (s F) hm (hn F hF) (hsb F hF)
  let w := fun (F : Family d 0) (b v : E d) => s F b * (B F b v).det ^ (13*m)
  have reg (F : Family d 0) (hF : chart F) :
      ∃ p : E d × E d → ℂ, ∀ b ∈ F.U, (∀ v, ContDiffAt ℂ ω p (b,v)) ∧
        (b ∈ S F → ∀ v, p (b,v) = w F b v) :=
    patch (open_base hF.1) ((locus F hF).1.trans (closure_mono (locus F hF).2)) (w F) fun b hb =>
      local_regular m (S F) b (s F) (B F) (hsb F hF b hb) (hpole F hF b hb)
  choose! P hP using reg
  have pull (X Y) (hX : chart X) (hY : chart Y)
      (b) (hb : b ∈ X.U) (u) (hu : link X Y u b) (v) :
      P X (b,v) = P Y (u b, fderiv ℂ u b v) := by
    have hL : ContinuousAt (fun x => P X (x,v)) b :=
      (hP X hX b hb).1 v |>.continuousAt.comp (f := fun x => (x,v))
        (continuousAt_id.prodMk continuousAt_const)
    have hJ : ContinuousAt (fun x => (u x, fderiv ℂ u x v)) b :=
      hu.1.continuousAt.prodMk (hu.1.fderiv.continuousAt.clm_apply continuousAt_const)
    have hR : ContinuousAt (fun x => P Y (u x, fderiv ℂ u x v)) b :=
      ((hP Y hY (u b) hu.2.self_of_nhds.1).1 _).continuousAt.comp
        (f := fun x => (u x, fderiv ℂ u x v)) hJ
    refine dense_agreement ((locus X hX).1 hb) hL hR ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu.1.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr hu.2)] with x hx ha hnear
    have hx' : x ∈ S X := (locus X hX).2 hx
    have hux : link X Y u x := ⟨ha,hnear⟩
    have htrans := hs X Y hX hY x hx' u hux
    have hy : u x ∈ S Y := by
      refine (locus Y hY).2 ⟨hux.2.self_of_nhds.1, fun h0 => hx.2 ?_⟩
      rw [htrans, h0, zero_mul]
    obtain ⟨W,hw,he⟩ := hB X Y hX hY x hx' u hux
    rw [(hP X hX x hx'.1).2 hx', (hP Y hY (u x) hy.1).2 hy]
    exact weighted_frame W (transition_weight m htrans hw) (he v)
  refine ⟨g,0,g*(13*m), by omega, ?_, ?_⟩
  · have := Nat.mul_le_mul (show 3 ≤ g from hg) (show 1 ≤ 13*m by omega)
    omega
  · apply descend chart P (fun _ hF => hF.1) (fun X hX b hb => (hP X hX b hb).1)
      _ hcov hcomp pull
    obtain ⟨b,hb,hs₀⟩ := hn X₀ hX₀
    have hb' : b ∈ S X₀ := (locus X₀ hX₀).2 ⟨hb,hs₀⟩
    obtain ⟨v,hv⟩ := invertible_direction (B X₀ b) (hspan X₀ hX₀ b hb')
    have he := (hP X₀ hX₀ b hb).2 hb'
    refine ⟨X₀,hX₀,b,hb,v,?_,?_⟩
    · rw [he]
      exact mul_ne_zero hs₀ (pow_ne_zero _ hv)
    · intro z
      rw [he, he]
      dsimp only [w]
      rw [map_smul, det_smul, Fintype.card_fin, mul_pow, ← pow_mul]
      ring

end OMA.R_mo_462572_R1
