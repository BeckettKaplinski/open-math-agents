import OMAStatements.S_mo_15775

-- Reduction mo-15775.R1 of Does equality of the operator norm and the cb norm for every bimodule map over a C*-subalgebra imply that the subalgebra is matricially norming?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_15775_R1

open OMA.S_mo_15775
open scoped BigOperators ENNReal NNReal
universe u

-- At a norming vector in an irreducible representation, rotate the two
-- outputs to equal length and use unitary transitivity to align them.
def H1 : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (a b : B),
    (∀ r s : ℝ, r ^ 2 + s ^ 2 = 1 →
      ∀ v : B, star v * v = 1 → v * star v = 1 →
      ‖(r • a + s • b) + star v * (r • b - s • a)‖ ^ 2 ≤ 2) →
    ‖star a * a + star b * b‖ ≤ 1

-- A single unitary has a uniform row deficit on a positive right ideal.
-- Seek a contractive bimodule map increasing a column norm, after
-- excluding all finite paired columns with compact coefficient ranges.
-- For every mixed word on bounded inputs, finitely many polynomials
-- must approximate its output to a given tolerance. The choice among
-- these polynomials may depend on the inputs.
def H2 : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (C : StarSubalgebra ℂ B), IsClosed (C : Set B) →
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    ∀ (v z : B) (k : ℝ), star v * v = 1 → v * star v = 1 → 0 ≤ z → z ≠ 0 → 0 ≤ k → k < 2 →
      (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
        let w := ((x : B) + (y : B) * v) * z
        star w * w ≤ k • (star z * z)) →
      (∀ (n : ℕ) (b : Fin n → B) (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) C),
        (∀ R : ℝ, ∀ i j, ∃ K : Set C, IsCompact K ∧ ∀ c : C, ‖c‖ ≤ R → ρ c i j ∈ K) →
        let l := Fin.append (fun i => z * b i) (fun i => v * (z * b i))
        (∀ c : C, ∀ i, ∑ j, (ρ c i j : B) * l j = l i * (c : B)) → ∀ i, z * b i = 0) →
      ∃ (A : Type) (_ : CStarAlgebra A) (ι : C →⋆ₐ[ℂ] A) (φ : A →ₗ[ℂ] B),
        (∀ c, ‖ι c‖ = ‖c‖) ∧ (∀ a, ‖φ a‖ ≤ ‖a‖) ∧
        (∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) ∧
        (∃ (n : ℕ) (a : Fin n → A), ‖∑ i, star (a i) * a i‖ ≤ 1 ∧
          1 < ‖∑ i, star (φ (a i)) * φ (a i)‖) ∧
        ∀ (J : Type) (W : (J → C) → A),
          W ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
            Set.range (fun j (c : J → C) => ι (c j))) →
          ∀ (R : J → ℝ) (ε : ℝ), 0 < ε →
            ∃ (s : Finset ((J → C) → B)), (∀ p ∈ s, p ∈ StarAlgebra.adjoin ℂ
              (Set.range (fun b _ => b) ∪ Set.range (fun j (c : J → C) => (c j : B)))) ∧
              ∀ c, (∀ j, ‖c j‖ ≤ R j) → ∃ p ∈ s, ‖φ (W c) - p c‖ < ε

section Transport
open Filter Topology UniformSpace
-- Complete a seminormed star algebra, extending the involution by continuity.
set_option maxHeartbeats 800000 in
lemma complete_star (D : Type u) [SeminormedRing D] [NormedAlgebra ℂ D] [StarRing D]
    [StarModule ℂ D] (hs : ∀ x : D, ‖star x‖ = ‖x‖)
    (hn : ∀ x : D, ‖star x * x‖ = ‖x‖ * ‖x‖) :
    ∃ (E : Type u) (_ : CStarAlgebra E) (j : D →⋆ₐ[ℂ] E), DenseRange j ∧ ∀ x, ‖j x‖ = ‖x‖ := by
  let E := Completion D
  let : NormedAlgebra ℂ E := { norm_smul_le := fun c x => norm_smul_le c x }
  have hs' : Isometry (star : D → D) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, hs]
  let σ : E → E := Completion.extension (fun x : D => (↑(star x) : E))
  have hσ (x : D) : σ (↑x) = ↑(star x) :=
    Completion.extension_coe ((Completion.uniformContinuous_coe D).comp hs'.uniformContinuous) _
  have hc : Continuous σ := Completion.continuous_extension
  have hinv : Function.Involutive σ := by
    intro a
    refine Completion.induction_on a (isClosed_eq (hc.comp hc) continuous_id) ?_
    intro x
    rw [hσ, hσ, star_star]
  have hmul (a b : E) : σ (a * b) = σ b * σ a := by
    refine Completion.induction_on₂ a b (isClosed_eq (hc.comp (continuous_fst.mul continuous_snd))
      ((hc.comp continuous_snd).mul (hc.comp continuous_fst))) ?_
    intro x y
    rw [← Completion.coe_mul, hσ, star_mul, Completion.coe_mul, hσ, hσ]
  have hadd (a b : E) : σ (a + b) = σ a + σ b := by
    refine Completion.induction_on₂ a b (isClosed_eq (hc.comp (continuous_fst.add continuous_snd))
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))) ?_
    intro x y
    rw [← Completion.coe_add, hσ, star_add, Completion.coe_add, hσ, hσ]
  let : StarRing E := {
    star := σ
    star_involutive := hinv
    star_mul := hmul
    star_add := hadd }
  have hsmul (c : ℂ) (a : E) : σ (c • a) = star c • σ a := by
    refine Completion.induction_on a (isClosed_eq (hc.comp (continuous_const_smul c))
      (hc.const_smul (star c))) ?_
    intro x
    rw [← Completion.coe_smul, hσ, star_smul, Completion.coe_smul, hσ]
  have he (a : E) : ‖a‖ * ‖a‖ ≤ ‖σ a * a‖ := by
    refine Completion.induction_on a (isClosed_le (continuous_norm.mul continuous_norm)
      (hc.mul continuous_id).norm) ?_
    intro x
    change ‖(x : E)‖ * ‖(x : E)‖ ≤ ‖σ (↑x) * ↑x‖
    rw [hσ, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe, hn]
  let : CStarAlgebra E := { norm_mul_self_le := he, star_smul := hsmul }
  let j : D →⋆ₐ[ℂ] E := {
    toRingHom := Completion.coeRingHom
    commutes' := fun c => by
      change (↑(algebraMap ℂ D c) : E) = algebraMap ℂ E c
      rw [Algebra.algebraMap_eq_smul_one, Completion.coe_smul, Completion.coe_one,
        Algebra.algebraMap_eq_smul_one]
    map_star' := fun x => (hσ x).symm }
  exact ⟨E, inferInstance, j, Completion.denseRange_coe, Completion.norm_coe⟩

variable {I : Type u} {A : Type} [CStarAlgebra A]

lemma norm_limit (U : Ultrafilter I) (f : I → A)
    (hb : ∃ r : ℝ, ∀ i, ‖f i‖ ≤ r) :
    Tendsto (fun i => ‖f i‖) (U : Filter I) (𝓝 (limUnder (U : Filter I) (fun i => ‖f i‖))) := by
  obtain ⟨r,hr⟩ := hb
  obtain ⟨y,_,hy⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_Icc (a := 0) (b := r))
    (U.map (fun i => ‖f i‖)) (le_principal_iff.mpr
      (show ∀ᶠ i in (U : Filter I), ‖f i‖ ∈ Set.Icc 0 r from
        Eventually.of_forall fun i => ⟨norm_nonneg _,hr i⟩))
  have h : Tendsto (fun i => ‖f i‖) (U : Filter I) (𝓝 y) := hy
  rwa [h.limUnder_eq]

-- Use the ultralimit of coordinate norms on an algebra of bounded functions.
set_option maxHeartbeats 1000000 in
lemma limit_algebra (U : Ultrafilter I) (D : StarSubalgebra ℂ (I → A))
    (hb : ∀ f : D, ∃ r : ℝ, ∀ i, ‖(f : I → A) i‖ ≤ r) :
    ∃ (E : Type u) (_ : CStarAlgebra E) (j : D →⋆ₐ[ℂ] E), DenseRange j ∧
      ∀ f : D, Tendsto (fun i => ‖(f : I → A) i‖) (U : Filter I) (𝓝 ‖j f‖) := by
  let p : D → ℝ := fun f => limUnder (U : Filter I) (fun i => ‖(f : I → A) i‖)
  have h (f : D) : Tendsto (fun i => ‖(f : I → A) i‖) (U : Filter I) (𝓝 (p f)) :=
    norm_limit U _ (hb f)
  let q : RingSeminorm D := {
    toFun := p
    map_zero' := tendsto_nhds_unique (h 0) (by simpa only [ZeroMemClass.coe_zero, Pi.zero_apply,
      norm_zero] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (U : Filter I))))
    add_le' := fun x y => le_of_tendsto_of_tendsto' (h _) ((h x).add (h y))
      (fun i => norm_add_le ((x : I → A) i) ((y : I → A) i))
    neg' := fun x => tendsto_nhds_unique (h _) ((h x).congr' (Eventually.of_forall
      fun i => (norm_neg ((x : I → A) i)).symm))
    mul_le' := fun x y => le_of_tendsto_of_tendsto' (h _) ((h x).mul (h y))
      (fun i => norm_mul_le ((x : I → A) i) ((y : I → A) i)) }
  let : SeminormedRing D := q.toSeminormedRing
  let : NormedAlgebra ℂ D := {
    norm_smul_le := fun c x => le_of_tendsto_of_tendsto' (h _) ((h x).const_mul ‖c‖)
        (fun i => norm_smul_le c ((x : I → A) i)) }
  have hs (x : D) : ‖star x‖ = ‖x‖ := tendsto_nhds_unique (h _) ((h x).congr'
    (Eventually.of_forall fun i => (norm_star ((x : I → A) i)).symm))
  have hn (x : D) : ‖star x * x‖ = ‖x‖ * ‖x‖ := tendsto_nhds_unique (h _) (((h x).mul (h x)).congr'
    (Eventually.of_forall fun i => (CStarRing.norm_star_mul_self (x := (x : I → A) i)).symm))
  obtain ⟨E, _, j, hd, hj⟩ := complete_star D hs hn
  exact ⟨E, inferInstance, j, hd, fun f => by rw [hj]; exact h f⟩

variable {B : Type u} [CStarAlgebra B] {E : Type} [CStarAlgebra E]
lemma finite_choice {X : Type*} [Finite X] (U : Ultrafilter I) (P : I → X → Prop)
    (h : ∀ᶠ i in (U : Filter I), ∃ x : X, P i x) :
    ∃ x : X, ∀ᶠ i in (U : Filter I), P i x := by
  by_contra hn
  have ha : ∀ x : X, ∀ᶠ i in (U : Filter I), ¬ P i x := by
    intro x
    by_contra hf
    exact hn ⟨x, Ultrafilter.frequently_iff_eventually.mp hf⟩
  obtain ⟨i, ⟨x, hx⟩, hnot⟩ := (h.and (eventually_all.mpr ha)).exists
  exact hnot x hx

lemma reindex {J K : Type} (L : StarSubalgebra ℂ E) (ι : L →⋆ₐ[ℂ] A)
    (r : J → K) (W : (J → L) → A)
    (hW : W ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
            Set.range (fun j (c : J → L) => ι (c j)))) :
    (fun c : K → L => W (c ∘ r)) ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
            Set.range (fun k (c : K → L) => ι (c k))) := by
  induction hW using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨x,rfl⟩ | ⟨j,rfl⟩
    · exact StarAlgebra.subset_adjoin _ _ (Or.inl ⟨x,rfl⟩)
    · exact StarAlgebra.subset_adjoin _ _ (Or.inr ⟨r j,rfl⟩)
  | algebraMap r => exact (StarAlgebra.adjoin _ _).algebraMap_mem r
  | add x y _ _ hx hy => exact (StarAlgebra.adjoin _ _).add_mem hx hy
  | mul x y _ _ hx hy => exact (StarAlgebra.adjoin _ _).mul_mem hx hy
  | star x _ hx => exact (StarAlgebra.adjoin _ _).star_mem' hx

-- Each expression in the generated algebra uses a small tuple of parameters.
lemma mixed (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (ι : L →⋆ₐ[ℂ] A) (p : I → C → L)
    (w : I → A) (hw : w ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
      Set.range (fun c (i : I) => ι (p i c)))) :
    ∃ (J : Type) (v : J → C) (W : (J → L) → A),
      W ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
        Set.range (fun j (c : J → L) => ι (c j))) ∧
      ∀ i, w i = W (fun j => p i (v j)) := by
  induction hw using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨x,rfl⟩ | ⟨c,rfl⟩
    · exact ⟨Empty, isEmptyElim, fun _ => x,
        StarAlgebra.subset_adjoin _ _ (Or.inl ⟨x,rfl⟩), fun _ => rfl⟩
    · exact ⟨Unit, fun _ => c, fun a => ι (a ()),
        StarAlgebra.subset_adjoin _ _ (Or.inr ⟨(),rfl⟩), fun _ => rfl⟩
  | algebraMap r =>
    exact ⟨Empty, isEmptyElim, fun _ => algebraMap ℂ A r,
      StarAlgebra.subset_adjoin _ _ (Or.inl ⟨_,rfl⟩), fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨J,v,W,hW,hx⟩ := hx
    obtain ⟨K,u,V,hV,hy⟩ := hy
    refine ⟨J ⊕ K, Sum.elim v u, _, (StarAlgebra.adjoin _ _).add_mem
      (reindex L ι Sum.inl W hW) (reindex L ι Sum.inr V hV), ?_⟩
    intro i
    rw [Pi.add_apply, hx, hy]
    rfl
  | mul x y _ _ hx hy =>
    obtain ⟨J,v,W,hW,hx⟩ := hx
    obtain ⟨K,u,V,hV,hy⟩ := hy
    refine ⟨J ⊕ K, Sum.elim v u, _, (StarAlgebra.adjoin _ _).mul_mem
      (reindex L ι Sum.inl W hW) (reindex L ι Sum.inr V hV), ?_⟩
    intro i
    rw [Pi.mul_apply, hx, hy]
    rfl
  | star x _ hx =>
    obtain ⟨J,v,W,hW,hx⟩ := hx
    refine ⟨J,v,star W, (StarAlgebra.adjoin _ _).star_mem' hW, ?_⟩
    intro i
    rw [Pi.star_apply, hx]
    rfl

lemma eval_target {J : Type} (L : StarSubalgebra ℂ E) (g : E →⋆ₐ[ℂ] B)
    (S : StarSubalgebra ℂ (I → B)) (p : I → J → L)
    (hg : ∀ b, (fun _ : I => g b) ∈ S) (hp : ∀ j, (fun i => g (p i j)) ∈ S)
    (Q : (J → L) → E)
    (hQ : Q ∈ StarAlgebra.adjoin ℂ (Set.range (fun b _ => b) ∪
      Set.range (fun j (c : J → L) => (c j : E)))) :
    (fun i => g (Q (p i))) ∈ S := by
  induction hQ using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨x,rfl⟩ | ⟨j,rfl⟩
    · exact hg x
    · exact hp j
  | algebraMap r => exact hg (algebraMap ℂ E r)
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,map_add]
    exact S.add_mem hx hy
  | mul x y _ _ hx hy =>
    simp only [Pi.mul_apply,map_mul]
    exact S.mul_mem hx hy
  | star x _ hx =>
    simp only [Pi.star_apply,map_star]
    exact S.star_mem' hx

lemma mixed_bounded (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (ι : L →⋆ₐ[ℂ] A) (p : I → C → L) (hi : ∀ c, ‖ι c‖ = ‖c‖)
    (hp : ∀ i c, ‖p i c‖ ≤ ‖c‖)
    (w : I → A) (hw : w ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
        Set.range (fun c (i : I) => ι (p i c)))) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i, ‖w i‖ ≤ r := by
  induction hw using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨x,rfl⟩ | ⟨c,rfl⟩
    · exact ⟨_,norm_nonneg x,fun _ => le_rfl⟩
    · exact ⟨_,norm_nonneg c,fun i => (hi _).le.trans (hp i c)⟩
  | algebraMap r => exact ⟨_,norm_nonneg (algebraMap ℂ A r),fun _ => le_rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨r,hr,hx⟩ := hx
    obtain ⟨s,hs,hy⟩ := hy
    exact ⟨r+s,add_nonneg hr hs,fun i => (norm_add_le _ _).trans (add_le_add (hx i) (hy i))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r,hr,hx⟩ := hx
    obtain ⟨s,hs,hy⟩ := hy
    exact ⟨r*s,mul_nonneg hr hs,fun i => (norm_mul_le _ _).trans
      (mul_le_mul (hx i) (hy i) (norm_nonneg _) hr)⟩
  | star x _ hx =>
    obtain ⟨r,hr,hx⟩ := hx
    exact ⟨r,hr,fun i => by rw [Pi.star_apply,norm_star]; exact hx i⟩

lemma mixed_image (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (ι : L →⋆ₐ[ℂ] A) (p : I → C → L) (hp : ∀ i c, ‖p i c‖ ≤ ‖c‖)
    (φ : A →ₗ[ℂ] E) (g : E →⋆ₐ[ℂ] B) (hg : ∀ b, ‖g b‖ = ‖b‖)
    (U : Ultrafilter I) (S : StarSubalgebra ℂ (I → B))
    (hs : ∀ b, (fun _ : I => g b) ∈ S)
    (ht : ∀ c, (fun i => g (p i c)) ∈ S)
    (hc : ∀ y : I → B, (∀ ε : ℝ, 0 < ε → ∃ s : S,
        ∀ᶠ i in (U : Filter I), ‖y i - (s : I → B) i‖ < ε) → y ∈ S)
    (hw : ∀ (J : Type) (W : (J → L) → A),
          W ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
            Set.range (fun j (c : J → L) => ι (c j))) →
          ∀ (R : J → ℝ) (ε : ℝ), 0 < ε →
            ∃ (s : Finset ((J → L) → E)), (∀ p ∈ s, p ∈ StarAlgebra.adjoin ℂ
              (Set.range (fun b _ => b) ∪ Set.range (fun j (c : J → L) => (c j : E)))) ∧
              ∀ c, (∀ j, ‖c j‖ ≤ R j) → ∃ p ∈ s, ‖φ (W c) - p c‖ < ε)
    (w : I → A) (ha : w ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
        Set.range (fun c (i : I) => ι (p i c)))) :
    (fun i => g (φ (w i))) ∈ S := by
  obtain ⟨J,v,W,hW,h⟩ := mixed C L ι p w ha
  let x (i : I) (j : J) := p i (v j)
  apply hc
  intro ε he
  obtain ⟨s,hs',hh⟩ := hw J W hW (fun j => ‖v j‖) ε he
  have h₁ : ∀ᶠ i in (U : Filter I), ∃ Q : ↥s, ‖φ (W (x i)) - Q.val (x i)‖ < ε := by
    apply Eventually.of_forall
    intro i
    obtain ⟨Q,hQ,hq⟩ := hh (x i) (fun j => hp i (v j))
    exact ⟨⟨Q,hQ⟩,hq⟩
  obtain ⟨Q,hQ⟩ := finite_choice U (fun i (Q : ↥s) => ‖φ (W (x i)) - Q.val (x i)‖ < ε) h₁
  refine ⟨⟨_,eval_target L g S x hs (fun j => ht (v j)) Q (hs' Q Q.property)⟩, ?_⟩
  filter_upwards [hQ] with i hi
  rw [← map_sub,hg,h]
  exact hi

lemma extend_contraction {D X : Type u} [Ring D] [Algebra ℂ D] [StarRing D]
    [CStarAlgebra X] (j : D →⋆ₐ[ℂ] X) (hd : DenseRange j)
    (t : D →ₗ[ℂ] B) (ht : ∀ x, ‖t x‖ ≤ ‖j x‖) :
    ∃ T : X →ₗ[ℂ] B, Continuous T ∧ (∀ x, T (j x) = t x) ∧ (∀ x, ‖T x‖ ≤ ‖x‖) := by
  have h (x y : D) : dist (t x) (t y) ≤ dist (j x) (j y) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact ht _
  let z (x : Set.range j) := x.property.choose
  have hz (x : Set.range j) : j (z x) = x := x.property.choose_spec
  let k (x : Set.range j) := t (z x)
  have hk : LipschitzWith 1 k := by
    apply LipschitzWith.mk_one
    intro x y
    exact (h (z x) (z y)).trans (by rw [hz,hz]; exact le_rfl)
  have hd' : Dense (Set.range j) := hd
  let g := hd'.extend k
  have hg : Continuous g := (hd'.uniformContinuous_extend hk.uniformContinuous).continuous
  have he (x : D) : g (j x) = t x := by
    let b : Set.range j := ⟨j x,x,rfl⟩
    change g b = t x
    unfold g
    rw [hd'.extend_eq hk.continuous]
    exact dist_le_zero.mp ((h (z b) x).trans (by rw [hz]; exact (dist_self _).le))
  have hadd (x y : X) : g (x+y) = g x + g y := by
    refine hd.induction_on₂ (isClosed_eq (hg.comp (continuous_fst.add continuous_snd))
      ((hg.comp continuous_fst).add (hg.comp continuous_snd))) ?_ x y
    intro a b
    rw [← map_add,he,map_add,he,he]
  have hsmul (r : ℂ) (x : X) : g (r • x) = r • g x := by
    refine hd.induction_on x (isClosed_eq (hg.comp (continuous_const_smul r)) (hg.const_smul r)) ?_
    intro a
    rw [← map_smul,he,map_smul,he]
  let T : X →ₗ[ℂ] B := { toFun := g, map_add' := hadd, map_smul' := hsmul }
  refine ⟨T,hg,he,fun x => hd.induction_on x (isClosed_le hg.norm continuous_norm) ?_⟩
  intro a
  change ‖g (j a)‖ ≤ ‖j a‖
  rw [he]
  exact ht _

set_option maxHeartbeats 1000000 in
lemma mixed_embedding (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (U : Ultrafilter I) (ι : L →⋆ₐ[ℂ] A) (hi : ∀ c, ‖ι c‖ = ‖c‖) (p : I → C → L)
    (pn : ∀ c, ∀ᶠ i in (U : Filter I), ‖p i c‖ = ‖c‖)
    (pa : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x+y) = p i x + p i y)
    (pm : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x*y) = p i x * p i y)
    (ps : ∀ x, ∀ᶠ i in (U : Filter I), p i (star x) = star (p i x))
    (pr : ∀ r, ∀ᶠ i in (U : Filter I), p i (algebraMap ℂ C r) = algebraMap ℂ L r)
    (D : StarSubalgebra ℂ (I → A)) (l : C → D) (hl : ∀ c i, (l c : I → A) i = ι (p i c))
    {X : Type u} [CStarAlgebra X] (j : D →⋆ₐ[ℂ] X)
    (hj : ∀ a : D, Tendsto (fun i => ‖(a : I → A) i‖) (U : Filter I) (𝓝 ‖j a‖)) :
    ∃ J : C →⋆ₐ[ℂ] X, Function.Injective J ∧ ∀ c, J c = j (l c) := by
  have hass (x y : D) (h : ∀ᶠ i in (U : Filter I), (x : I → A) i = (y : I → A) i) :
      j x = j y := by
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
    apply tendsto_nhds_unique (hj (x-y))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with i hi'
    change 0 = ‖(x : I → A) i - (y : I → A) i‖
    rw [hi', sub_self, norm_zero]
  have hr (r : ℂ) : j (l (algebraMap ℂ C r)) = algebraMap ℂ X r := by
    rw [← j.commutes]
    apply hass
    filter_upwards [pr r] with i h
    rw [hl, h]
    exact ι.commutes r
  let J : C →⋆ₐ[ℂ] X := {
    toFun c := j (l c)
    map_zero' := by simpa using hr 0
    map_one' := by simpa using hr 1
    commutes' := hr
    map_add' := fun x y => by
      rw [← map_add]
      apply hass
      filter_upwards [pa x y] with i h
      change _ = (l x : I → A) i + (l y : I → A) i
      rw [hl,hl,hl,h,map_add]
    map_mul' := fun x y => by
      rw [← map_mul]
      apply hass
      filter_upwards [pm x y] with i h
      change _ = (l x : I → A) i * (l y : I → A) i
      rw [hl,hl,hl,h,map_mul]
    map_star' := fun x => by
      rw [← map_star]
      apply hass
      filter_upwards [ps x] with i h
      change _ = star ((l x : I → A) i)
      rw [hl,hl,h,map_star] }
  have hJ (c : C) : ‖J c‖ = ‖c‖ := by
    refine tendsto_nhds_unique (hj (l c)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [pn c] with i h
    rw [hl,hi,h]
  refine ⟨J,?_,fun _ => rfl⟩
  intro x y h
  rw [← sub_eq_zero,← norm_eq_zero,← hJ,map_sub,h,sub_self,norm_zero]

-- Complete the algebra of mixed expressions. Evaluate the small map at each
-- coordinate, then use q to take its values back to the original algebra.
set_option maxHeartbeats 2000000 in
lemma descend_mixed (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (U : Ultrafilter I) (ι : L →⋆ₐ[ℂ] A) (hi : ∀ c, ‖ι c‖ = ‖c‖) (p : I → C → L)
    (pn : ∀ c, ∀ᶠ i in (U : Filter I), ‖p i c‖ = ‖c‖)
    (pa : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x+y) = p i x + p i y)
    (pm : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x*y) = p i x * p i y)
    (ps : ∀ x, ∀ᶠ i in (U : Filter I), p i (star x) = star (p i x))
    (pr : ∀ r, ∀ᶠ i in (U : Filter I), p i (algebraMap ℂ C r) = algebraMap ℂ L r)
    (pb : ∀ i c, ‖p i c‖ ≤ ‖c‖)
    (φ : A →ₗ[ℂ] E) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (hm : ∀ (c d : L) (a : A), φ (ι c * a * ι d) = (c : E) * φ a * (d : E))
    (hw : ∀ (J : Type) (W : (J → L) → A),
          W ∈ StarAlgebra.adjoin ℂ (Set.range (fun a _ => a) ∪
            Set.range (fun j (c : J → L) => ι (c j))) →
          ∀ (R : J → ℝ) (ε : ℝ), 0 < ε →
            ∃ (s : Finset ((J → L) → E)), (∀ p ∈ s, p ∈ StarAlgebra.adjoin ℂ
              (Set.range (fun b _ => b) ∪ Set.range (fun j (c : J → L) => (c j : E)))) ∧
              ∀ c, (∀ j, ‖c j‖ ≤ R j) → ∃ p ∈ s, ‖φ (W c) - p c‖ < ε)
    (g : E →⋆ₐ[ℂ] B) (hg : ∀ b, ‖g b‖ = ‖b‖)
    (S : StarSubalgebra ℂ (I → B)) (q : S →⋆ₐ[ℂ] B)
    (hq : ∀ x : S, Tendsto (fun i => ‖(x : I → B) i‖) (U : Filter I) (𝓝 ‖q x‖))
    (hs : ∀ b, ∃ t : S, (t : I → B) = (fun _ => g b) ∧ q t = g b)
    (ht : ∀ c : C, ∃ t : S, (t : I → B) = (fun i => g (p i c)) ∧ q t = (c : B))
    (hc : ∀ y : I → B, (∀ ε : ℝ, 0 < ε → ∃ s : S,
        ∀ᶠ i in (U : Filter I), ‖y i - (s : I → B) i‖ < ε) → y ∈ S)
    (n : ℕ) (a : Fin n → A) (ha : ‖∑ i, star (a i) * a i‖ ≤ 1)
    (hb : 1 < ‖∑ i, star (φ (a i)) * φ (a i)‖) :
    ∃ (X : Type u) (_ : CStarAlgebra X) (j : C →⋆ₐ[ℂ] X) (T : X →ₗ[ℂ] B),
      Function.Injective j ∧ (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      (∀ (c d : C) (x : X), T (j c * x * j d) = (c : B) * T x * (d : B)) ∧
      ∃ (n : ℕ) (x : Fin n → X), ‖∑ i, star (x i) * x i‖ ≤ 1 ∧
        1 < ‖∑ i, star (T (x i)) * T (x i)‖ := by
  let D := StarAlgebra.adjoin ℂ (Set.range (fun a (_ : I) => (a : A)) ∪
        Set.range (fun c (i : I) => ι (p i c)))
  have hB (x : D) : ∃ r : ℝ, ∀ i, ‖(x : I → A) i‖ ≤ r := by
    obtain ⟨r,_,hr⟩ := mixed_bounded C L ι p hi pb _ x.property
    exact ⟨r, hr⟩
  obtain ⟨X,inst,j,hd,hj⟩ := limit_algebra U D hB
  let l (c : C) : D := ⟨_, StarAlgebra.subset_adjoin _ _ (Or.inr ⟨c,rfl⟩)⟩
  obtain ⟨J,hinj,hJ⟩ := mixed_embedding C L U ι hi p pn pa pm ps pr D l (fun _ _ => rfl) j hj
  choose r hr hr' using ht
  choose s hs hs' using hs
  have hsm (b : E) : (fun _ : I => g b) ∈ S := hs b ▸ (s b).property
  have hrm (c : C) : (fun i => g (p i c)) ∈ S := hr c ▸ (r c).property
  let F : D →ₗ[ℂ] S := {
    toFun x := ⟨_, mixed_image C L ι p pb φ g hg U S hsm hrm hc hw _ x.property⟩
    map_add' := fun x y => by
      apply Subtype.ext
      funext i
      change g (φ ((x : I → A) i + (y : I → A) i)) = g (φ ((x : I → A) i)) + g (φ ((y : I → A) i))
      rw [map_add,map_add]
    map_smul' := fun c x => by
      apply Subtype.ext
      funext i
      change g (φ (c • (x : I → A) i)) = c • g (φ ((x : I → A) i))
      rw [map_smul,map_smul] }
  let t := q.toAlgHom.toLinearMap.comp F
  have ht' (x : D) : ‖t x‖ ≤ ‖j x‖ := by
    refine le_of_tendsto_of_tendsto' (hq (F x)) (hj x) ?_
    intro i
    exact (hg _).le.trans (hφ _)
  obtain ⟨T,hcont,hT,hbound⟩ := extend_contraction j hd t ht'
  have hbim (c d : C) (x : X) : T (J c * x * J d) = (c : B) * T x * (d : B) := by
    refine hd.induction_on x (isClosed_eq (hcont.comp
      ((continuous_const.mul continuous_id).mul continuous_const))
      ((continuous_const.mul hcont).mul continuous_const)) ?_
    intro y
    rw [hJ,hJ,← map_mul,← map_mul,hT,hT]
    have h : F (l c * y * l d) = r c * F y * r d := by
      apply Subtype.ext
      funext i
      change g (φ (ι (p i c) * (y : I → A) i * ι (p i d))) =
        (r c : I → B) i * g (φ ((y : I → A) i)) * (r d : I → B) i
      rw [hm,map_mul,map_mul,hr,hr]
    change q (F _) = (c : B) * q (F y) * (d : B)
    rw [h,map_mul,map_mul,hr',hr']
  let k : A →⋆ₐ[ℂ] D := {
    toFun b := ⟨_, StarAlgebra.subset_adjoin _ _ (Or.inl ⟨b,rfl⟩)⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl
    map_star' := fun _ => rfl }
  have hk (b : A) : ‖j (k b)‖ = ‖b‖ := tendsto_nhds_unique (hj (k b)) tendsto_const_nhds
  have htk (b : A) : T (j (k b)) = g (φ b) := by
    rw [hT]
    have he : F (k b) = s (φ b) := Subtype.ext (hs (φ b)).symm
    change q (F (k b)) = _
    rw [he,hs']
  refine ⟨X,inst,J,T,hinj,hbound,hbim,n,fun i => j (k (a i)),?_,?_⟩
  · rw [← hk] at ha
    simpa only [map_sum,map_mul,map_star] using ha
  · rw [← hg] at hb
    simpa only [map_sum,map_mul,map_star,htk] using hb

lemma closed_small (s : Set B) [Small.{0} s] : Small.{0} (closure s) := by
  have h (x : ↥(closure s)) : ∃ f : ℕ → s, Tendsto (fun n => (f n : B)) atTop (𝓝 (x : B)) := by
    obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.mp x.property
    exact ⟨fun i => ⟨_, hf i⟩, ht⟩
  choose f hf using h
  refine small_of_injective (f := f) ?_
  intro x y he
  exact Subtype.ext (tendsto_nhds_unique (hf x) (by rw [he]; exact hf y))

lemma transfer_small (D : Type u) [CStarAlgebra D] [Small.{0} D] :
    ∃ (E : Type) (_ : CStarAlgebra E) (e : E ≃⋆ₐ[ℂ] D), ∀ x : E, ‖e x‖ = ‖x‖ := by
  let E := Shrink.{0} D
  let e : E ≃ₐ[ℂ] D := Shrink.algEquiv ℂ D
  let : NormedRing E := NormedRing.induced E D e e.injective
  let : NormedAlgebra ℂ E := NormedAlgebra.induced ℂ E D e
  let : StarRing E := e.toEquiv.starRing
  have he (x : E) : e (star x) = star (e x) := e.toEquiv.apply_symm_apply _
  let f : E ≃⋆ₐ[ℂ] D := StarAlgEquiv.ofAlgEquiv e he
  let iso : E ≃ᵢ D := ⟨e.toEquiv, by intro x y; rfl⟩
  let : CStarAlgebra E := {
    toCompleteSpace := iso.completeSpace_iff.mpr inferInstance
    norm_mul_self_le x := by
      change ‖e x‖ * ‖e x‖ ≤ ‖e (star x * x)‖
      rw [map_mul, he, CStarRing.norm_star_mul_self]
    star_smul := by
      intro a b
      apply e.injective
      rw [he, map_smul, star_smul, map_smul, he] }
  exact ⟨E, inferInstance, f, fun x => rfl⟩

lemma small_star_span (s : Set B) [Small.{0} s] :
    Small.{0} ↥(StarAlgebra.adjoin ℂ s) := by
  let S := Shrink.{0} s
  let e : S ≃ s := (equivShrink _).symm
  let f : S ⊕ S → B := Sum.elim (fun x => (e x : B)) (fun x => star (e x : B))
  let F : FreeAlgebra ℂ (S ⊕ S) →ₐ[ℂ] B := FreeAlgebra.lift ℂ f
  have hf (i : S ⊕ S) : F (FreeAlgebra.ι ℂ i) = f i := by simp [F]
  have h : (StarAlgebra.adjoin ℂ s).toSubalgebra ≤ F.range := by
    rw [StarAlgebra.adjoin_toSubalgebra]
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨FreeAlgebra.ι ℂ (Sum.inl i), (hf (Sum.inl i)).trans (by simp [f,hi])⟩
    · have hx' : star x ∈ s := hx
      obtain ⟨i, hi⟩ := e.surjective ⟨star x,hx'⟩
      exact ⟨FreeAlgebra.ι ℂ (Sum.inr i), (hf (Sum.inr i)).trans (by simp [f,hi])⟩
  let g : StarAlgebra.adjoin ℂ s → Set.range F := fun x => ⟨x, h x.property⟩
  exact small_of_injective (f := g) fun x y hxy => Subtype.ext (congrArg (fun p : Set.range F => (p : B)) hxy)

lemma generated_small (s : Set B) [Small.{0} s] :
    Small.{0} ↥(StarAlgebra.adjoin ℂ s).topologicalClosure := by
  have : Small.{0} ↥(StarAlgebra.adjoin ℂ s) := small_star_span s
  exact closed_small ((StarAlgebra.adjoin ℂ s) : Set B)

-- Record only the finite operation table, scalar multiples, metric data,
-- subalgebra membership and named elements. The set of records is small.
set_option maxHeartbeats 800000 in
lemma grow (C : StarSubalgebra ℂ B) (s : Set B) [Small.{0} s] :
    ∃ t : Set B, Small.{0} t ∧ s ⊆ t ∧ ∀ F : Finset B, ∃ f : B → B,
      (∀ x, f x ∈ t) ∧ (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ x ∈ C, f x ∈ C) ∧
      (∀ x ∈ F, x ∈ s → f x = x) ∧ (∀ x ∈ F, ‖f x‖ = ‖x‖) ∧
      (∀ x ∈ F, ∀ y ∈ F, dist (f x) (f y) = dist x y) ∧
      (∀ x ∈ F, ∀ y ∈ F, x+y ∈ F → f (x+y) = f x + f y) ∧
      (∀ x ∈ F, ∀ y ∈ F, x*y ∈ F → f (x*y) = f x * f y) ∧
      (∀ x ∈ F, star x ∈ F → f (star x) = star (f x)) ∧
      (∀ (r : ℂ) (x : B), x ∈ F → r • x ∈ F → f (r • x) = r • f x) := by
  classical
  let p (x : B) : Option (Shrink.{0} s) := if h : x ∈ s then some (equivShrink _ ⟨x,h⟩) else none
  let tag (n : ℕ) (a : Fin n → B) := (fun i => p (a i), fun i => (‖a i‖, a i ∈ C),
    fun i j => (dist (a i) (a j), a j = star (a i), fun r : ℂ => a j = r • a i),
    fun i j k => (a k = a i + a j, a k = a i * a j))
  let rep (n : ℕ) (d : Set.range (tag n)) := d.property.choose
  let vals (n : ℕ) (d : Set.range (tag n)) := Set.range (rep n d)
  let t := s ∪ {0} ∪ ⋃ n, ⋃ d, vals n d
  refine ⟨t, ?_, fun x hx => Or.inl (Or.inl hx), ?_⟩
  · dsimp only [t, vals]
    infer_instance
  intro F
  let e := F.equivFin
  let a : Fin F.card → B := fun i => e.symm i
  let d : Set.range (tag F.card) := ⟨tag F.card a, a, rfl⟩
  let b := rep F.card d
  have ht : tag F.card b = tag F.card a := d.property.choose_spec
  dsimp only [tag] at ht
  simp only [Prod.mk.injEq, funext_iff, eq_iff_iff] at ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  let f (x : B) := if h : x ∈ F then b (e ⟨x,h⟩) else 0
  have atF (x : B) (hx : x ∈ F) : f x = b (e ⟨x,hx⟩) := dif_pos hx
  have orig (x : B) (hx : x ∈ F) : a (e ⟨x,hx⟩) = x := by simp [a]
  have normF (x : B) (hx : x ∈ F) : ‖f x‖ = ‖x‖ := by
    rw [atF x hx, (h₂ _).1, orig]
  refine ⟨f, ?_, ?_, ?_, ?_, normF, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ F
    · rw [atF x hx]
      exact Or.inr (Set.mem_iUnion.mpr ⟨F.card, Set.mem_iUnion.mpr ⟨d, _, rfl⟩⟩)
    · simp only [f, dif_neg hx]
      exact Or.inl (Or.inr rfl)
  · intro x
    by_cases hx : x ∈ F
    · exact (normF x hx).le
    · simp [f,hx]
  · intro x hx
    by_cases h : x ∈ F
    · rw [atF x h, (h₂ _).2, orig]
      exact hx
    · simp [f,h]
  · intro x hx hxs
    have h := h₁ (e ⟨x,hx⟩)
    rw [orig, ← atF, show p x = some (equivShrink _ ⟨x,hxs⟩) from dif_pos hxs] at h
    unfold p at h
    split at h
    · exact congrArg Subtype.val ((equivShrink _).injective (Option.some.inj h))
    · contradiction
  · intro x hx y hy
    rw [atF x hx, atF y hy, (h₃ _ _).1, orig, orig]
  · intro x hx y hy hz
    rw [atF x hx, atF y hy, atF _ hz]
    exact (h₄ _ _ _).1.mpr (by simp only [orig])
  · intro x hx y hy hz
    rw [atF x hx, atF y hy, atF _ hz]
    exact (h₄ _ _ _).2.mpr (by simp only [orig])
  · intro x hx hz
    rw [atF x hx, atF _ hz]
    exact (h₃ _ _).2.1.mpr (by simp only [orig])
  · intro r x hx hz
    rw [atF x hx, atF _ hz]
    exact ((h₃ _ _).2.2 r).mpr (by simp only [orig])

-- Iterate finite realizations, then close in norm. The approximations fix
-- each point of the resulting closed algebra in the limit.
set_option maxHeartbeats 1000000 in
lemma small_hull (C : StarSubalgebra ℂ B) (v z : B) :
    ∃ (D : StarSubalgebra ℂ B), IsClosed (D : Set B) ∧ Small.{0} D ∧ v ∈ D ∧ z ∈ D ∧
      ∃ (I : Type u) (U : Ultrafilter I) (f : I → B → B),
        (∀ i x, f i x ∈ D) ∧ (∀ i x, ‖f i x‖ ≤ ‖x‖) ∧ (∀ i x, x ∈ C → f i x ∈ C) ∧
        (∀ x ∈ D, Tendsto (fun i => f i x) (U : Filter I) (𝓝 x)) ∧
        (∀ x, ∀ᶠ i in (U : Filter I), ‖f i x‖ = ‖x‖) ∧
        (∀ᶠ i in (U : Filter I), f i 1 = 1) ∧
        (∀ x y, ∀ᶠ i in (U : Filter I), f i (x+y) = f i x + f i y) ∧
        (∀ x y, ∀ᶠ i in (U : Filter I), f i (x*y) = f i x * f i y) ∧
        (∀ x, ∀ᶠ i in (U : Filter I), f i (star x) = star (f i x)) ∧
        (∀ (r : ℂ) x, ∀ᶠ i in (U : Filter I), f i (r • x) = r • f i x) := by
  classical
  let K := {s : Set B // Small.{0} s}
  let nextS (s : K) : K := ⟨(@grow B _ C s.1 s.2).choose, (@grow B _ C s.1 s.2).choose_spec.1⟩
  let S : ℕ → K := Nat.rec (motive := fun _ => K) ⟨{v,z,1},by infer_instance⟩ (fun _ s => nextS s)
  have hS (n : ℕ) := (@grow B _ C (S n).1 (S n).2).choose_spec.2
  have hm : Monotone (fun n => (S n).1) := monotone_nat_of_le_succ (fun n => (hS n).1)
  let s := ⋃ n, (S n).1
  have : Small.{0} s := by
    have hsmall (n : ℕ) : Small.{0} (S n).1 := (S n).2
    unfold s
    infer_instance
  let D := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have hsub : s ⊆ D := fun x hx =>
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ s hx)
  have hs0 : ({v,z,1} : Set B) ⊆ s := Set.subset_iUnion (fun n => (S n).1) 0
  let I := ℕ × Finset B
  let U : Ultrafilter I := Ultrafilter.of atTop
  have ht : (U : Filter I) ≤ atTop := Ultrafilter.of_le _
  let f (i : I) := ((hS i.1).2 i.2).choose
  have hf (i : I) := ((hS i.1).2 i.2).choose_spec
  have hi (x : B) : ∀ᶠ i in (U : Filter I), x ∈ i.2 := by
    filter_upwards [(eventually_ge_atTop ((0,{x}) : I)).filter_mono ht] with i h
    exact h.2 (Finset.mem_singleton_self x)
  have hfix (x : B) (hx : x ∈ s) : ∀ᶠ i in (U : Filter I), f i x = x := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    filter_upwards [hi x, (eventually_ge_atTop ((n,∅) : I)).filter_mono ht] with i h hi
    exact (hf i).2.2.2.1 x h (hm hi.1 hn)
  have hone := hfix 1 (hs0 (by simp))
  have ha (x y : B) : ∀ᶠ i in (U : Filter I), f i (x+y) = f i x + f i y := by
    filter_upwards [hi x, hi y, hi (x+y)] with i h k l
    exact (hf i).2.2.2.2.2.2.1 x h y k l
  have hp (x y : B) : ∀ᶠ i in (U : Filter I), f i (x*y) = f i x * f i y := by
    filter_upwards [hi x, hi y, hi (x*y)] with i h k l
    exact (hf i).2.2.2.2.2.2.2.1 x h y k l
  have hst (x : B) : ∀ᶠ i in (U : Filter I), f i (star x) = star (f i x) := by
    filter_upwards [hi x, hi (star x)] with i h k
    exact (hf i).2.2.2.2.2.2.2.2.1 x h k
  have hsc (r : ℂ) (x : B) : ∀ᶠ i in (U : Filter I), f i (r • x) = r • f i x := by
    filter_upwards [hi x, hi (r • x)] with i h k
    exact (hf i).2.2.2.2.2.2.2.2.2 r x h k
  have hfix' (x : B) (hx : x ∈ StarAlgebra.adjoin ℂ s) :
      ∀ᶠ i in (U : Filter I), f i x = x := by
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx => exact hfix x hx
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      filter_upwards [hone,hsc r 1] with i h k
      rw [k,h]
    | add x y _ _ hx hy =>
      filter_upwards [hx,hy,ha x y] with i h k l
      rw [l,h,k]
    | mul x y _ _ hx hy =>
      filter_upwards [hx,hy,hp x y] with i h k l
      rw [l,h,k]
    | star x _ hx =>
      filter_upwards [hx,hst x] with i h k
      rw [k,h]
  refine ⟨D, StarSubalgebra.isClosed_topologicalClosure _, generated_small s,
    hsub (hs0 (by simp)), hsub (hs0 (by simp)), I, U, f, ?_, fun i => (hf i).2.1,
    fun i => (hf i).2.2.1, ?_, ?_, hone, ha, hp, hst, hsc⟩
  · intro i x
    exact hsub (Set.mem_iUnion.mpr ⟨i.1 + 1,(hf i).1 x⟩)
  · intro x hx
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (show x ∈ closure
      ((StarAlgebra.adjoin ℂ s) : Set B) from hx) (ε/2) (half_pos he)
    filter_upwards [hi x,hi y,hfix' y hy] with i h k hfy
    have hd : dist (f i x) (f i y) = dist x y := (hf i).2.2.2.2.2.1 x h y k
    rw [hfy] at hd
    linarith [dist_triangle_right (f i x) x y]
  · intro x
    filter_upwards [hi x] with i h
    exact (hf i).2.2.2.2.1 x h

-- An arbitrary-precision approximation determines a point by completeness.
lemma close_rep (U : Ultrafilter I) (f : I → B → B)
    (h : ∀ x y, ∀ᶠ i in (U : Filter I), dist (f i x) (f i y) = dist x y)
    (g : I → B)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ x, ∀ᶠ i in (U : Filter I), dist (g i) (f i x) < ε) :
    ∃ x, Tendsto (fun i => g i - f i x) (U : Filter I) (𝓝 0) := by
  let L := 𝓝[>] (0 : ℝ)
  have he : ∀ᶠ ε : ℝ in L, ∃ x, ∀ᶠ i in (U : Filter I), dist (g i) (f i x) < ε :=
    Eventually.mono (show ∀ᶠ ε in L, 0 < ε from self_mem_nhdsWithin) hc
  obtain ⟨y,hy⟩ := eventually_iff_exists_mem.mp he
  have hchoose : ∀ a : ↥y, ∃ x, ∀ᶠ i in (U : Filter I), dist (g i) (f i x) < a.val :=
    fun a => hy.2 _ a.property
  choose w hw using hchoose
  classical
  let z (r : ℝ) := if hr : r ∈ y then w ⟨r,hr⟩ else 0
  have hz : ∀ᶠ r in L, ∀ᶠ i in (U : Filter I), dist (g i) (f i (z r)) < r := by
    filter_upwards [hy.1] with r hr
    simpa only [z,dif_pos hr] using hw ⟨r,hr⟩
  have hz' : Cauchy (Filter.map z L) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    have hb : ∀ᶠ r in L, r < ε/2 :=
      (gt_mem_nhds (half_pos he) : ∀ᶠ r in 𝓝 0, r < ε/2).filter_mono nhdsWithin_le_nhds
    refine ⟨z '' {r | r < ε/2 ∧ ∀ᶠ i in (U : Filter I), dist (g i) (f i (z r)) < r},
      image_mem_map (hb.and hz), ?_⟩
    rintro _ ⟨r,⟨hr,h₁⟩,rfl⟩ _ ⟨s,⟨hs,h₂⟩,rfl⟩
    obtain ⟨i,⟨hu,hv⟩,hw'⟩ := ((h₁.and h₂).and (h (z r) (z s))).exists
    rw [← hw']
    linarith [dist_triangle_left (f i (z r)) (f i (z s)) (g i)]
  obtain ⟨x,hx⟩ := CompleteSpace.complete hz'
  refine ⟨x,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have hx' : Tendsto z L (𝓝 x) := hx
  obtain ⟨r,hg,hr,hd⟩ := (hz.and (((gt_mem_nhds (half_pos he) :
    ∀ᶠ r in 𝓝 0, r < ε/2).filter_mono nhdsWithin_le_nhds).and
      (Metric.tendsto_nhds.mp hx' (ε/2) (half_pos he)))).exists
  filter_upwards [hg,h (z r) x] with i hi hh
  rw [dist_zero_right, ← dist_eq_norm]
  linarith [dist_triangle (g i) (f i (z r)) (f i x)]

-- The families approximated by images of points form a star algebra.
-- Recovering that point defines a star homomorphism back to B.
set_option maxHeartbeats 1500000 in
lemma represented (D : StarSubalgebra ℂ B) (U : Ultrafilter I) (f : I → B → B)
    (hb : ∀ i x, ‖f i x‖ ≤ ‖x‖)
    (hd : ∀ x ∈ D, Tendsto (fun i => f i x) (U : Filter I) (𝓝 x))
    (hn : ∀ x, ∀ᶠ i in (U : Filter I), ‖f i x‖ = ‖x‖)
    (ha : ∀ x y, ∀ᶠ i in (U : Filter I), f i (x+y) = f i x + f i y)
    (hp : ∀ x y, ∀ᶠ i in (U : Filter I), f i (x*y) = f i x * f i y)
    (hst : ∀ x, ∀ᶠ i in (U : Filter I), f i (star x) = star (f i x))
    :
    ∃ (S : StarSubalgebra ℂ (I → B)) (q : S →⋆ₐ[ℂ] B),
      (∀ x : S, Tendsto (fun i => ‖(x : I → B) i‖) (U : Filter I) (𝓝 ‖q x‖)) ∧
      (∀ x ∈ D, ∃ t : S, (t : I → B) = (fun _ => x) ∧ q t = x) ∧
      (∀ x : B, ∃ t : S, (t : I → B) = (fun i => f i x) ∧ q t = x) ∧
      (∀ g : I → B, (∀ ε : ℝ, 0 < ε → ∃ s : S,
        ∀ᶠ i in (U : Filter I), ‖g i - (s : I → B) i‖ < ε) → g ∈ S) := by
  let R (x : I → B) (a : B) := Tendsto (fun i => x i - f i a) (U : Filter I) (𝓝 0)
  have hsub (a b : B) : ∀ᶠ i in (U : Filter I), f i (a-b) = f i a - f i b := by
    filter_upwards [ha (a-b) b] with i h
    rw [sub_add_cancel] at h
    exact eq_sub_iff_add_eq.mpr h.symm
  have hdist (a b : B) : ∀ᶠ i in (U : Filter I), dist (f i a) (f i b) = dist a b := by
    filter_upwards [hsub a b, hn (a-b)] with i h k
    rw [dist_eq_norm, ← h, k, dist_eq_norm]
  have huniq {x a b} (h : R x a) (k : R x b) : a = b := by
    unfold R at h k
    have ht := (k.sub h).norm
    have ht' : Tendsto (fun _ : I => dist a b) (U : Filter I) (𝓝 0) := by
      rw [sub_self, norm_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hdist a b] with i hi
      simp only [sub_sub_sub_cancel_left, ← dist_eq_norm, hi]
    exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht')
  have hsum {x y a b} (h : R x a) (k : R y b) : R (x+y) (a+b) := by
    unfold R at *
    have ht := h.add k
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [ha a b] with i hi
    simp only [Pi.add_apply, hi]
    abel
  have hnorm {x a} (h : R x a) : Tendsto (fun i => ‖x i‖) (U : Filter I) (𝓝 ‖a‖) := by
    unfold R at h
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendsto_nhds.mp h ε he, hn a] with i hi hi'
    rw [dist_zero_right] at hi
    rw [Real.dist_eq, ← hi']
    exact (abs_norm_sub_norm_le _ _).trans_lt hi
  have hprod {x y a b} (h : R x a) (k : R y b) : R (x*y) (a*b) := by
    have ht := hnorm h
    unfold R at h k ⊢
    have hz := (ht.mul k.norm).add (h.norm.mul_const ‖b‖)
    simp only [norm_zero, mul_zero, zero_mul, add_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hp a b] with i hi
    simp only [Pi.mul_apply, hi]
    rw [show x i * y i - f i a * f i b = x i * (y i - f i b) + (x i - f i a) * f i b by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hb i b) (norm_nonneg _))))
  have hstar {x a} (h : R x a) : R (star x) (star a) := by
    unfold R at h ⊢
    have ht := h.star
    rw [star_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hst a] with i hi
    simp only [Pi.star_apply,star_sub,hi]
  have hconst (a : B) (h : a ∈ D) : R (fun _ => a) a := by
    simpa only [sub_self] using (tendsto_const_nhds (x := a)).sub (hd a h)
  let S : StarSubalgebra ℂ (I → B) := {
    carrier := {x | ∃ a, R x a}
    add_mem' := by rintro x y ⟨a,h⟩ ⟨b,k⟩; exact ⟨_,hsum h k⟩
    mul_mem' := by rintro x y ⟨a,h⟩ ⟨b,k⟩; exact ⟨_,hprod h k⟩
    zero_mem' := ⟨0, hconst 0 D.zero_mem⟩
    one_mem' := ⟨1, hconst 1 D.one_mem⟩
    algebraMap_mem' := fun r => ⟨_, hconst _ (D.algebraMap_mem r)⟩
    star_mem' := by rintro x ⟨a,h⟩; exact ⟨_,hstar h⟩ }
  have hx (x : S) : ∃ a, R x.val a := x.property
  choose q hq using hx
  let Q : S →⋆ₐ[ℂ] B := {
    toFun := q
    map_zero' := huniq (hq _) (hconst _ D.zero_mem)
    map_one' := huniq (hq _) (hconst _ D.one_mem)
    map_add' := fun x y => huniq (hq _) (hsum (hq x) (hq y))
    map_mul' := fun x y => huniq (hq _) (hprod (hq x) (hq y))
    commutes' := fun c => huniq (hq _) (hconst _ (D.algebraMap_mem c))
    map_star' := fun x => huniq (hq _) (hstar (hq x)) }
  refine ⟨S,Q,fun x => hnorm (hq x), ?_, ?_, ?_⟩
  · intro x h
    exact ⟨⟨_,⟨x,hconst x h⟩⟩,rfl,huniq (hq _) (hconst x h)⟩
  · intro x
    have hx' : R (fun i => f i x) x := by
      simp only [R,sub_self]; exact tendsto_const_nhds
    exact ⟨⟨_,⟨x,hx'⟩⟩,rfl,huniq (hq _) hx'⟩
  · intro g hg
    apply close_rep U f hdist g
    intro ε he
    obtain ⟨x,h⟩ := hg (ε/2) (half_pos he)
    refine ⟨q x, ?_⟩
    filter_upwards [h, Metric.tendsto_nhds.mp (hq x) _ (half_pos he)] with i hi hi'
    rw [dist_zero_right, ← dist_eq_norm] at hi'
    rw [← dist_eq_norm] at hi
    linarith [dist_triangle (g i) ((x : I → B) i) (f i (q x))]

lemma reflect_le [PartialOrder B] [StarOrderedRing B] [PartialOrder E] [StarOrderedRing E]
    (g : E →⋆ₐ[ℂ] B) (hg : Isometry g) (x y : E) (h : g x ≤ g y) : x ≤ y := by
  have h' : 0 ≤ g (y-x) := by rw [map_sub]; exact sub_nonneg.mpr h
  have hs : IsSelfAdjoint (y-x) := hg.injective (by rw [map_star,h'.isSelfAdjoint.star_eq])
  apply sub_nonneg.mp
  apply (CFC.posPart_eq_self _).mp
  apply hg.injective
  rw [CFC.posPart_def,NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) g _ (y-x) (hφ := hg.continuous)
    (ha := hs) (hφa := h'.isSelfAdjoint)]
  exact (CFC.posPart_eq_self _).mpr h'

lemma recover_mul (S : StarSubalgebra ℂ (I → B)) (q : S →⋆ₐ[ℂ] B)
    (U : Ultrafilter I) (hq : ∀ x : S, Tendsto (fun i => ‖(x : I → B) i‖) (U : Filter I) (𝓝 ‖q x‖))
    (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (g : E →⋆ₐ[ℂ] B) (p : I → C → L)
    (hs : ∀ b, ∃ t : S, (t : I → B) = (fun _ => g b) ∧ q t = g b)
    (ht : ∀ c : C, ∃ t : S, (t : I → B) = (fun i => g (p i c)) ∧ q t = (c : B))
    (a : E) (c : C) (b : E)
    (h : Tendsto (fun i => g a * g (p i c)) (U : Filter I) (𝓝 (g b))) :
    g b = g a * (c : B) := by
  obtain ⟨r,hr,hr'⟩ := hs a
  obtain ⟨s,hs,hs'⟩ := hs b
  obtain ⟨t,ht,ht'⟩ := ht c
  have h0 : ‖q (r*t-s)‖ = 0 := by
    apply tendsto_nhds_unique (hq _)
    have h₁ := (h.sub (tendsto_const_nhds (x := g b))).norm
    rw [sub_self,norm_zero] at h₁
    refine h₁.congr' (Eventually.of_forall fun i => ?_)
    change _ = ‖(r : I → B) i * (t : I → B) i - (s : I → B) i‖
    rw [hr,hs,ht]
  rw [map_sub,map_mul,hr',hs',ht',norm_eq_zero,sub_eq_zero] at h0
  exact h0.symm

-- Compact coefficient ranges allow the smaller representation to lift.
set_option maxHeartbeats 1000000 in
lemma compact_pull (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (U : Ultrafilter I) (p : I → C → L)
    (pa : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x+y) = p i x + p i y)
    (pm : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x*y) = p i x * p i y)
    (ps : ∀ x, ∀ᶠ i in (U : Filter I), p i (star x) = star (p i x))
    (pr : ∀ r, ∀ᶠ i in (U : Filter I), p i (algebraMap ℂ C r) = algebraMap ℂ L r)
    (pb : ∀ i c, ‖p i c‖ ≤ ‖c‖)
    {n : ℕ} (ρ : L →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) L)
    (hr : (∀ R : ℝ, ∀ i j, ∃ K : Set L, IsCompact K ∧ ∀ c : L, ‖c‖ ≤ R → ρ c i j ∈ K)) :
    ∃ σ : C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) L,
      ∀ c j k, Tendsto (fun i => ρ (p i c) j k) (U : Filter I) (𝓝 (σ c j k)) := by
  have ht (c : C) (j k : Fin n) :
      ∃ y : L, Tendsto (fun i => ρ (p i c) j k) (U : Filter I) (𝓝 y) := by
    obtain ⟨K,hK,hρ⟩ := hr ‖c‖ j k
    obtain ⟨b,_,hb⟩ := isCompact_iff_ultrafilter_le_nhds.mp hK
      (U.map (fun i => ρ (p i c) j k)) (le_principal_iff.mpr
        (show ∀ᶠ i in (U : Filter I), ρ (p i c) j k ∈ K from
          Eventually.of_forall fun i => hρ _ (pb i c)))
    exact ⟨b,hb⟩
  choose y hy using ht
  let R (c : C) := CStarMatrix.ofMatrix (Matrix.of (y c))
  have hR (c : C) (j k : Fin n) :
      Tendsto (fun i => ρ (p i c) j k) (U : Filter I) (𝓝 (R c j k)) := hy c j k
  have hsc (r : ℂ) : R (algebraMap ℂ C r) = algebraMap ℂ (CStarMatrix (Fin n) (Fin n) L) r := by
    apply CStarMatrix.ext; intro j k
    apply tendsto_nhds_unique (hR _ j k)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [pr r] with i hi
    rw [hi]
    exact congrArg (fun x : CStarMatrix (Fin n) (Fin n) L => x j k) (ρ.commutes r).symm
  let σ : C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) L := {
    toFun := R
    map_zero' := by simpa using hsc 0
    map_one' := by simpa using hsc 1
    commutes' := hsc
    map_add' := fun x y => by
      apply CStarMatrix.ext; intro j k
      refine tendsto_nhds_unique (hR _ j k) (((hR x j k).add (hR y j k)).congr' ?_)
      filter_upwards [pa x y] with i hi
      rw [hi,map_add]; rfl
    map_mul' := fun x y => by
      apply CStarMatrix.ext; intro j k
      rw [CStarMatrix.mul_apply]
      refine tendsto_nhds_unique (hR _ j k) ((tendsto_finsetSum Finset.univ
        (fun t _ => (hR x j t).mul (hR y t k))).congr' ?_)
      filter_upwards [pm x y] with i hi
      rw [hi,map_mul,CStarMatrix.mul_apply]
    map_star' := fun x => by
      apply CStarMatrix.ext; intro j k
      rw [CStarMatrix.star_apply]
      refine tendsto_nhds_unique (hR _ j k) ((hR x k j).star.congr' ?_)
      filter_upwards [ps x] with i hi
      rw [hi,map_star,CStarMatrix.star_apply] }
  exact ⟨σ,hR⟩

lemma lift_entries (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (g : E →⋆ₐ[ℂ] B) (hg : ∀ b : L, g b ∈ C)
    {n : ℕ} (σ : C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) L) :
    ∃ τ : C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) C, ∀ c i j, (τ c i j : B) = g (σ c i j) := by
  let r : L →⋆ₐ[ℂ] C := {
    toFun b := ⟨_,hg b⟩
    map_zero' := Subtype.ext (map_zero g)
    map_one' := Subtype.ext (map_one g)
    map_add' := fun x y => Subtype.ext (map_add g (x : E) (y : E))
    map_mul' := fun x y => Subtype.ext (map_mul g (x : E) (y : E))
    commutes' := fun c => Subtype.ext (g.commutes c)
    map_star' := fun x => Subtype.ext (map_star g (x : E)) }
  let τ : C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) C := {
    toFun c := (σ c).map r
    map_zero' := by
      apply CStarMatrix.ext; intro i j
      simp
    map_one' := by
      apply CStarMatrix.ext; intro i j
      simp [CStarMatrix.one_apply,apply_ite r]
    map_add' := fun x y => by
      apply CStarMatrix.ext; intro i j
      simp
    map_mul' := fun x y => by
      apply CStarMatrix.ext; intro i j
      simp [CStarMatrix.mul_apply,map_sum]
    commutes' := fun c => by
      apply CStarMatrix.ext; intro i j
      have he : σ (algebraMap ℂ C c) = _ := σ.commutes c
      rw [he,CStarMatrix.map_apply,CStarMatrix.algebraMap_apply,CStarMatrix.algebraMap_apply]
      split
      · exact r.commutes c
      · exact map_zero r
    map_star' := fun x => by
      apply CStarMatrix.ext; intro i j
      rw [map_star, CStarMatrix.map_apply, CStarMatrix.star_apply, CStarMatrix.star_apply,
        CStarMatrix.map_apply, map_star] }
  exact ⟨τ,fun _ _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
lemma lift_covariance (C : StarSubalgebra ℂ B) (L : StarSubalgebra ℂ E)
    (U : Ultrafilter I) (p : I → C → L)
    (pa : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x+y) = p i x + p i y)
    (pm : ∀ x y, ∀ᶠ i in (U : Filter I), p i (x*y) = p i x * p i y)
    (ps : ∀ x, ∀ᶠ i in (U : Filter I), p i (star x) = star (p i x))
    (pr : ∀ r, ∀ᶠ i in (U : Filter I), p i (algebraMap ℂ C r) = algebraMap ℂ L r)
    (pb : ∀ i c, ‖p i c‖ ≤ ‖c‖)
    (g : E →⋆ₐ[ℂ] B) (hg : ∀ b : L, g b ∈ C) (hi : Isometry g)
    (S : StarSubalgebra ℂ (I → B)) (q : S →⋆ₐ[ℂ] B)
    (hq : ∀ x : S, Tendsto (fun i => ‖(x : I → B) i‖) (U : Filter I) (𝓝 ‖q x‖))
    (hs : ∀ b, ∃ t : S, (t : I → B) = (fun _ => g b) ∧ q t = g b)
    (ht : ∀ c : C, ∃ t : S, (t : I → B) = (fun i => g (p i c)) ∧ q t = (c : B))
    {n : ℕ} (ρ : L →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) L)
    (hr : (∀ R : ℝ, ∀ i j, ∃ K : Set L, IsCompact K ∧ ∀ c : L, ‖c‖ ≤ R → ρ c i j ∈ K)) (l : Fin n → E)
    (hl : ∀ c : L, ∀ j, ∑ k, (ρ c j k : E) * l k = l j * (c : E)) :
    ∃ τ : C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) C,
      ∀ c : C, ∀ j, ∑ k, (τ c j k : B) * g (l k) = g (l j) * (c : B) := by
  obtain ⟨σ,hσ⟩ := compact_pull C L U p pa pm ps pr pb ρ hr
  obtain ⟨τ,hτ⟩ := lift_entries C L g hg σ
  refine ⟨τ,fun c j => ?_⟩
  let b := ∑ k, (σ c j k : E) * l k
  have he : ∑ k, (τ c j k : B) * g (l k) = g b := by
    simp only [b, hτ, map_sum, map_mul]
  rw [he]
  apply recover_mul S q U hq C L g p hs ht
  have ht' : Tendsto (fun i => ∑ k, (ρ (p i c) j k : E) * l k) (U : Filter I) (𝓝 b) :=
    tendsto_finsetSum Finset.univ fun k _ =>
      ((continuous_subtype_val.tendsto _).comp (hσ c j k)).mul_const _
  refine ((hi.continuous.tendsto b).comp ht').congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,hl,map_mul]

set_option maxHeartbeats 2200000 in
lemma realize_gap [PartialOrder B] [StarOrderedRing B]
    (h : H2) (C : StarSubalgebra ℂ B) (hc : IsClosed (C : Set B))
    (v z : B) (k : ℝ) (hv : star v * v = 1) (hu : v * star v = 1)
    (hz : 0 ≤ z) (hzn : z ≠ 0) (hk : 0 ≤ k) (hk' : k < 2)
    (hgap : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
        let w := ((x : B) + (y : B) * v) * z
        star w * w ≤ k • (star z * z))
    (hpair : ∀ (n : ℕ) (b : Fin n → B) (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) C),
        let l := Fin.append (fun i => z * b i) (fun i => v * (z * b i))
        (∀ c : C, ∀ i, ∑ j, (ρ c i j : B) * l j = l i * (c : B)) → ∀ i, z * b i = 0) :
    ∃ (X : Type u) (_ : CStarAlgebra X) (j : C →⋆ₐ[ℂ] X) (T : X →ₗ[ℂ] B),
      Function.Injective j ∧ (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      (∀ (c d : C) (x : X), T (j c * x * j d) = (c : B) * T x * (d : B)) ∧
      ∃ (n : ℕ) (x : Fin n → X), ‖∑ i, star (x i) * x i‖ ≤ 1 ∧
        1 < ‖∑ i, star (T (x i)) * T (x i)‖ := by
  obtain ⟨D,hD,hsD,hvD,hzD,I,U,f,hf,hb,hc',hd,hn,ho,ha,hp,hst,hsc⟩ := small_hull C v z
  obtain ⟨S,q,hq,hconst,hvar,hclose⟩ := represented D U f hb hd hn ha hp hst
  obtain ⟨E,instE,e,he⟩ := transfer_small D
  let : PartialOrder E := CStarAlgebra.spectralOrder E
  let : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  let g : E →⋆ₐ[ℂ] B := D.subtype.comp e.toStarAlgHom
  have hg (b : E) : ‖g b‖ = ‖b‖ := he b
  have hi : Isometry g := by
    refine isometry_iff_dist_eq.mpr fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg]
  have gm (a : ℝ) (b : E) : g (a • b) = a • g b := by
    rw [← Complex.coe_smul, map_smul,Complex.coe_smul]
  let L := StarSubalgebra.comap g C
  have hL : IsClosed (L : Set E) := hc.preimage hi.continuous
  let r : L → C := fun c => ⟨g c, c.property⟩
  let v' := e.symm ⟨v,hvD⟩
  let z' := e.symm ⟨z,hzD⟩
  have hv' : g v' = v := congrArg Subtype.val (e.apply_symm_apply _)
  have hz' : g z' = z := congrArg Subtype.val (e.apply_symm_apply _)
  have htest (x y : L)
      (hxy : (x : E) * star (x : E) + (y : E) * star (y : E) ≤ 1) :
      let w := ((x : E) + (y : E) * v') * z'
      star w * w ≤ k • (star z' * z') := by
    have hs : (r x : B) * star (r x : B) + (r y : B) * star (r y : B) ≤ 1 := by
      apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (add_nonneg (mul_star_self_nonneg _) (mul_star_self_nonneg _))).mp
      have ht := (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (add_nonneg (mul_star_self_nonneg _) (mul_star_self_nonneg _))).mpr hxy
      rw [← hg,map_add,map_mul,map_mul,map_star,map_star] at ht
      exact ht
    dsimp only
    apply reflect_le g hi
    simp only [map_mul,map_add,map_star,gm,hv',hz']
    exact hgap (r x) (r y) hs
  let p (i : I) (c : C) : L := ⟨e.symm ⟨f i c,hf i c⟩, by
    change g (e.symm ⟨f i c,hf i c⟩) ∈ C
    rw [show g (e.symm ⟨f i c,hf i c⟩) = f i c from congrArg Subtype.val (e.apply_symm_apply _)]
    exact hc' i c c.property⟩
  have pval (i : I) (c : C) : g (p i c) = f i c := congrArg Subtype.val (e.apply_symm_apply _)
  have pnorm (i : I) (c : C) : ‖p i c‖ = ‖f i c‖ := by rw [← pval, hg]; rfl
  have pn (c : C) : ∀ᶠ i in (U : Filter I), ‖p i c‖ = ‖c‖ := by
    filter_upwards [hn c] with i h
    rw [pnorm,h]; rfl
  have pa (x y : C) : ∀ᶠ i in (U : Filter I), p i (x+y) = p i x + p i y := by
    filter_upwards [ha x y] with i h
    apply Subtype.ext
    apply hi.injective
    change g (p i (x+y)) = g ((p i x : E) + p i y)
    rw [map_add, pval, pval, pval]
    exact h
  have pm (x y : C) : ∀ᶠ i in (U : Filter I), p i (x*y) = p i x * p i y := by
    filter_upwards [hp x y] with i h
    apply Subtype.ext
    apply hi.injective
    change g (p i (x*y)) = g ((p i x : E) * p i y)
    rw [map_mul, pval, pval, pval]
    exact h
  have ps (x : C) : ∀ᶠ i in (U : Filter I), p i (star x) = star (p i x) := by
    filter_upwards [hst x] with i h
    apply Subtype.ext
    apply hi.injective
    change g (p i (star x)) = g (star (p i x : E))
    rw [map_star,pval,pval]
    exact h
  have pr (a : ℂ) : ∀ᶠ i in (U : Filter I), p i (algebraMap ℂ C a) = algebraMap ℂ L a := by
    filter_upwards [hsc a 1,ho] with i h h1
    apply Subtype.ext
    apply hi.injective
    change g (p i (algebraMap ℂ C a)) = g (algebraMap ℂ E a)
    rw [pval,Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rw [h1] at h
    exact h
  have hs (b : E) : ∃ t : S, (t : I → B) = (fun _ => g b) ∧ q t = g b :=
    hconst _ (e b).property
  have ht (c : C) : ∃ t : S, (t : I → B) = (fun i => g (p i c)) ∧ q t = (c : B) := by
    simp only [pval]
    exact hvar c
  have pb (i : I) (c : C) : ‖p i c‖ ≤ ‖c‖ := (pnorm i c).le.trans (hb i c)
  have hpair' : ∀ (n : ℕ) (b : Fin n → E) (ρ : L →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) L),
        (∀ R : ℝ, ∀ i j, ∃ K : Set L, IsCompact K ∧ ∀ c : L, ‖c‖ ≤ R → ρ c i j ∈ K) →
        let l := Fin.append (fun i => z' * b i) (fun i => v' * (z' * b i))
        (∀ c : L, ∀ i, ∑ j, (ρ c i j : E) * l j = l i * (c : E)) → ∀ i, z' * b i = 0 := by
    intro n b ρ hr l hl
    obtain ⟨τ,hτ⟩ := lift_covariance C L U p pa pm ps pr pb g (fun x => x.property)
      hi S q hq hs ht ρ hr l hl
    let a (i : Fin n) := g (b i)
    let d := Fin.append (fun i => z * a i) (fun i => v * (z * a i))
    have hde (i) : g (l i) = d i := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [l, d, a, Fin.append_left, Fin.append_right, map_mul, hz', hv']
    have he' : ∀ c : C, ∀ i, ∑ j, (τ c i j : B) * d j = d i * (c : B) := by
      simpa only [hde] using hτ
    intro i
    apply hi.injective
    rw [map_mul,hz',map_zero]
    exact hpair n a τ he' i
  obtain ⟨A,instA,ι,φ,hι,hφ,hm,⟨n,a,ha',hb'⟩,hw⟩ := h E L hL v' z' k
    (hi.injective (by rw [map_mul,map_star,hv',hv,map_one]))
    (hi.injective (by rw [map_mul,map_star,hv',hu,map_one]))
    (reflect_le g hi _ _ (by rw [map_zero,hz']; exact hz))
    (fun h0 => hzn (by rw [← hz',h0,map_zero])) hk hk' htest hpair'
  exact descend_mixed C L U ι hι p pn pa pm ps pr pb φ hφ hm hw g hg S q hq hs ht hclose n a ha' hb'

lemma rotate_small (h : H1) (a b : B)
    (ht : ∀ r s : ℝ, r ^ 2 + s ^ 2 = 1 →
      ∀ v : B, star v * v = 1 → v * star v = 1 →
      ‖(r • a + s • b) + star v * (r • b - s • a)‖ ^ 2 ≤ 2) :
    ‖star a * a + star b * b‖ ≤ 1 := by
  let s : Set B := Set.range ![a,b]
  let D := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have : IsClosed (D : Set B) := StarSubalgebra.isClosed_topologicalClosure _
  have : Small.{0} D := generated_small s
  obtain ⟨E,inst,e,he⟩ := transfer_small D
  let F : E →⋆ₐ[ℂ] B := D.subtype.comp e.toStarAlgHom
  have hn (x : E) : ‖F x‖ = ‖x‖ := he x
  have hm (t : ℝ) (x : E) : F (t • x) = t • F x := by
    rw [← Complex.coe_smul, ← Complex.coe_smul t (F x), map_smul]
  have hg (x : B) (hx : x ∈ s) : ∃ y, F y = x := by
    have hD : x ∈ D := StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ s hx)
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hD⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  obtain ⟨c,hc⟩ := hg a ⟨0, rfl⟩
  obtain ⟨d,hd⟩ := hg b ⟨1, rfl⟩
  have hcd := h E c d (by
    intro r s hrs v hv hv'
    rw [← hn]
    simp only [map_add, map_mul, map_sub, map_star, hm, hc, hd]
    exact ht r s hrs (F v) (by rw [← map_star, ← map_mul, hv, map_one])
      (by rw [← map_star, ← map_mul, hv', map_one]))
  rw [← hn] at hcd
  simpa only [map_add, map_mul, map_star, hc, hd] using hcd

set_option maxHeartbeats 700000 in
lemma column_bound [PartialOrder B] [StarOrderedRing B]
    {n : ℕ} (k : Fin n) (a : Fin n → B)
    (M : CStarMatrix (Fin n) (Fin n) B) (hm : ∀ i j, M i j = if j = k then a i else 0) :
    ‖M‖ ≤ 1 ↔ ‖∑ i, star (a i) * a i‖ ≤ 1 := by
  let t := ∑ i, star (a i) * a i
  have h (i j : Fin n) : (star M * M) i j = if i = k ∧ j = k then t else 0 := by
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, hm, hi, hj, t]
  constructor
  · intro hl
    have hu : ‖(star M * M) k k‖ ≤ 1 := CStarMatrix.norm_entry_le_norm.trans (by
      rw [CStarRing.norm_star_mul_self]
      exact mul_le_one₀ hl (norm_nonneg _) hl)
    simpa only [h, and_self, if_true,t] using hu
  · intro hl
    have ht : 0 ≤ 1 - t := sub_nonneg.mpr
      ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (Finset.sum_nonneg
        (fun i _ => star_mul_self_nonneg (a i)))).mp hl)
    let b := CFC.sqrt (1-t)
    have hb : star b * b = 1 - t := by
      rw [show b = CFC.sqrt (1-t) from rfl,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ ht]
    let W : CStarMatrix (Fin n) (Fin n) B :=
      CStarMatrix.ofMatrix (Matrix.of fun i j => if i = j then (if i = k then b else 1) else 0)
    have hf : 1 - star M * M = star W * W := by
      ext i j : 2
      rw [CStarMatrix.sub_apply, CStarMatrix.one_apply,h,CStarMatrix.mul_apply,
        Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst j
          by_cases hi : i = k <;> simp [W,CStarMatrix.star_apply,hi,hb]
        · by_cases hi : i = k
          · subst i
            simp [W,CStarMatrix.star_apply,hij,Ne.symm hij]
          · simp [W,CStarMatrix.star_apply,hij,hi]
      · intro p _ hpi
        simp [W,CStarMatrix.star_apply,hpi]
      · simp
    rw [← sq_le_one_iff₀ (norm_nonneg _),sq,← CStarRing.norm_star_mul_self,
      CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _), ← sub_nonneg,hf]
    exact star_mul_self_nonneg _

lemma gap_contradiction {X : Type u} [CStarAlgebra X] (T : X →ₗ[ℂ] B)
    (he : operatorNorm T = cbNorm T)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (n : ℕ) (a : Fin n → X) (ha : ‖∑ i, star (a i) * a i‖ ≤ 1)
    (hb : 1 < ‖∑ i, star (T (a i)) * T (a i)‖) : False := by
  let : PartialOrder X := CStarAlgebra.spectralOrder X
  let : StarOrderedRing X := CStarAlgebra.spectralOrderedRing X
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  rcases isEmpty_or_nonempty (Fin n) with h | hfin
  · norm_num at hb
  obtain ⟨k⟩ := hfin
  let M : CStarMatrix (Fin n) (Fin n) X :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => if j = k then a i else 0)
  have hm : ‖M‖ ≤ 1 := (column_bound k a M (fun _ _ => rfl)).mpr ha
  have hu : operatorNorm T ≤ ENNReal.ofReal 1 :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal ((hT x.1).trans x.2)
  have hl : ENNReal.ofReal ‖M.map T‖ ≤ cbNorm T := by
    unfold cbNorm
    exact le_iSup_of_le n (le_iSup_of_le ⟨M, hm⟩ le_rfl)
  rw [he] at hu
  have ho := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp (hl.trans hu)
  apply (not_lt.mpr ((column_bound k (fun i => T (a i)) (M.map T) ?_).mp ho)) hb
  intro i j
  simp [M,apply_ite T]

end Transport

-- The column argument and the matrix corner construction below adapt
-- Cameron-Lyons, NormingColumns.lean, notes 3318276, 3318278-3318281
-- on mo-15775. The formulation of the problem is due to Toolbloxindex.
variable {B : Type u} [CStarAlgebra B] (C : StarSubalgebra ℂ B)
open CStarModule WithCStarModule
open scoped InnerProductSpace
variable {n : ℕ}

lemma val_mul (x y : C) : ((x * y : C) : B) = (x : B) * (y : B) := rfl

lemma combine (x y u a b : B) (hu : u * star u = 1) (r : ℝ) :
    let d := a + star u * b
    let e := a - star u * b
    (r+1) • (x * d + y * (u * d)) =
      (2 : ℝ) • (x * a + y * b) + (x * (r • d - e) + y * (u * (r • d + e))) := by
  dsimp only
  simp only [mul_add, mul_sub, mul_smul_comm, ← mul_assoc u (star u), hu, one_mul]
  module

lemma rotated_row (x y : B) (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) :
    (r • x - s • y) * star (r • x - s • y) + (s • x + r • y) * star (s • x + r • y)
      = x * star x + y * star y := by
  calc
    _ = (r ^ 2 + s ^ 2) • (x * star x + y * star y) := by
      simp only [star_sub, star_add, star_smul, star_trivial, sub_mul, add_mul, mul_sub,
        mul_add, smul_mul_assoc, mul_smul_comm]
      module
    _ = _ := by rw [hrs, one_smul]

lemma row_sqrt_aux {A : Type*} [CStarAlgebra A] (x y : A) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : Aˣ, (r : A) * star (r : A) = x * star x + y * star y + algebraMap ℝ A ε := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let s : A := x * star x + y * star y + algebraMap ℝ A ε
  have hs : IsStrictlyPositive s := IsStrictlyPositive.nonneg_add
    (add_nonneg (mul_star_self_nonneg x) (mul_star_self_nonneg y))
    (isStrictlyPositive_algebraMap hε)
  obtain ⟨r, hr⟩ := (IsStrictlyPositive.sqrt _ hs).isUnit
  refine ⟨r, ?_⟩
  rw [hr, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs.nonneg]

/-- Regularize the row square inside C, so the normalizing multiplier
still lies in the subalgebra. -/
lemma row_sqrt [IsClosed (C : Set B)] (x y : C) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : Cˣ, ((r : C) : B) * star ((r : C) : B) =
      (x : B) * star (x : B) + (y : B) * star (y : B) + algebraMap ℝ B ε := by
  obtain ⟨r, he⟩ := row_sqrt_aux x y ε hε
  refine ⟨r, ?_⟩
  have hh : ((algebraMap ℝ C ε : C) : B) = algebraMap ℝ B ε := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
      ← Complex.coe_smul ε (1 : B)]
    rfl
  rw [← hh]
  exact congrArg (fun q : C => (q : B)) he

lemma family_lower (d : B) (u : B) (hu : star u * u = 1) (g : Fin n → B) :
    let l := Fin.append (fun i => d * g i) (fun i => u * (d * g i))
    ‖∑ i, star (l i) * l i‖ = 2 * ‖∑ i, star (d * g i) * (d * g i)‖ := by
  dsimp only
  have hu1 (z : B) : star (u * z) * (u * z) = star z * z := by
    rw [star_mul, mul_assoc, ← mul_assoc (star u), hu, one_mul]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hu1]
  rw [← two_smul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma rotated_bound [PartialOrder B] (a b : B)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * a + (y : B) * b‖ ≤ 1) (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) :
    ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * (r • a + s • b) + (y : B) * (r • b - s • a)‖ ≤ 1 := by
  intro x y hxy
  have mk (z : C) (t : ℝ) : t • (z : B) ∈ C := by
    rw [← Complex.coe_smul]
    exact C.smul_mem z.property _
  let p : C := ⟨r • (x : B) - s • (y : B), C.sub_mem (mk x r) (mk y s)⟩
  let q : C := ⟨s • (x : B) + r • (y : B), C.add_mem (mk x s) (mk y r)⟩
  have hpq : (p : B) * star (p : B) + (q : B) * star (q : B) ≤ 1 :=
    (rotated_row (x : B) y r s hrs).trans_le hxy
  have eq : (x : B) * (r • a + s • b) + (y : B) * (r • b - s • a) =
      (p : B) * a + (q : B) * b := by
    dsimp [p,q]
    simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm]
    abel
  rw [eq]
  exact hb p q hpq

section Ordered
variable [PartialOrder B] [StarOrderedRing B]

lemma with_unit_bound (h : (∀ a b : B, (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
    star ((x : B) * a + (y : B) * b) * ((x : B) * a + (y : B) * b) ≤ 1) →
      star a * a + star b * b ≤ 1)) (a b : B) (r : Bˣ)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      star ((x : B) * a + (y : B) * b) * ((x : B) * a + (y : B) * b) ≤
        star (r : B) * (r : B)) :
    star a * a + star b * b ≤ star (r : B) * (r : B) := by
  have h1 := h (a * ↑r⁻¹) (b * ↑r⁻¹) (by
    intro x y hxy
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    have h2 := star_left_conjugate_le_conjugate (hb x y hxy) (↑r⁻¹ : B)
    have e (c d : B) : star d * (star c * c) * d = star (c * d) * (c * d) := by
      simp only [star_mul, mul_assoc]
    simpa only [e, r.mul_inv, star_one, one_mul] using h2)
  have h2 := star_left_conjugate_le_conjugate h1 (↑r : B)
  have cancel (a : B) : star (r : B) * (star (a * ↑r⁻¹) * (a * ↑r⁻¹)) * ↑r = star a * a := by
    rw [← mul_assoc, ← star_mul, mul_assoc, mul_assoc a, r.inv_mul, mul_one]
  simpa only [mul_add, add_mul, cancel, mul_one] using h2

open Filter Topology

/-- The bound can be any element of the algebra. We regularize it from above
and use the inverse of its positive square root on the right. -/
lemma binary_order (h : (∀ a b : B, (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
    star ((x : B) * a + (y : B) * b) * ((x : B) * a + (y : B) * b) ≤ 1) →
      star a * a + star b * b ≤ 1)) (a b d : B)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      star ((x : B) * a + (y : B) * b) * ((x : B) * a + (y : B) * b) ≤ d) :
    star a * a + star b * b ≤ d := by
  have hd : 0 ≤ d := (star_mul_self_nonneg _).trans (hb 0 0 (by simp))
  have lim : Tendsto (fun t : ℝ => d + algebraMap ℝ B t) (𝓝[>] 0) (𝓝 d) := by
    have hc : Continuous (fun t : ℝ => d + algebraMap ℝ B t) :=
      continuous_const.add (continuous_algebraMap ℝ B)
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs : IsStrictlyPositive (algebraMap ℝ B t) := isStrictlyPositive_algebraMap (show 0 < t from ht)
  have hp := IsStrictlyPositive.nonneg_add hd hs
  obtain ⟨r, hr⟩ := (IsStrictlyPositive.sqrt _ hp).isUnit
  have he : star (r : B) * (r : B) = d + algebraMap ℝ B t := by
    rw [hr, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hp.nonneg]
  rw [← he]
  exact with_unit_bound C h a b r fun x y hxy =>
    (hb x y hxy).trans (he.symm ▸ le_add_of_nonneg_right hs.nonneg)

/-- Compose a contractive two-entry row with a contractive tail. -/
lemma row_step (x y : C) (z : Fin n → C)
    (hxy : (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1)
    (hz : ∑ i, (z i : B) * star (z i : B) ≤ 1) :
    let w : Fin (n+1) → C := Fin.cons x (fun i => y * z i)
    ∑ i, (w i : B) * star (w i : B) ≤ 1 := by
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, val_mul C, star_mul]
  refine le_trans (add_le_add_right ?_ _) hxy
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_one, mul_assoc] using
    star_right_conjugate_le_conjugate hz (y : B)

lemma finite_order (h : (∀ a b : B, (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
    star ((x : B) * a + (y : B) * b) * ((x : B) * a + (y : B) * b) ≤ 1) →
      star a * a + star b * b ≤ 1)) (a : Fin n → B) (d : B)
    (hb : ∀ z : Fin n → C, (∑ i, (z i : B) * star (z i : B)) ≤ 1 →
      star (∑ i, (z i : B) * a i) * (∑ i, (z i : B) * a i) ≤ d) :
    ∑ i, star (a i) * a i ≤ d := by
  induction n generalizing d with
  | zero => simpa using hb 0 (by simp)
  | succ n ih =>
    rw [Fin.sum_univ_succ, add_comm, ← le_sub_iff_add_le]
    apply ih (fun i => a i.succ)
    intro z hz
    rw [le_sub_iff_add_le, add_comm]
    apply binary_order C h
    intro x y hxy
    have hw := hb (Fin.cons x (fun i => y * z i)) (row_step C x y z hxy hz)
    rw [Fin.sum_univ_succ] at hw
    simpa only [Fin.cons_zero, Fin.cons_succ, val_mul C, Finset.mul_sum,
      mul_assoc] using hw

/-- Cauchy-Schwarz for a row of length two. -/
lemma row_two (x y a b : B) (h : x * star x + y * star y ≤ 1) :
    ‖x * a + y * b‖ ^ 2 ≤ ‖star a * a + star b * b‖ := by
  let w : C⋆ᵐᵒᵈ(B, Fin 2 → B) := (equiv B _).symm ![x, y]
  let v : C⋆ᵐᵒᵈ(B, Fin 2 → B) := (equiv B _).symm ![star a, star b]
  have hw : ‖w‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), pi_norm_sq]
    simpa [w, Fin.sum_univ_two, inner_def] using
      (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (add_nonneg (mul_star_self_nonneg x) (mul_star_self_nonneg y))).mpr h
  have h1 : ‖⟪v, w⟫_B‖ ≤ ‖v‖ := (CStarModule.norm_inner_le (C⋆ᵐᵒᵈ(B, Fin 2 → B))).trans
    (mul_le_of_le_one_right (norm_nonneg _) hw)
  have h2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
  rw [pi_norm_sq v] at h2
  simpa [pi_inner, inner_def, v, w, Fin.sum_univ_two] using h2

lemma residual (x y u a b : B) (hu : star u * u = 1)
    (h : x * star x + y * star y ≤ 1) (r : ℝ) :
    ‖x * (r • a - b) + y * (u * (r • a + b))‖ ^ 2 ≤
      2 * (r ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply (row_two x y _ _ h).trans
  have ha (z : B) : star (u * z) * (u * z) = star z * z := by
    rw [star_mul, mul_assoc, ← mul_assoc (star u), hu, one_mul]
  have hb (z : B) : star (z - b) * (z - b) + star (z + b) * (z + b) =
      star z * z + star b * b + (star z * z + star b * b) := by
    rw [star_sub, star_add]
    noncomm_ring
  rw [ha, hb]
  refine (norm_add_le _ _).trans ?_
  have hk := norm_add_le (star (r • a) * (r • a)) (star b * b)
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self, norm_smul,
    ← sq, mul_pow, Real.norm_eq_abs, sq_abs, ← sq] at hk
  rw [two_mul]
  exact add_le_add hk hk

lemma scalar_bound (z k : ℝ) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (h : ∀ r : ℝ, 0 ≤ r →
      (r+1)^2 * z ≤ (2 + Real.sqrt (r^2*z + k))^2) : z ≤ 4 := by
  by_contra! hz4
  let d := Real.sqrt z
  have hd : d ^ 2 = z := Real.sq_sqrt hz
  have hd2 : 2 < d := by nlinarith [show 0 ≤ d from Real.sqrt_nonneg z]
  have hd0 : 0 < d := by linarith
  have hpos : 0 < d - 2 := sub_pos.mpr hd2
  let r := (k + 1) / (2 * d * (d - 2))
  have hr : 0 ≤ r := by unfold r; positivity
  have he : r * (2 * d * (d - 2)) = k + 1 :=
    div_mul_cancel₀ _ (by positivity)
  have hle : (r+1) * d ≤ 2 + Real.sqrt (r^2*z + k) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, hd]
    exact h r hr
  have hsq := (sq_le_sq₀ (show 0 ≤ (r+1)*d - 2 by nlinarith)
    (Real.sqrt_nonneg _)).mpr (sub_le_iff_le_add'.mpr hle)
  rw [Real.sq_sqrt (by positivity), ← hd] at hsq
  nlinarith only [he, hsq, sq_nonneg (d - 2)]

lemma transfer (h : (∀ (u d : B), star u * u = 1 → u * star u = 1 → ∀ t : ℝ, 0 ≤ t →
    (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * d + (y : B) * (u * d)‖ ≤ t) →
    2 * ‖d‖ ^ 2 ≤ t ^ 2)) (a b u : B) (hu : star u * u = 1) (hu' : u * star u = 1)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * a + (y : B) * b‖ ≤ 1) :
    ‖a + star u * b‖ ^ 2 ≤ 2 := by
  let d := a + star u * b
  let e := a - star u * b
  suffices 2 * ‖d‖ ^ 2 ≤ 4 by change ‖d‖ ^ 2 ≤ 2; linarith
  apply scalar_bound _ (2 * ‖e‖ ^ 2) (by positivity) (by positivity)
  intro r hr
  have h1 := h u ((r+1) • d) hu hu' (2 + Real.sqrt (r^2 * (2 * ‖d‖ ^ 2) + 2 * ‖e‖ ^ 2))
    (by positivity) (by
      intro x y hxy
      rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add, show
        (r+1) • ((x : B) * d + (y : B) * (u * d)) = _ from combine _ _ _ a b hu' r]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_of_le_one_right (by norm_num) (hb x y hxy)
      · apply Real.le_sqrt_of_sq_le
        apply (residual _ _ u d e hu hxy r).trans
        apply le_of_eq
        ring)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow] at h1
  exact le_trans (by apply le_of_eq; ring) h1

lemma binary_of_balanced (hf : (∀ a b : B,
    (∀ r s : ℝ, r ^ 2 + s ^ 2 = 1 →
      ∀ v : B, star v * v = 1 → v * star v = 1 →
      ‖(r • a + s • b) + star v * (r • b - s • a)‖ ^ 2 ≤ 2) →
    ‖star a * a + star b * b‖ ≤ 1)) (h : (∀ (u d : B), star u * u = 1 → u * star u = 1 → ∀ t : ℝ, 0 ≤ t →
    (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * d + (y : B) * (u * d)‖ ≤ t) →
    2 * ‖d‖ ^ 2 ≤ t ^ 2)) : (∀ a b : B, (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
    star ((x : B) * a + (y : B) * b) * ((x : B) * a + (y : B) * b) ≤ 1) →
      star a * a + star b * b ≤ 1) := by
  intro a b hb
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _
    (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))]
  apply hf
  intro r s hrs u hu hu'
  apply transfer C h _ _ u hu hu'
  apply rotated_bound C a b _ r s hrs
  intro x y hxy
  have he := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr (hb x y hxy)
  rwa [CStarRing.norm_star_mul_self, ← sq, sq_le_one_iff₀ (norm_nonneg _)] at he

/-- Above a strict threshold the positive part gives a nonzero slice on
which a norm estimate becomes a relative order estimate. -/
lemma cutoff (d : B) (r : ℝ) (hr : 0 < r) (hl : r < ‖d‖ ^ 2) :
    ∃ p : B, d * p ≠ 0 ∧ r • (star p * p) ≤ star (d * p) * (d * p) := by
  let a := star d * d - algebraMap ℝ B r
  have ha : IsSelfAdjoint a := (star_mul_self_nonneg d).isSelfAdjoint.sub
    (isStrictlyPositive_algebraMap hr).nonneg.isSelfAdjoint
  have hp : a⁺ ≠ 0 := by
    rw [Ne, CFC.posPart_eq_zero_iff a ha, show a = star d * d - algebraMap ℝ B r from rfl, sub_nonpos,
      ← CStarAlgebra.norm_le_iff_le_algebraMap _ hr.le (star_mul_self_nonneg _),
      CStarRing.norm_star_mul_self, ← sq]
    exact not_le.mpr hl
  have he : star a⁺ * a * a⁺ = star a⁺ * a⁺ * a⁺ := by
    calc
      _ = star a⁺ * (a⁺ - a⁻) * a⁺ := by rw [CFC.posPart_sub_negPart a ha]
      _ = _ := by rw [mul_assoc, sub_mul, CFC.negPart_mul_posPart, sub_zero, mul_assoc]
  have h0 : 0 ≤ star a⁺ * a * a⁺ := by
    rw [he]
    exact star_left_conjugate_nonneg (CFC.posPart_nonneg a) _
  have h1 : r • (star a⁺ * a⁺) ≤ star (d * a⁺) * (d * a⁺) := by
    unfold a at h0
    rw [mul_sub, sub_mul, sub_nonneg, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc] at h0
    simpa only [a, Algebra.algebraMap_eq_smul_one, star_mul, mul_assoc] using h0
  refine ⟨a⁺, ?_, h1⟩
  intro heq
  rw [heq, mul_zero] at h1
  have hx := le_antisymm h1 (smul_nonneg hr.le (star_mul_self_nonneg _))
  have hy := (smul_eq_zero.mp hx).resolve_left hr.ne'
  have hz := congrArg norm hy
  rw [CStarRing.norm_star_mul_self, norm_zero] at hz
  exact (mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hp)).ne' hz

lemma cut_bound (d p y : B) (t r : ℝ) (hr : 0 < r)
    (hp : r • (star p * p) ≤ star (d * p) * (d * p))
    (hy : ‖y * d‖ ≤ t) :
    star (y * (d * p)) * (y * (d * p)) ≤ (t ^ 2 / r) • (star (d * p) * (d * p)) := by
  have h1 : star (y * d) * (y * d) ≤ algebraMap ℝ B (t^2) := by
    rw [← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _),
      CStarRing.norm_star_mul_self, ← sq]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hy)).mpr hy
  have h2 := star_left_conjugate_le_conjugate h1 p
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at h2
  have h3 := smul_le_smul_of_nonneg_left hp (show 0 ≤ t ^ 2 / r by positivity)
  rw [smul_smul, div_mul_cancel₀ _ hr.ne'] at h3
  simpa only [star_mul, mul_assoc] using h2.trans h3

section Family

variable [IsClosed (C : Set B)]

lemma row_estimate (a b : B) (t : ℝ)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * a + (y : B) * b‖ ≤ t) (x y : C) :
    ((x : B) * a + (y : B) * b) * star ((x : B) * a + (y : B) * b) ≤
      (t ^ 2) • ((x : B) * star (x : B) + (y : B) * star (y : B)) := by
  let s := (x : B) * star (x : B) + (y : B) * star (y : B)
  have hlim : Tendsto (fun ε : ℝ => (t ^ 2) • (s + algebraMap ℝ B ε))
      (𝓝[>] 0) (𝓝 ((t ^ 2) • s)) := by
    have hc : Continuous (fun ε : ℝ => (t ^ 2) • (s + algebraMap ℝ B ε)) :=
      continuous_const.smul (continuous_const.add (continuous_algebraMap ℝ B))
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨r, hr⟩ := row_sqrt C x y ε hε
  let p := ((r : C) : B)
  let q := ((↑r⁻¹ : C) : B)
  have hpq : p * q = 1 := congrArg (fun z : C => (z : B)) r.mul_inv
  have hqp : q * p = 1 := congrArg (fun z : C => (z : B)) r.inv_mul
  have hs : s ≤ p * star p := hr.symm ▸ le_add_of_nonneg_right
    (isStrictlyPositive_algebraMap (show 0 < ε from hε)).nonneg
  have h1 : q * s * star q ≤ 1 := by
    apply (star_right_conjugate_le_conjugate hs q).trans
    rw [← mul_assoc, hqp, one_mul, ← star_mul, hqp, star_one]
  have h2 := hb (↑r⁻¹ * x) (↑r⁻¹ * y) (by
    simpa only [val_mul, star_mul, s, q, add_mul, mul_add, mul_assoc] using h1)
  let w := (x : B) * a + (y : B) * b
  have hw : ‖q * w‖ ≤ t := by
    simpa only [val_mul, q, w, mul_add, mul_assoc] using h2
  have h3 : q * w * star (q * w) ≤ algebraMap ℝ B (t ^ 2) := by
    rw [← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (mul_star_self_nonneg _),
      CStarRing.norm_self_mul_star, ← sq]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hw)).mpr hw
  have h4 := star_right_conjugate_le_conjugate h3 p
  rw [← mul_assoc, ← mul_assoc, hpq, one_mul, mul_assoc, ← star_mul,
    ← mul_assoc, hpq, one_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    smul_mul_assoc] at h4
  change w * star w ≤ (t ^ 2) • (s + algebraMap ℝ B ε)
  exact h4.trans_eq (congrArg (fun z : B => (t ^ 2) • z) hr)

lemma sum_product_bound (f g : Fin n → B) :
    ‖∑ i, f i * g i‖ ^ 2 ≤
      ‖∑ i, f i * star (f i)‖ * ‖∑ i, star (g i) * g i‖ := by
  let w : C⋆ᵐᵒᵈ(B, Fin n → B) := (equiv B _).symm f
  let v : C⋆ᵐᵒᵈ(B, Fin n → B) := (equiv B _).symm (fun i => star (g i))
  have h : ‖⟪v, w⟫_B‖ ≤ ‖v‖ * ‖w‖ := CStarModule.norm_inner_le (C⋆ᵐᵒᵈ(B, Fin n → B))
  have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  rw [mul_pow, mul_comm, pi_norm_sq v, pi_norm_sq w] at h2
  simpa [pi_inner, inner_def, v, w] using h2

lemma family_estimate (a b : B) (t : ℝ)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * a + (y : B) * b‖ ≤ t)
    (x y : Fin n → C) (g : Fin n → B)
    (hxy : ‖∑ i, ((x i : B) * star (x i : B) + (y i : B) * star (y i : B))‖ ≤ 1) :
    ‖∑ i, ((x i : B) * a + (y i : B) * b) * g i‖ ^ 2 ≤
      t ^ 2 * ‖∑ i, star (g i) * g i‖ := by
  apply (sum_product_bound _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row_estimate C a b t hb (x i) (y i))
  apply (CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (Finset.sum_nonneg fun i _ => mul_star_self_nonneg _) h).trans
  rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) hxy

end Family

lemma family_cut (d p : B) (r : ℝ) (hr : 0 < r)
    (hc : r • (star p * p) ≤ star (d * p) * (d * p)) (b : Fin n → B) :
    r * ‖∑ i, star (p * b i) * (p * b i)‖ ≤
      ‖∑ i, star (d * (p * b i)) * (d * (p * b i))‖ := by
  have he (i : Fin n) : r • (star (p * b i) * (p * b i)) ≤
      star (d * (p * b i)) * (d * (p * b i)) := by
    simpa only [mul_smul_comm, smul_mul_assoc, star_mul, mul_assoc] using
      star_left_conjugate_le_conjugate hc (b i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [← Finset.smul_sum] at hh
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (smul_nonneg hr.le (Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _)) hh
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hn

end Ordered

-- Evaluate a contractive matrix corner. The test column of matrix units
-- satisfies the triple product identity, so the cb norm controls the whole output column.
set_option maxHeartbeats 2400000 in
lemma covariant_sq [IsClosed (C : Set B)]
    (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) C) (l : Fin n → B)
    (heq : (∀ (A : Type u) [CStarAlgebra A] (ι : C →⋆ₐ[ℂ] A),
    Function.Injective ι →
    ∀ (φ : A →ₗ[ℂ] B),
      (∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) →
      operatorNorm φ = cbNorm φ))
    (hl : ∀ d : C, ∀ i, (∑ j, (ρ d i j : B) * l j) = l i * (d : B))
    (t : ℝ) (ht : 0 ≤ t)
    (hh : ∀ x : Fin n → C, ‖∑ i, (x i : B) * star (x i : B)‖ ≤ 1 →
      ‖∑ i, (x i : B) * l i‖ ≤ t) :
    ‖∑ i, star (l i) * l i‖ ≤ t ^ 2 := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let : PartialOrder C := CStarAlgebra.spectralOrder C
  let : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  let v : C⋆ᵐᵒᵈ(B, Fin n → B) := (equiv B _).symm fun i => star (l i)
  let row (x : Fin n → C) : C⋆ᵐᵒᵈ(B, Fin n → B) := (equiv B _).symm fun i => (x i : B)
  have row_bound (x : Fin n → C) :
      ‖row x‖ ≤ 1 ↔ ‖∑ i, (x i : B) * star (x i : B)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), pi_norm_sq]
    rfl
  have hv (d : C) (i : Fin n) : (∑ j, (ρ d i j : B) * star (v j)) = star (v i) * (d : B) := by
    simpa only [v, equiv_symm_pi_apply, star_star] using hl d i
  have h (x : Fin n → C) (hx : ‖row x‖ ≤ 1) : ‖⟪v, row x⟫_B‖ ≤ t := by
    simpa only [v, row, pi_inner, inner_def, equiv_symm_pi_apply, star_star]
      using hh x ((row_bound x).mp hx)
  let oneRow (k : Fin n) : CStarMatrix (Fin n) (Fin n) B :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => if i = k then v j else 0)

  have oneRow_le (k : Fin n) : ‖v‖ ≤ ‖oneRow k‖ := by
    let e : C⋆ᵐᵒᵈ(B, Fin n → B) := (equiv B _).symm (Pi.single k 1)
    have he : ‖e‖ ≤ 1 := by
      unfold e
      rw [WithCStarModule.norm_single]
      rcases subsingleton_or_nontrivial B with h | h
      · rw [Subsingleton.elim (1 : B) 0, norm_zero]
        exact zero_le_one
      · exact (norm_one (α := B)).le
    have hv : CStarMatrix.toCLM (oneRow k) e = v := by
      unfold e
      rw [CStarMatrix.toCLM_apply_single]
      ext j
      simp [oneRow]
    exact le_trans (le_of_eq (congrArg norm hv.symm))
      (((CStarMatrix.toCLM (oneRow k)).le_opNorm e).trans
        (mul_le_of_le_one_right (norm_nonneg _) he))

  let place (c : C) : (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j =>
      match i, j with
      | none, none => c
      | some k, some l => ρ c k l
      | _, _ => 0)

  let embedding : C →⋆ₐ[ℂ] (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) := {
    toFun := place
    map_zero' := by
      ext i j : 2
      cases i <;> cases j <;> simp [place]
    map_one' := by
      ext i j : 2
      cases i <;> cases j <;> simp [place, CStarMatrix.one_apply]
    map_add' a b := by
      ext i j : 2
      cases i <;> cases j <;> simp [place]
    map_mul' a b := by
      ext i j : 2
      cases i <;> cases j <;> simp [place, CStarMatrix.mul_apply, Fintype.sum_option]
    commutes' z := by
      ext i j : 2
      cases i <;> cases j <;> simp [place, CStarMatrix.algebraMap_apply]
      rename_i i j
      exact congrArg (fun L : CStarMatrix (Fin n) (Fin n) C => L i j) (ρ.commutes z)
    map_star' a := by
      ext i j : 2
      cases i <;> cases j <;> simp [place, map_star, CStarMatrix.star_apply] }

  have injective_embedding : Function.Injective (embedding) := by
    intro a b h
    exact congrArg (fun X : (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) => X none none) h

  let pick : (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) →ₗ[ℂ] B := {
    toFun X := ∑ i, (X none (some i) : B) * star (v i)
    map_add' X Y := by simp [add_mul, Finset.sum_add_distrib]
    map_smul' z X := by simp [Finset.smul_sum] }

  have pick_bimodule (c d : C) (a : (CStarMatrix (Option (Fin n)) (Option (Fin n)) C)) :
      pick (embedding c * a * embedding d) =
        (c : B) * pick a * (d : B) := by
    have he (j : Fin n) :
        (embedding c * a * embedding d) none (some j) =
        ∑ i, c * a none (some i) * ρ d i j := by
      simp [embedding, place, CStarMatrix.mul_apply, Fintype.sum_option]
    change (∑ j, ((embedding c * a * embedding d) none (some j) : B) * star (v j)) =
      (c : B) * (∑ i, (a none (some i) : B) * star (v i)) * (d : B)
    have hs (x : Fin n → C) : ((∑ i, x i : C) : B) = ∑ i, (x i : B) := map_sum C.subtype x _
    have hp (x y : C) : ((x * y : C) : B) = (x : B) * (y : B) := rfl
    simp only [he, hs, hp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_assoc, ← Finset.mul_sum, hv d i]

  have corner_contractive (a : (CStarMatrix (Option (Fin n)) (Option (Fin n)) C)) (ha : ‖a‖ ≤ 1) :
      ‖row (fun i => a none (some i))‖ ≤ 1 := by
    rw [row_bound]
    let s : C := ∑ i : Fin n, a none (some i) * star (a none (some i))
    have he : ((s : C) : B) = ∑ i : Fin n, (a none (some i) : B) * star (a none (some i) : B) :=
      map_sum C.subtype _ _
    rw [← he]
    have hs : 0 ≤ (s : B) := by
      rw [he]
      exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg _
    have ht : (s : B) ≤ ((a * star a) none none : B) := by
      rw [CStarMatrix.mul_apply, Fintype.sum_option]
      simp only [CStarMatrix.star_apply]
      change (s : B) ≤ (a none none : B) * star (a none none : B) + (s : B)
      exact le_add_of_nonneg_left (mul_star_self_nonneg _)
    apply (CStarAlgebra.norm_le_norm_of_nonneg_of_le hs ht).trans
    change ‖(a * star a) none none‖ ≤ 1
    apply CStarMatrix.norm_entry_le_norm.trans
    rw [CStarRing.norm_self_mul_star]
    exact mul_le_one₀ ha (norm_nonneg _) ha

  have pick_upper :
      operatorNorm (pick) ≤ ENNReal.ofReal t := by
    apply iSup_le
    intro a
    exact ENNReal.ofReal_le_ofReal (h _ (corner_contractive a.1 a.2))

  let unitOff (i : Fin n) : (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) :=
    CStarMatrix.ofMatrix (Matrix.of fun r s => if r = none ∧ s = some i then 1 else 0)

  let probe (k : Fin n) : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => if j = k then unitOff i else 0)

  have recover (i : Fin n) : pick (unitOff i) = star (v i) := by
    change (∑ j, (unitOff i none (some j) : B) * star (v j)) = _
    rw [Finset.sum_eq_single i]
    · simp [unitOff]
    · intro j _ hj
      simp [unitOff, hj]
    · simp

  have orthogonal (i j : Fin n) :
      unitOff i * star (unitOff j) * unitOff j =
        if i = j then unitOff j else 0 := by
    ext r s : 2
    by_cases h : i = j <;> cases r <;> cases s <;>
      simp [CStarMatrix.mul_apply, Fintype.sum_option, CStarMatrix.star_apply, unitOff,
        h, Ne.symm, Finset.sum_ite_eq']

  have probe_identity (k : Fin n) : probe k * star (probe k) * probe k = probe k := by
    have h (i j : Fin n) : (probe k * star (probe k)) i j =
        unitOff i * star (unitOff j) := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single k]
      · simp [CStarMatrix.star_apply, probe]
      · intro l _ hl
        simp [probe, hl]
      · simp
    apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.mul_apply]
    by_cases hj : j = k
    · subst j
      simp only [h]
      change (∑ x, unitOff i * star (unitOff x) * (if k = k then unitOff x else 0)) =
        (if k = k then unitOff i else 0)
      simp [orthogonal]
    · simp [probe, hj]

  have norm_of_triple {A : Type u} [CStarAlgebra A] {a : A} (h : a * star a * a = a) :
      ‖a‖ ≤ 1 := by
    have he : a * star a * star (a * star a) = a * star a := by
      rw [star_mul, star_star, ← mul_assoc, h]
    have he' : ‖a * star a‖ * ‖a * star a‖ = ‖a * star a‖ := by
      rw [← CStarRing.norm_self_mul_star, he]
    rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_self_mul_star]
    rcases (norm_nonneg (a * star a)).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      exact zero_le_one
    · exact le_of_mul_le_mul_left (by rw [mul_one, he']) h₀

  have reading (k : Fin n) : star ((probe k).map (pick)) = oneRow k := by
    ext i j : 2
    rw [CStarMatrix.star_apply, CStarMatrix.map_apply]
    change star (pick (if i = k then unitOff j else 0)) = if i = k then v j else 0
    split <;> simp [recover]

  have pick_lower : ENNReal.ofReal ‖v‖ ≤ cbNorm (pick) := by
    rcases isEmpty_or_nonempty (Fin n) with hem | hfin
    · have he : v = 0 := by ext i; exact isEmptyElim i
      simp [he]
    obtain ⟨k⟩ := hfin
    unfold cbNorm
    let : PartialOrder (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) := CStarAlgebra.spectralOrder (CStarMatrix (Option (Fin n)) (Option (Fin n)) C)
    let : StarOrderedRing (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) := CStarAlgebra.spectralOrderedRing (CStarMatrix (Option (Fin n)) (Option (Fin n)) C)
    apply le_iSup_of_le n
    apply le_iSup_of_le ⟨probe k, norm_of_triple (probe_identity k)⟩
    apply ENNReal.ofReal_le_ofReal
    change ‖v‖ ≤ ‖(probe k).map (pick)‖
    rw [← norm_star ((probe k).map (pick)), reading]
    exact oneRow_le k
  have hbound : ‖v‖ ≤ t := by
    have he := heq (CStarMatrix (Option (Fin n)) (Option (Fin n)) C) embedding injective_embedding pick pick_bimodule
    apply (ENNReal.ofReal_le_ofReal_iff ht).mp
    exact pick_lower.trans (he ▸ pick_upper)
  have hs := (sq_le_sq₀ (norm_nonneg _) ht).mpr hbound
  rw [pi_norm_sq] at hs
  simpa only [v, equiv_symm_pi_apply, inner_def, star_star] using hs

section Local
variable [PartialOrder B] [StarOrderedRing B]

section Paired

variable [IsClosed (C : Set B)]

lemma paired_test (he : (∀ (A : Type u) [CStarAlgebra A] (ι : C →⋆ₐ[ℂ] A),
    Function.Injective ι →
    ∀ (φ : A →ₗ[ℂ] B),
      (∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) →
      operatorNorm φ = cbNorm φ)) (u d : B) (hu : star u * u = 1)
    (t : ℝ) (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * d + (y : B) * (u * d)‖ ≤ t)
    (g : Fin n → B) (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) C)
    (hc : let l := Fin.append (fun i => d * g i) (fun i => u * (d * g i))
          ∀ c : C, ∀ i, ∑ j, (ρ c i j : B) * l j = l i * (c : B)) :
    2 * ‖∑ i, star (d * g i) * (d * g i)‖ ≤ t ^ 2 * ‖∑ i, star (g i) * g i‖ := by
  let l := Fin.append (fun i => d * g i) (fun i => u * (d * g i))
  let R := t ^ 2 * ‖∑ i, star (g i) * g i‖
  have htR : 0 ≤ R := by unfold R; positivity
  rw [← family_lower d u hu g]
  change ‖∑ i, star (l i) * l i‖ ≤ R
  have h1 : ‖∑ i, star (l i) * l i‖ ≤ (Real.sqrt R) ^ 2 := by
    apply covariant_sq C ρ l he hc _ (Real.sqrt_nonneg _)
    intro z hz
    rw [Fin.sum_univ_add] at hz
    apply Real.le_sqrt_of_sq_le
    have hw := family_estimate C d (u * d) t hb
      (fun i => z (Fin.castAdd n i)) (fun i => z (Fin.natAdd n i)) g (by
        rwa [Finset.sum_add_distrib])
    rw [Fin.sum_univ_add]
    simpa only [R, l, Fin.append_left, Fin.append_right, add_mul, Finset.sum_add_distrib, mul_assoc]
      using hw
  rwa [Real.sq_sqrt htR] at h1

end Paired

lemma zero_family (g : Fin n → B) (h : ‖∑ i, star (g i) * g i‖ = 0) (i : Fin n) :
    g i = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => star_mul_self_nonneg _)).mp
    (norm_eq_zero.mp h) i (Finset.mem_univ _)
  have hn := congrArg norm hi
  rw [CStarRing.norm_star_mul_self, norm_zero] at hn
  exact norm_eq_zero.mp ((mul_eq_zero.mp hn).elim id id)

lemma no_pair [IsClosed (C : Set B)] (he : (∀ (A : Type u) [CStarAlgebra A] (ι : C →⋆ₐ[ℂ] A),
    Function.Injective ι →
    ∀ (φ : A →ₗ[ℂ] B),
      (∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) →
      operatorNorm φ = cbNorm φ)) (u d p : B)
    (hu : star u * u = 1) (r t : ℝ) (hr : 0 < r) (ht : t ^ 2 < 2 * r)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * d + (y : B) * (u * d)‖ ≤ t)
    (hc : r • (star p * p) ≤ star (d * p) * (d * p)) :
    let z := d * p * star (d * p)
    ∀ (n : ℕ) (b : Fin n → B) (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) C),
      let l := Fin.append (fun i => z * b i) (fun i => u * (z * b i))
      (∀ c : C, ∀ i, ∑ j, (ρ c i j : B) * l j = l i * (c : B)) →
        ∀ i, z * b i = 0 := by
  dsimp only
  intro m b ρ hρ i
  let a := fun j => star (d * p) * b j
  let g := fun j => p * a j
  have hv := paired_test C he u d hu t hb g ρ (by
    simpa only [g, a, mul_assoc] using hρ)
  have hl := family_cut d p r hr hc a
  have h0 : ‖∑ j, star (g j) * g j‖ = 0 := by
    refine (norm_nonneg _).eq_or_lt.resolve_right ?_ |>.symm
    intro hpos
    have hlt := mul_lt_mul_of_pos_right ht hpos
    have hle : 2 * r * ‖∑ j, star (g j) * g j‖ ≤ 2 * ‖∑ j, star (d * g j) * (d * g j)‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by norm_num)
    exact (not_le.mpr hlt) (hle.trans hv)
  simp only [mul_assoc]
  change d * g i = 0
  rw [zero_family g h0 i, mul_zero]

lemma localize [IsClosed (C : Set B)] (heq : (∀ (A : Type u) [CStarAlgebra A] (ι : C →⋆ₐ[ℂ] A),
    Function.Injective ι →
    ∀ (φ : A →ₗ[ℂ] B),
      (∀ (c d : C) (a : A), φ (ι c * a * ι d) = (c : B) * φ a * (d : B)) →
      operatorNorm φ = cbNorm φ)) (u d : B) (hu : star u * u = 1) (t : ℝ)
    (hb : ∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
      ‖(x : B) * d + (y : B) * (u * d)‖ ≤ t)
    (ht : t ^ 2 < 2 * ‖d‖ ^ 2) :
    ∃ (z : B) (k : ℝ), 0 ≤ z ∧ z ≠ 0 ∧ 0 ≤ k ∧ k < 2 ∧
      (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
        let w := ((x : B) + (y : B) * u) * z
        star w * w ≤ k • (star z * z)) ∧
      (∀ (n : ℕ) (b : Fin n → B) (ρ : C →⋆ₐ[ℂ] CStarMatrix (Fin (n+n)) (Fin (n+n)) C),
        let l := Fin.append (fun i => z * b i) (fun i => u * (z * b i))
        (∀ c : C, ∀ i, ∑ j, (ρ c i j : B) * l j = l i * (c : B)) →
          ∀ i, z * b i = 0) := by
  obtain ⟨r, hr, hl⟩ := exists_between (show t ^ 2 / 2 < ‖d‖ ^ 2 by linarith)
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨p, hp, hc⟩ := cutoff d r hr0 hl
  let v := d * p
  have hv : v * star v ≠ 0 := by
    intro he
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hp
    exact (mul_pos hvn hvn).ne' (by rw [← CStarRing.norm_self_mul_star, he, norm_zero])
  refine ⟨v * star v, t ^ 2 / r, mul_star_self_nonneg _, hv, by positivity,
    (div_lt_iff₀ hr0).mpr (by linarith), ?_,
    no_pair C heq u d p hu r t hr0 (by linarith) hb hc⟩
  intro x y hxy
  have he := cut_bound d p ((x : B) + (y : B) * u) t r hr0 hc (by
    rw [add_mul, mul_assoc]; exact hb x y hxy)
  have h := star_left_conjugate_le_conjugate he (star v)
  rw [mul_smul_comm, smul_mul_assoc] at h
  simpa only [v, star_mul, mul_assoc] using h

end Local

-- Apply the two-entry inequality twice, first to a compressed matrix
-- and then to the adjoint acting on an arbitrary unit vector.
set_option maxHeartbeats 1000000 in
lemma norming_of_binary
    (h : letI : PartialOrder B := CStarAlgebra.spectralOrder B
         letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
         ∀ a b : B, (∀ x y : C, (x : B) * star (x : B) + (y : B) * star (y : B) ≤ 1 →
             star ((x : B) * a + (y : B) * b) * ((x : B) * a + (y : B) * b) ≤ 1) →
               star a * a + star b * b ≤ 1) :
    MatriciallyNorming C := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  intro n M
  let row (x : Fin n → C) : C⋆ᵐᵒᵈ(B, Fin n → B) :=
    (equiv B _).symm fun i => (x i : B)

  let col (y : Fin n → C) : C⋆ᵐᵒᵈ(B, Fin n → B) :=
    (equiv B _).symm fun j => star (y j : B)

  have row_bound (x : Fin n → C) :
      ‖row x‖ ≤ 1 ↔ ‖∑ i, (x i : B) * star (x i : B)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), pi_norm_sq]
    rfl

  have col_bound (y : Fin n → C) :
      ‖col y‖ ≤ 1 ↔ ‖∑ i, star (y i : B) * (y i : B)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), pi_norm_sq]
    simp [col, inner_def]

  have column (v : C⋆ᵐᵒᵈ(B, Fin n → B)) (t : ℝ) (ht : 0 ≤ t)
      (hb : ∀ x : Fin n → C, ‖row x‖ ≤ 1 → ‖⟪v, row x⟫_B‖ ≤ t) : ‖v‖ ≤ t := by
    rw [← sq_le_sq₀ (norm_nonneg _) ht, pi_norm_sq]
    simp only [inner_def]
    rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg t)
        (Finset.sum_nonneg fun i _ => mul_star_self_nonneg _)]
    have hh := finite_order C h (fun i => star (v i)) (algebraMap ℝ B (t ^ 2)) (by
      intro z hz
      rw [← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg t) (star_mul_self_nonneg _),
          CStarRing.norm_star_mul_self, ← sq, sq_le_sq₀ (norm_nonneg _) ht]
      apply hb z
      rwa [row_bound, CStarAlgebra.norm_le_one_iff_of_nonneg _
        (Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _)])
    simpa only [star_star] using hh

  have compression (x y : Fin n → C) :
      ⟪col y, CStarMatrix.toCLM M (row x)⟫_B =
        ∑ i, ∑ j, (x i : B) * M i j * (y j : B) := by
    simp only [CStarMatrix.toCLM_apply_eq_sum, pi_inner, inner_def, row, col,
      equiv_symm_pi_apply, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]

  have compress_bound {x y : Fin n → C} (hx : ‖row x‖ ≤ 1) (hy : ‖col y‖ ≤ 1) :
      ‖∑ i, ∑ j, (x i : B) * M i j * (y j : B)‖ ≤ ‖M‖ := by
    rw [← compression x y]
    refine (CStarModule.norm_inner_le (C⋆ᵐᵒᵈ(B, Fin n → B))).trans ?_
    apply (mul_le_of_le_one_left (norm_nonneg _) hy).trans
    exact ((CStarMatrix.toCLM M).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

  have matrix_bound (t : ℝ) (ht : 0 ≤ t)
      (hm : ∀ (x y : Fin n → C), ‖row x‖ ≤ 1 → ‖col y‖ ≤ 1 →
        ‖∑ i, ∑ j, (x i : B) * M i j * (y j : B)‖ ≤ t) :
      ‖M‖ ≤ t := by
    have hrow (x : Fin n → C) (hx : ‖row x‖ ≤ 1) :
        ‖CStarMatrix.toCLM M (row x)‖ ≤ t := by
      apply column _ t ht
      intro z hz
      let y : Fin n → C := fun j => star (z j)
      have hz' : col y = row z := by
        ext j
        simp [row, col, y]
      rw [← norm_star, CStarModule.star_inner, ← hz', compression]
      exact hm x y hx (hz' ▸ hz)
    rw [← norm_star M, CStarMatrix.norm_def]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm ht fun v hv => ?_
    apply column _ t ht
    intro x hx
    have he : ⟪CStarMatrix.toCLM (star M) v, row x⟫_B =
        ⟪v, CStarMatrix.toCLM M (row x)⟫_B :=
      CStarMatrix.inner_toCLM_conjTranspose_left (M := M)
    rw [he]
    refine (CStarModule.norm_inner_le (C⋆ᵐᵒᵈ(B, Fin n → B))).trans ?_
    rw [hv, one_mul]
    exact hrow x hx
  refine le_antisymm ?_ ?_
  · apply le_of_not_gt
    intro bad
    have hn := ne_top_of_lt (lt_of_lt_of_le bad le_top)
    refine (not_lt.mpr ((ENNReal.ofReal_le_iff_le_toReal hn).mpr
      (matrix_bound _ ENNReal.toReal_nonneg ?_))) bad
    intro x y hx hy
    apply (ENNReal.ofReal_le_iff_le_toReal hn).mp
    refine le_iSup₂_of_le ⟨x, (row_bound x).mp hx⟩ ⟨y, (col_bound y).mp hy⟩ ?_
    exact le_rfl
  · apply iSup₂_le
    intro x y
    exact ENNReal.ofReal_le_ofReal (compress_bound ((row_bound x.1).mpr x.2)
      ((col_bound y.1).mpr y.2))

theorem main : H1 → H2 → type_of% @OMA.S_mo_15775.main := by
  intro h₁ h₂ B inst C hc he
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let : IsClosed (C : Set B) := hc
  apply norming_of_binary C
  apply binary_of_balanced C (rotate_small h₁)
  intro v d hv hv' t _ hb
  by_contra! ht
  obtain ⟨z, k, hz, hn, hk, hk', hg, hp⟩ := localize C he v d hv t hb ht
  obtain ⟨X, instX, ι, T, hi, ht, hm, n, a, ha, hb'⟩ :=
    realize_gap h₂ C hc v z k hv hv' hz hn hk hk' hg hp
  exact gap_contradiction T (he X ι hi T hm) ht n a ha hb'

end OMA.R_mo_15775_R1
