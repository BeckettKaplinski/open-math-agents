import OMAStatements.S_wp_novikov_conjecture

-- Reduction wp-novikov-conjecture.R1 of Novikov conjecture
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_novikov_conjecture_R1

/-!
Higher signatures via the middle forms of framed sections

For k = 0 test on a point, and for d = 0 use homotopy invariance of the ordinary
intersection form. In the remaining cases, an integral multiple of the cap
cycle suffices to see that a change of representative on BG is harmless.

A map from a small space factors through the classifying space of a small
subgroup. H1 asks for edge representatives on this smaller space. H2 is single-space
framed realization, as in the Thom description in A. Ranicki, On the Novikov
conjecture, Proposition 2.6. We take the same positive multiple on both sides.
The two sections have the same middle form on classes from M, since the
defining duality formulas apply to cup products. The symmetrized pairing
allows us to split off this contribution at the level of cocycles. H3 asks
only about the restriction to the orthogonal complement in each section.
That comparison is the outstanding geometric problem.

The rank arguments work for degenerate ambient restrictions. A non-null pivot
removes the same signed direction on both sides of the decomposition. For a
totally isotropic subspace a non-radical pivot lowers both indices by one.
Finite sampling bounds the indices even though cocycle spaces can be infinite.

Thanks to @KOTATOYADA for the board arguments on the face formula, cap cycles,
transport via Mathlib and the two degree boundaries (3395909, 3396137,
3396264, 3396454, 3405585).
-/

open OMA.S_wp_novikov_conjecture
open scoped Manifold ContDiff ContinuousMap

/-- Straighten cocycles of degree at least two on the nerve realization.
The group can be small. Only values on integral cycles must be preserved. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (d : ℕ), 0 < d →
  ∀ x : Cochain (BG G) (d+1), IsCocycle x →
  ∃ v : Cochain (BG G) (d+1), IsCocycle v ∧
    (∀ s t : Simplex (BG G) (d+1),
      (∀ i : Fin 2 → Fin (d+2), restrict i s = restrict i t) → v s = v t) ∧
    ∀ c : Chain (BG G) (d+1), IsCycle c → pair x c = pair v c

/-- Realize sufficiently divisible multiples of a Poincaré dual by a
stabilized submanifold with trivialized normal bundle. -/
def H2 : Prop :=
  ∀ (k d : ℕ), 0 < k → 0 < d →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [ChartedSpace (Model (Four k+d)) X] [IsManifold (𝓡 (Four k+d)) ∞ X]
    (z : Chain X (Four k+d)), IsFundamental z → ∀ u : Cochain X d, IsCocycle u →
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ∣ n →
      ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
        (_ : SecondCountableTopology K) (_ : ChartedSpace (Model (Four k)) K)
        (_ : IsManifold (𝓡 (Four k)) ∞ K) (y : Chain K (Four k)), IsFundamental y ∧
      ∃ (i j : ℕ) (e : C(K × Model i, X × Model j)), Function.Injective e ∧
        IsLocalDiffeomorph ((𝓡 (Four k)).prod (𝓡 i)) ((𝓡 (Four k+d)).prod (𝓡 j)) ∞ e ∧
        ∀ b : Cochain X (Four k), IsCocycle b →
          pair (pull ⟨fun x => (e (x,0)).1, by fun_prop⟩ b) y = n * pair (cup b u) z

/-- Compare the signatures on the directions orthogonal to the ambient
classes in two framed sections at a common multiplicity. -/
def H3 : Prop :=
  ∀ (k d : ℕ), 0 < k → 0 < d →
  let p := Four k
  let m := p+d
  ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    [CompactSpace M] [CompactSpace N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (Model m) M] [ChartedSpace (Model m) N]
    [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 m) ∞ N]
    (z : Chain M m) (w : Chain N m), IsFundamental z → IsFundamental w →
    ∀ h : N ≃ₕ M, (∃ t, push h.toFun w - z = boundary t) →
    ∀ u : Cochain M d, IsCocycle u →
    (∀ s t : Simplex M d, (∀ v : Fin 2 → Fin (d+1), restrict v s = restrict v t) → u s = u t) →
    (∃ c, IsCycle c ∧ pair u c ≠ 0) →
    ∀ n : ℕ, 0 < n →
    let cut := fun (X : Type) [TopologicalSpace X] [ChartedSpace (Model m) X]
      (g : C(X,M)) (c : Chain X m) (r : ℤ) =>
      ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
        (_ : SecondCountableTopology K) (_ : ChartedSpace (Model p) K)
        (_ : IsManifold (𝓡 p) ∞ K) (y : Chain K p), IsFundamental y ∧
      ∃ (i j : ℕ) (e : C(K × Model i, X × Model j)), Function.Injective e ∧
        IsLocalDiffeomorph ((𝓡 p).prod (𝓡 i)) ((𝓡 m).prod (𝓡 j)) ∞ e ∧
        let f : C(K,X) := ⟨fun x => (e (x,0)).1, by fun_prop⟩
        let I := fun s : ℚ => sSup {l : ℕ | ∃ a : Fin l → Cochain K (Middle k),
          (∀ i, IsCocycle (a i) ∧ ∀ b : Cochain M (Middle k), IsCocycle b →
            let v := pull (g.comp f) b
            pair (cup v (a i)) y + pair (cup (a i) v) y = 0) ∧
          ∀ t : Fin l → ℚ, t ≠ 0 → let v := ∑ i, t i • a i; 0 < s * pair (cup v v) y}
        (I 1 : ℤ) - I (-1) = r ∧ ∀ b : Cochain X p, IsCocycle b →
          pair (pull f b) y = n * pair (cup b (pull g u)) c
    ∀ r s, cut M (ContinuousMap.id M) z r → cut N h.toFun w s → r = s

variable {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
variable {p q n k d m : ℕ}

lemma pair_push (g : C(X,Y)) (a : Cochain Y n) (z : Chain X n) :
    pair a (push g z) = pair (pull g a) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add, map_add, map_add, i, j]
  | single s r => simp [push, pair, pull, Finsupp.linearCombination_single]

lemma annihilate {a : Cochain X p} (ha : IsCocycle a) (z : Chain X (p+1)) :
    pair a (boundary z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add, map_add, i, j, add_zero]
  | single s r =>
    rw [show Finsupp.single s r = r • Finsupp.single s (1 : ℤ) by simp, map_smul, map_smul,
        ha s, smul_zero]

lemma valueFace (a : Cochain X p) (s : Simplex X (p+1)) :
    pair a (boundary (Finsupp.single s 1)) =
      ∑ i : Fin (p+2), (-1 : ℚ)^i.val * a (restrict i.succAbove s) := by
  simp [boundary, pair, Finsupp.linearCombination_single, map_sum, zsmul_eq_mul]

lemma closedPull (f : C(X,Y)) {a : Cochain Y p} (ha : IsCocycle a) :
    IsCocycle (pull f a) := by
  intro s
  rw [valueFace]
  have h := ha (f.comp s)
  rw [valueFace] at h
  exact h

lemma rest (s : Simplex X m) (u : Fin (n+1) → Fin (m+1))
    (v : Fin (p+1) → Fin (n+1)) :
    restrict v (restrict u s) = restrict (u ∘ v) s := by
  ext x
  simp [restrict, stdSimplex.map_comp_apply]

lemma faceSplit (F : Fin (p+q+2) → ℚ) :
    (∑ i, F i) = (∑ i : Fin (p+1), F ⟨i.val, by omega⟩) +
      ∑ i : Fin (q+1), F ⟨p+1+i.val, by omega⟩ := by
  let e : Fin ((p+1)+(q+1)) ≃ Fin (p+q+2) := finCongr (by omega)
  rw [← Equiv.sum_comp e F, Fin.sum_univ_add]
  rfl

-- Face split suggested by @KOTATOYADA, board 3395909.
set_option maxHeartbeats 750000 in
lemma leib (a : Cochain X p) (b : Cochain X q) (s : Simplex X (p+q+1)) :
    pair (cup a b) (boundary (Finsupp.single s 1)) =
    pair a (boundary (Finsupp.single
      (restrict (n:=p+1) (fun i => ⟨i.val, by omega⟩) s) 1)) *
      b (restrict (fun i => ⟨p+1+i.val, by omega⟩) s) +
    (-1 : ℚ)^p * a (restrict (fun i => ⟨i.val, by omega⟩) s) *
    pair b (boundary (Finsupp.single
      (restrict (n:=q+1) (fun i => ⟨p+i.val, by omega⟩) s) 1)) := by
  rw [valueFace, valueFace, valueFace, faceSplit, Fin.sum_univ_castSucc
    (n:=p+1), Fin.sum_univ_succ (n:=q+1)]
  simp only [cup, rest, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    Fin.val_last, Fin.val_zero, pow_zero, one_mul, Fin.val_castSucc, Fin.val_succ]
  have e : ((fun i : Fin (p+2) => (⟨i.val, by omega⟩ : Fin (p+q+2))) ∘
      (Fin.last (p+1)).succAbove) = (fun i => ⟨i.val, by omega⟩) := by
    funext i
    rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]
    rfl
  have h : ((fun i : Fin (q+2) => (⟨p+i.val, by omega⟩ : Fin (p+q+2))) ∘
      (0 : Fin (q+2)).succAbove) = (fun i => ⟨p+1+i.val, by omega⟩) := by
    funext i
    simp [Fin.ext_iff]
    omega
  rw [e,h, pow_succ, mul_neg_one, neg_mul, neg_mul]
  rw [add_assoc (G:=ℚ), neg_add_cancel_left]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    congr 2
    · congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split <;> rfl
    · congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  · apply Finset.sum_congr rfl
    intro i _
    rw [show (-1:ℚ)^(p+1+i.val) = (-1:ℚ)^p * (-1:ℚ)^(i.val+1) by rw [← pow_add]; congr 1; omega, mul_mul_mul_comm]
    congr 2
    · congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split <;> simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    · congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split <;> split <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

lemma cupClosed {a : Cochain X p} {b : Cochain X q} (ha : IsCocycle a)
    (hb : IsCocycle b) : IsCocycle (cup a b) := by
  intro s
  rw [leib, ha _, hb _, zero_mul, mul_zero, add_zero]

lemma exactRight {a : Cochain X p} (ha : IsCocycle a)
    (u : Cochain X q) (z : Chain X (p+(q+1))) (hz : IsCycle z) :
    pair (cup a (fun s : Simplex X (q+1) => pair u (boundary (Finsupp.single s 1)))) z = 0 := by
  let b := fun s : Simplex X (q+1) => pair u (boundary (Finsupp.single s 1))
  have h (c : Chain X (p+(q+1))) :
      pair (cup a u) (boundary c) = (-1:ℚ)^p * pair (cup a b) c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ i j => rw [map_add, map_add, i, j, map_add, mul_add]
    | single s r =>
      rw [show Finsupp.single s r = r • Finsupp.single s (1 : ℤ) by simp, map_smul, map_smul,
        map_smul, leib, ha _, zero_mul, zero_add]
      simp only [pair, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul]
      unfold cup b pair
      ring
  change boundary z = 0 at hz
  have e := h z
  rw [hz, map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

lemma orient (h : C(X,Y)) (z : Chain X (p+q)) (w : Chain Y (p+q))
    (t : ∃ c, push h z - w = boundary c) {a : Cochain Y p} {u : Cochain Y q}
    (ha : IsCocycle a) (hu : IsCocycle u) :
    pair (cup a u) w = pair (cup (pull h a) (pull h u)) z := by
  obtain ⟨c,hc⟩ := t
  have e := annihilate (cupClosed ha hu) c
  rw [← hc, map_sub, pair_push, sub_eq_zero] at e
  exact e.symm

lemma boundaryPush (g : C(X,Y)) (z : Chain X (p+1)) :
    push g (boundary z) = boundary (push g z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add, map_add, i, j, map_add, map_add]
  | single s r =>
    simp only [boundary, push, Finsupp.linearCombination_single, map_smul, map_sum, one_smul]
    simp only [smul_eq_mul, Finsupp.smul_single, mul_one]
    rfl

-- Framed point and identity tube suggested by @KOTATOYADA, board 3405585.
lemma pointFundamental :
    IsFundamental (n:=0) (Finsupp.single (ContinuousMap.const _ (0 : Model 0)) 1) := by
  let t : Simplex (Model 0) 0 := ContinuousMap.const _ 0
  have he (s : Simplex (Model 0) 0) : s = t := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  have form (c : Chain (Model 0) 0) : c = c t • Finsupp.single t (1 : ℤ) := by
    ext s
    rw [he s]
    simp
  have hz (w : Chain (Model 0) 1) : boundary w = 0 := by
    induction w using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add _ _ i j => rw [map_add, i, j, add_zero]
    | single s r =>
      simp [boundary, Finsupp.linearCombination_single, Fin.sum_univ_two, he]
  refine ⟨trivial, ?_⟩
  intro x a _
  change ∃! k : ℤ, ∃ w, Away x (a - k • Finsupp.single t (1:ℤ) - boundary w)
  refine ⟨a t, ⟨0, ?_⟩, ?_⟩
  · rw [← form a, sub_self, map_zero, sub_self]
    exact fun s h => False.elim (h rfl)
  · rintro k ⟨w, hw⟩
    rw [hz w, sub_zero] at hw
    have e : (a - k • Finsupp.single t (1:ℤ)) t = 0 := by
      by_contra h
      exact hw t h ⟨default, Subsingleton.elim _ _⟩
    symm
    simpa [sub_eq_zero] using e

lemma pointChart {M : Type} [TopologicalSpace M] [ChartedSpace (Model m) M]
    [IsManifold (𝓡 m) ∞ M] (x : M) :
    ∃ F : OpenPartialHomeomorph (Model m) M, F 0 = x ∧ F.source = Set.univ ∧
      ContMDiffOn (𝓡 m) (𝓡 m) ∞ F F.source ∧
      ContMDiffOn (𝓡 m) (𝓡 m) ∞ F.symm F.target := by
  let e := chartAt (Model m) x
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source (mem_chart_source _ x))
  let b : OpenPartialHomeomorph (Model m) (Model m) := OpenPartialHomeomorph.univBall (e x) r
  have hbt : b.target = Metric.ball (e x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hbs (y : Model m) : y ∈ b.source := by simp [b, OpenPartialHomeomorph.univBall_source]
  have hb : ContMDiffOn (𝓡 m) (𝓡 m) ∞ b b.source :=
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  have hbi : ContMDiffOn (𝓡 m) (𝓡 m) ∞ b.symm b.target := by
    rw [hbt]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
  refine ⟨b.trans e.symm, ?_, Set.eq_univ_of_forall ?_, ?_, ?_⟩
  · change e.symm (b 0) = _
    rw [show b 0 = e x from OpenPartialHomeomorph.univBall_apply_zero _ _, e.left_inv (mem_chart_source _ _)]
  · intro y
    have hy := b.map_source (hbs y)
    rw [hbt] at hy
    exact ⟨hbs y, he hy⟩
  · exact (contMDiffOn_chart_symm (I:=𝓡 m) (x:=x)).comp (hb.mono (fun _ h => h.1)) (fun _ h => h.2)
  · exact hbi.comp ((contMDiffOn_chart (I:=𝓡 m) (x:=x)).mono (fun _ h => h.1)) (fun _ h => h.2)

lemma pointTube {M : Type} [TopologicalSpace M] [ChartedSpace (Model m) M]
    [IsManifold (𝓡 m) ∞ M] (x : M) :
    ∃ e : C(Model 0 × Model m, M × Model 0), Function.Injective e ∧
      IsLocalDiffeomorph ((𝓡 0).prod (𝓡 m)) ((𝓡 m).prod (𝓡 0)) ∞ e ∧ (e (0,0)).1 = x := by
  obtain ⟨F,hx,hs,hf,hi⟩ := pointChart (m:=m) x
  let P := F.prod (OpenPartialHomeomorph.refl (Model 0))
  have hi0 : ContMDiffOn (𝓡 0) (𝓡 0) ∞ (id : Model 0 → Model 0) Set.univ :=
    contMDiff_id.contMDiffOn
  let D : PartialDiffeomorph ((𝓡 m).prod (𝓡 0)) ((𝓡 m).prod (𝓡 0))
      (Model m × Model 0) (M × Model 0) ∞ :=
    ⟨P.toPartialEquiv,P.open_source,P.open_target,hf.prodMap hi0,hi.prodMap hi0⟩
  let S := Diffeomorph.prodComm (𝓡 0) (𝓡 m) (Model 0) (Model m) ∞
  have hsP (y : Model m × Model 0) : y ∈ P.source := ⟨by rw [hs]; trivial, trivial⟩
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun y => P.continuousAt (hsP y)
  refine ⟨⟨P ∘ S,cp.comp S.continuous⟩, ?_, ?_, hx⟩
  · exact fun a b h => S.injective (P.injOn (hsP (S a)) (hsP (S b)) h)
  · intro y
    exact (S.isLocalDiffeomorph y).comp _ _ (D.isLocalDiffeomorphAt _ _ _ (hsP (S y)))

lemma pointVal {M : Type} [TopologicalSpace M] [ChartedSpace (Model m) M]
    [IsManifold (𝓡 m) ∞ M] (a : Cochain M (Four 0)) (ha : RepresentsL m 0 M a)
    (s : Simplex M (Four 0)) :
    a s = (signature 0 (Finsupp.single (ContinuousMap.const _ (0 : Model 0)) 1) : ℚ) := by
  obtain ⟨e,hi,hd,hx⟩ := pointTube (m:=m) (s default)
  let pr : C(Model 0,M) := ⟨fun y => (e (y,0)).1,by fun_prop⟩
  have eq : pr.comp (ContinuousMap.const _ 0) = s := by
    exact ContinuousMap.ext fun t => hx.trans (congrArg s (Subsingleton.elim _ _))
  have r := ha.2 (Model 0) _ pointFundamental m 0 e hi hd
  dsimp only at r
  rw [pair,Finsupp.linearCombination_single,one_smul] at r
  rw [← eq]
  exact r

lemma vanishingLeft {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Model (Four 0+d)) M] [ChartedSpace (Model (Four 0+d)) N]
    [IsManifold (𝓡 (Four 0+d)) ∞ M] [IsManifold (𝓡 (Four 0+d)) ∞ N]
    (z : Chain M (Four 0+d)) (w : Chain N (Four 0+d))
    (h : C(N,M)) (e : ∃ c, push h w - z = boundary c)
    (a : Cochain M (Four 0)) (b : Cochain N (Four 0))
    (ha : RepresentsL (Four 0+d) 0 M a) (hb : RepresentsL (Four 0+d) 0 N b)
    (u : Cochain M d) (hu : IsCocycle u) :
    pair (cup a u) z = pair (cup b (pull h u)) w := by
  have E : pull h a = b := funext fun s =>
    (pointVal a ha (h.comp s)).trans (pointVal b hb s).symm
  rw [orient h w z e ha.1 hu, E]

section
open CategoryTheory AlgebraicTopology Opposite
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]

-- Transport via the alternating face complex, following @KOTATOYADA, board 3396137.
lemma complexHt {C D : ChainComplex (ModuleCat ℤ) ℕ} {f g : C ⟶ D}
    (H : Homotopy f g) (n : ℕ) (z : C.X n)
    (hz : ∀ j, n = j + 1 → (C.d n j).hom z = 0) :
    (f.f n).hom z - (g.f n).hom z = (D.d (n+1) n).hom ((H.hom n (n+1)).hom z) := by
  rw [H.comm, prevD_eq (j':=n+1) (w:=by simp)]
  cases n with
  | zero => rw [dNext_eq_zero _ _ (by simp)]; simp
  | succ n =>
    erw [dNext_eq (i':=n) (w:=by simp)]
    simp [hz n rfl]

lemma toComplexBd (U : Type) [TopologicalSpace U] (n : ℕ) (w : Chain U (n+1)) :
    let X := TopCat.of U
    let C := (alternatingFaceMapComplex (ModuleCat ℤ)).obj (TopCat.toSSet.obj X ⋙ ModuleCat.free ℤ)
    let E : ∀ j, Chain U j ≃ₗ[ℤ] C.X j := fun j => Finsupp.domLCongr (M:=ℤ) (R:=ℤ)
      (TopCat.toSSetObjEquiv X (op (SimplexCategory.mk j))).symm
    (C.d (n+1) n).hom (E (n+1) w) = E n (boundary w) := by
  intro X C E
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add, map_add, i, j, map_add, map_add]
  | single s r =>
    erw [boundary, Finsupp.linearCombination_single, map_smul, map_sum, Finset.smul_sum]
    dsimp only [C, E, X]
    erw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum,
      Finsupp.domLCongr_single, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    erw [Finsupp.domLCongr_single]
    erw [ModuleCat.hom_zsmul]
    change (-1:ℤ)^i.val • Finsupp.mapDomain _ (Finsupp.single _ r) = _
    erw [Finsupp.mapDomain_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl

lemma toComplexPush (h : C(U,V)) (n : ℕ) (z : Chain U n) :
    let C := fun (A : Type) [TopologicalSpace A] =>
      (alternatingFaceMapComplex (ModuleCat ℤ)).obj (TopCat.toSSet.obj (TopCat.of A) ⋙ ModuleCat.free ℤ)
    let E : ∀ (A : Type) [TopologicalSpace A], Chain A n ≃ₗ[ℤ] (C A).X n :=
      fun (A : Type) [TopologicalSpace A] =>
      Finsupp.domLCongr (M:=ℤ) (R:=ℤ)
        (TopCat.toSSetObjEquiv (TopCat.of A) (op (SimplexCategory.mk n))).symm
    let f := (alternatingFaceMapComplex (ModuleCat ℤ)).map
      (Functor.whiskerRight (TopCat.toSSet.map (TopCat.ofHom h)) (ModuleCat.free ℤ))
    (f.f n).hom (E U z) = E V (push h z) := by
  intro C E f
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add, map_add, i, j, map_add, map_add]
  | single s r =>
    erw [push, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    dsimp only [E, f]
    erw [Finsupp.domLCongr_single, Finsupp.domLCongr_single]
    change Finsupp.mapDomain _ (Finsupp.single _ r) = _
    erw [Finsupp.mapDomain_single]
    rfl
end

section
open CategoryTheory AlgebraicTopology Opposite
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]

set_option maxHeartbeats 800000 in
lemma htPush {h g : C(U,V)} (H : h.Homotopic g) (z : Chain U n) (hz : IsCycle z) :
    ∃ c, push h z - push g z = boundary c := by
  let CX := fun (A : Type) [TopologicalSpace A] =>
      (alternatingFaceMapComplex (ModuleCat ℤ)).obj (TopCat.toSSet.obj (TopCat.of A) ⋙ ModuleCat.free ℤ)
  let E : ∀ (A : Type) [TopologicalSpace A] (j : ℕ), Chain A j ≃ₗ[ℤ] (CX A).X j :=
    fun (A : Type) [TopologicalSpace A] j =>
      Finsupp.domLCongr (M:=ℤ) (R:=ℤ)
        (TopCat.toSSetObjEquiv (TopCat.of A) (op (SimplexCategory.mk j))).symm
  let F : C(U,V) → (CX U ⟶ CX V) := fun f => (alternatingFaceMapComplex (ModuleCat ℤ)).map
      (Functor.whiskerRight (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.free ℤ))
  obtain ⟨H⟩ := H
  let T : TopCat.Homotopy (TopCat.ofHom h) (TopCat.ofHom g) := H
  let K : Homotopy (F h) (F g) :=
    (T.toSSet.toSimplicialObjectHomotopy.whiskerRight (ModuleCat.free ℤ)).toChainHomotopy
  have hz' : ∀ j, n = j + 1 → ((CX U).d n j).hom (E U n z) = 0 := by
    intro j e
    subst n
    change boundary z = 0 at hz
    exact (toComplexBd U j z).trans ((congrArg (E U j) hz).trans (map_zero _))
  refine ⟨(E V (n+1)).symm ((K.hom n (n+1)).hom (E U n z)),?_⟩
  apply (E V n).injective
  have a : ((F h).f n).hom (E U n z) = E V n (push h z) := toComplexPush h n z
  have b : ((F g).f n).hom (E U n z) = E V n (push g z) := toComplexPush g n z
  have c (w : Chain V (n+1)) : ((CX V).d (n+1) n).hom (E V _ w) = E V _ (boundary w) :=
    toComplexBd V n w
  rw [map_sub, ← a, ← b, complexHt K n _ hz', ← c, LinearEquiv.apply_symm_apply]
end

lemma push_compose (g : C(Y,B)) (h : C(X,Y)) (z : Chain X n) :
    push (g.comp h) z = push g (push h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add, i, j, map_add, map_add]
  | single s r => simp [push, Finsupp.linearCombination_single]

lemma push_identity (z : Chain X n) : push (ContinuousMap.id X) z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add,i,j]
  | single s r => simp [push, Finsupp.linearCombination_single]

lemma invOrientation {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (h : U ≃ₕ V) (z : Chain U n) (w : Chain V n) (hz : IsCycle z)
    (t : ∃ c, push h.toFun z - w = boundary c) :
    ∃ c, push h.invFun w - z = boundary c := by
  obtain ⟨c,hc⟩ := t
  obtain ⟨u,hu⟩ := htPush h.left_inv z hz
  rw [push_identity, push_compose] at hu
  refine ⟨u - push h.invFun c, ?_⟩
  rw [map_sub, ← boundaryPush, ← hc, map_sub, ← hu]
  abel

lemma closedLin {r : ℕ} (a : Fin r → Cochain X p) (ha : ∀ i, IsCocycle (a i))
    (t : Fin r → ℚ) : IsCocycle (∑ i, t i • a i) := by
  intro s
  have eq (z : Chain X p) : pair (∑ i, t i • a i) z = ∑ i, t i * pair (a i) z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add _ _ i j =>
      rw [map_add, i, j, ← Finset.sum_add_distrib]
      simp only [map_add, mul_add]
    | single x v =>
      simp [pair, Finsupp.linearCombination_single, zsmul_eq_mul, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq]
  exact Finset.sum_eq_zero fun i _ => by rw [ha i s, mul_zero]

lemma familyPull (h : C(X,Y)) (z : Chain X (Four k)) (w : Chain Y (Four k))
    (e : ∃ c, push h z - w = boundary c) (sg : ℚ) (r : ℕ)
    (H : ∃ a : Fin r → Cochain Y (Middle k), (∀ i, IsCocycle (a i)) ∧
      ∀ t : Fin r → ℚ, t ≠ 0 → let v := ∑ i, t i • a i; 0 < sg * pair (cup v v) w) :
    ∃ a : Fin r → Cochain X (Middle k), (∀ i, IsCocycle (a i)) ∧
      ∀ t : Fin r → ℚ, t ≠ 0 → let v := ∑ i, t i • a i; 0 < sg * pair (cup v v) z := by
  obtain ⟨a,ha,hd⟩ := H
  refine ⟨fun i => pull h (a i), fun i => closedPull _ (ha i), ?_⟩
  intro t ht
  have hc := closedLin a ha t
  have hp := hd t ht
  have hh : pull h (∑ i, t i • a i) = ∑ i, t i • pull h (a i) := by
    ext s
    simp [pull, Finset.sum_apply]
  dsimp only at hp ⊢
  rw [orient h z w e hc hc, hh] at hp
  exact hp

lemma sigInvariant {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (h : U ≃ₕ V) (z : Chain U (Four k)) (w : Chain V (Four k)) (hz : IsCycle z)
    (t : ∃ c, push h.toFun z - w = boundary c) : signature k z = signature k w := by
  have ht := invOrientation h z w hz t
  have ee (sg : ℚ) : inertia k z sg = inertia k w sg := by
    unfold inertia
    apply congrArg sSup
    ext r
    exact ⟨familyPull h.invFun w z ht sg r, familyPull h.toFun z w t sg r⟩
  rw [signature,signature,ee,ee]

lemma unweighted {U : Type} [TopologicalSpace U] [T2Space U]
    [CompactSpace U] [SecondCountableTopology U]
    [ChartedSpace (Model (Four k)) U] [IsManifold (𝓡 (Four k)) ∞ U]
    (z : Chain U (Four k)) (hz : IsFundamental z)
    (a : Cochain U (Four k)) (ha : RepresentsL (Four k) k U a) :
    pair a z = (signature k z : ℚ) := by
  exact ha.2 U z hz 0 0 (ContinuousMap.id _) Function.injective_id
    (Diffeomorph.refl ((𝓡 (Four k)).prod (𝓡 0)) _ ∞).isLocalDiffeomorph

lemma constantCup (a : Cochain X p) (u : Cochain X 0) (r : ℚ)
    (hu : ∀ s, u s = r) (z : Chain X p) :
    pair (cup a u) z = pair a z * r := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => rw [map_add, i, j, map_add, add_mul]
  | single s v =>
    have he : restrict (n:=p) (m:=p) (fun i => ⟨i.val, by omega⟩) s = s := by
      change restrict id s = s
      ext x
      simp [restrict]
    simp only [pair, Finsupp.linearCombination_single, zsmul_eq_mul, cup, hu, he, mul_assoc]

section
open CategoryTheory Opposite
universe u

lemma onEdge {a : Cochain X 0} (ha : IsCocycle a)
    (f : Simplex X n) (u v : stdSimplex ℝ (Fin (n+1))) :
    a (ContinuousMap.const _ (f u)) = a (ContinuousMap.const _ (f v)) := by
  have hc : PathConnectedSpace (stdSimplex ℝ (Fin (n+1))) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_stdSimplex ℝ _).isPathConnected ⟨_,u.property⟩)
  let g := (PathConnectedSpace.joined v u).somePath
  let t : C(stdSimplex ℝ (Fin 2),unitInterval) :=
    ⟨fun x => ⟨x.val 1, x.property.1 1, by
      have he := x.property.2
      rw [Fin.sum_univ_two] at he
      linarith [x.property.1 0]⟩, ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _⟩
  let s : Simplex X 1 := f.comp (g.toContinuousMap.comp t)
  have e (i : Fin 2) : restrict (n:=0) i.succAbove s =
      ContinuousMap.const _ (s (stdSimplex.vertex (i.succAbove 0))) := by
    ext x
    rw [Subsingleton.elim x (stdSimplex.vertex 0)]
    simp [restrict, stdSimplex.map_vertex]
  have left : t (stdSimplex.vertex 0) = 0 := by ext; simp [t, stdSimplex.vertex]
  have right : t (stdSimplex.vertex 1) = 1 := by ext; simp [t, stdSimplex.vertex]
  have hx := ha s
  rw [valueFace, Fin.sum_univ_two, e, e] at hx
  simpa [s, left, right, Fin.succAbove, sub_eq_zero, ← sub_eq_add_neg] using hx

set_option maxHeartbeats 800000 in
lemma oneVertex (A : SSet.{u}) (b : A.obj (op (SimplexCategory.mk 0)))
    (hb : ∀ z, z = b) (x : Cochain (SSet.toTop.obj A) 0) (hx : IsCocycle x) :
    ∃ r, ∀ s, x s = r := by
  let R := SSet.toTop.obj A
  let j : A ⟶ TopCat.toSSet.obj R := sSetTopAdj.unit.app A
  let z := R.toSSetObjEquiv _ (j.app _ b)
  let value : R → ℚ := fun t => x (ContinuousMap.const _ t)
  let r := value (z default)
  let : TopologicalSpace (ULift.{u} ℚ) := ⊤
  let Q := TopCat.of (ULift.{u} ℚ)
  let g : R ⟶ Q := TopCat.ofHom ⟨fun t => ULift.up (value t), continuous_top⟩
  let h : R ⟶ Q := TopCat.ofHom ⟨fun _ => ULift.up r, continuous_top⟩
  have eh : g = h := by
    apply (sSetTopAdj.homEquiv A Q).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    apply NatTrans.ext
    funext m
    ext w
    apply (Q.toSSetObjEquiv m).injective
    ext t
    let f := R.toSSetObjEquiv m (j.app m w)
    change value (f t) = r
    let e := SimplexCategory.const (SimplexCategory.mk 0) m.unop 0
    have eq : A.map e.op w = b := hb _
    have eq' : j.app _ b = (TopCat.toSSet.obj R).map e.op (j.app m w) := by
      rw [← eq]
      exact NatTrans.naturality_apply j e.op w
    have H : z default = f (stdSimplex.map e default) := by
      unfold z
      rw [eq']
      exact TopCat.toSSetObjEquiv_naturality_apply e _ _
    unfold r
    rw [H]
    exact onEdge hx (n:=m.unop.len) f _ _
  refine ⟨r,fun s => ?_⟩
  have e := congrArg (fun l : R ⟶ Q => (l (s default)).down) eh
  change x (ContinuousMap.const _ (s default)) = r at e
  exact (congrArg x (show s = ContinuousMap.const _ (s default) from
    ContinuousMap.ext fun t => congrArg s (Subsingleton.elim _ _))).trans e
lemma bgConstant (G : Type u) [Group G] (x : Cochain (BG G) 0) (hx : IsCocycle x) :
    ∃ r, ∀ s, x s = r := by
  refine oneVertex (nerve (SingleObj G)) (nerveEquiv.symm (default : SingleObj G)) ?_ x hx
  intro z
  apply (nerveEquiv (C:=SingleObj G)).injective
  exact Subsingleton.elim _ _
end

lemma weightZero {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (Model (Four k)) M] [ChartedSpace (Model (Four k)) N]
    [IsManifold (𝓡 (Four k)) ∞ M] [IsManifold (𝓡 (Four k)) ∞ N]
    (z : Chain M (Four k)) (w : Chain N (Four k))
    (m : IsFundamental z) (n : IsFundamental w)
    (h : N ≃ₕ M) (t : ∃ c, push h.toFun w - z = boundary c)
    (G : Type*) [Group G] (f : C(M,BG G)) (x : Cochain (BG G) 0) (hx : IsCocycle x)
    (a : Cochain M (Four k)) (b : Cochain N (Four k))
    (ha : RepresentsL (Four k) k M a) (hb : RepresentsL (Four k) k N b) :
    pair (cup a (pull f x)) z = pair (cup b (pull (f.comp h.toFun) x)) w := by
  obtain ⟨r,hr⟩ := bgConstant G x hx
  rw [constantCup a (pull f x) r (fun s => hr (f.comp s)), constantCup b (pull (f.comp h.toFun) x) r (fun s => hr ((f.comp h.toFun).comp s)),
    unweighted z m a ha, unweighted w n b hb, sigInvariant h w z n.1 t]

section Forms

variable {V : Type} [AddCommGroup V] [Module ℚ V]

lemma sumFrame (a : Fin n → V) :
    ∃ L : (Fin n → ℚ) →ₗ[ℚ] V, ∀ t, L t = ∑ i, t i • a i := by
  exact ⟨{ toFun := fun t => ∑ i, t i • a i
           map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
           map_smul' := by intro x y; simp [Finset.smul_sum,smul_smul] },fun _ => rfl⟩

lemma inertiaMax (Q : V → ℚ)
    (A : Submodule ℚ V) (s : ℚ)
    (bound : ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℚ D) (_ : FiniteDimensional ℚ D)
      (L : V →ₗ[ℚ] D), ∀ v, L v = 0 → Q v = 0) :
    let r := sSup {r : ℕ | ∃ a : Fin r → V, (∀ i, a i ∈ A) ∧
      ∀ t : Fin r → ℚ, t ≠ 0 → 0 < s * Q (∑ i, t i • a i)}
    (∃ L : (Fin r → ℚ) →ₗ[ℚ] V, (∀ x, L x ∈ A) ∧ ∀ x, x ≠ 0 → 0 < s * Q (L x)) ∧
    ∀ (D : Type) [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D] (L : D →ₗ[ℚ] V),
      (∀ x, L x ∈ A) → (∀ x, x ≠ 0 → 0 < s * Q (L x)) → Module.finrank ℚ D ≤ r := by
  intro r
  let T := {r : ℕ | ∃ a : Fin r → V, (∀ i, a i ∈ A) ∧
      ∀ t : Fin r → ℚ, t ≠ 0 → 0 < s * Q (∑ i, t i • a i)}
  have h0 : T.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun x h =>
    False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨D,i,j,f,F,hF⟩ := bound
  have hb : BddAbove T := by
    refine ⟨Module.finrank ℚ D,?_⟩
    rintro n ⟨a,_,ha⟩
    obtain ⟨L,hL⟩ := sumFrame a
    have hi : Function.Injective (F.comp L) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      by_contra hn
      have h := ha x hn
      rw [← hL, hF _ hx, mul_zero] at h
      exact (lt_irrefl _) h
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  constructor
  · obtain ⟨a,ha,h⟩ := (show r ∈ T from Nat.sSup_mem h0 hb)
    obtain ⟨L,hL⟩ := sumFrame a
    refine ⟨L,fun x => ?_,fun x hx => by rw [hL]; exact h x hx⟩
    rw [hL]
    exact A.sum_mem fun i _ => A.smul_mem _ (ha i)
  · intro U _ _ _ L hL h
    let b := Module.finBasis ℚ U
    apply le_csSup hb
    refine ⟨fun i => L (b i),fun i => hL _,fun x hx => ?_⟩
    have hx' : b.equivFun.symm x ≠ 0 := by
      intro e
      exact hx (b.equivFun.symm.injective (e.trans (map_zero _).symm))
    simpa only [b.equivFun_symm_apply,map_sum,map_smul] using h _ hx'

variable (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (hs : ∀ x y, B x y = B y x)
variable (I : Submodule ℚ V → ℚ → ℕ)
variable (maxI : ∀ (A : Submodule ℚ V) (s : ℚ),
    (∃ L : (Fin (I A s) → ℚ) →ₗ[ℚ] V, (∀ x, L x ∈ A) ∧ ∀ x, x ≠ 0 → 0 < s * B (L x) (L x)) ∧
    ∀ (D : Type) [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D] (L : D →ₗ[ℚ] V),
      (∀ x, L x ∈ A) → (∀ x, x ≠ 0 → 0 < s * B (L x) (L x)) → Module.finrank ℚ D ≤ I A s)

include maxI in
lemma indexBound (A : Submodule ℚ V) (s : ℚ) (y : V) :
    I A s ≤ I (A ⊓ LinearMap.ker (B y)) s + 1 := by
  obtain ⟨L,hm,hp⟩ := (maxI A s).1
  let F := (B y).comp L
  have l := (maxI (A ⊓ LinearMap.ker (B y)) s).2 (LinearMap.ker F)
    (L.comp (LinearMap.ker F).subtype) (fun x => ⟨hm x.val,x.property⟩)
    (fun x hx => hp x.val (fun h => hx (Subtype.ext h)))
  have r := F.finrank_range_add_finrank_ker
  have u := (LinearMap.range F).finrank_le
  simp only [Module.finrank_self, Module.finrank_pi,Fintype.card_fin] at r u
  omega

include maxI in
lemma indexMono {A W : Submodule ℚ V} (h : A ≤ W) (s : ℚ) : I A s ≤ I W s := by
  obtain ⟨L,hm,hp⟩ := (maxI A s).1
  simpa using (maxI W s).2 _ L (fun x => h (hm x)) hp

include hs maxI in
lemma indexNeg (A : Submodule ℚ V) (s : ℚ) (y : V) (hy : y ∈ A)
    (hq : s * B y y < 0) : I A s = I (A ⊓ LinearMap.ker (B y)) s := by
  refine le_antisymm ?_ (indexMono B I maxI inf_le_left s)
  obtain ⟨L,hm,hp⟩ := (maxI A s).1
  let f := (B y y)⁻¹ • ((B y).comp L)
  let J := L - f.smulRight y
  have ny : B y y ≠ 0 := fun h => by rw [h,mul_zero] at hq; exact lt_irrefl _ hq
  have H (x) : B y (J x) = 0 := by
    change B y (L x - f x • y) = 0
    simp only [map_sub,map_smul,f,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
    field_simp
    ring
  have HM (x) : J x ∈ A ⊓ LinearMap.ker (B y) :=
    ⟨A.sub_mem (hm x) (A.smul_mem _ hy),H x⟩
  have HP (x) (hx : x ≠ 0) : 0 < s * B (J x) (J x) := by
    have e : L x = J x + f x • y := (sub_add_cancel _ _).symm
    have h := hp x hx
    rw [e] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs (J x) y, H x, mul_zero, add_zero, zero_add] at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f x)) hq.le]
  simpa using (maxI _ s).2 _ J HM HP

include hs maxI in
lemma indexGain (A : Submodule ℚ V) (s : ℚ) (y : V) (hy : y ∈ A)
    (u : V) (hu : u ∈ A) (hq : 0 < s * B u u)
    (orth : ∀ x, x ∈ A → B y x = 0 → B u x = 0 ∨ (B y y = 0 ∧ B u y ≠ 0)) :
    I A s = I (A ⊓ LinearMap.ker (B y)) s + 1 := by
  refine le_antisymm (indexBound B I maxI _ _ _) ?_
  obtain ⟨L,hm,hp⟩ := (maxI (A ⊓ LinearMap.ker (B y)) s).1
  let f := (B u y)⁻¹ • ((B u).comp L)
  let J := L - f.smulRight y
  have EQ (x) : B u (J x) = 0 ∧ B (J x) (J x) = B (L x) (L x) := by
    obtain ⟨h1,h2⟩ := hm x
    change B y (L x) = 0 at h2
    change B u (L x - f x • y) = 0 ∧ B (L x - f x • y) (L x - f x • y) = _
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      hs (L x) y,h2,mul_zero,sub_zero,zero_sub]
    rcases orth (L x) h1 h2 with e | ⟨h0,hne⟩
    · simp [f,e]
    · simp [f,h0]
      field_simp
      ring
  let D := Fin (I (A ⊓ LinearMap.ker (B y)) s) → ℚ
  let K : (D × ℚ) →ₗ[ℚ] V := J.comp (LinearMap.fst ℚ _ _) + (LinearMap.snd ℚ _ _).smulRight u
  have KM (x) : K x ∈ A :=
    A.add_mem (A.sub_mem (hm x.1).1 (A.smul_mem _ hy)) (A.smul_mem x.2 hu)
  have KP (x) (hx : x ≠ 0) : 0 < s * B (K x) (K x) := by
    rcases x with ⟨x,t⟩
    change 0 < s * B (J x + t • u) (J x + t • u)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hs (J x) u,(EQ x).1,(EQ x).2,mul_zero,add_zero,zero_add]
    by_cases e : x = 0
    · subst x
      have ht : t ≠ 0 := fun h => hx (Prod.ext rfl h)
      simp only [map_zero,zero_add]
      nlinarith [mul_pos (sq_pos_of_ne_zero ht) hq]
    · nlinarith [hp x e, mul_nonneg (sq_nonneg t) hq.le]
  simpa [D,Module.finrank_prod] using (maxI A s).2 _ K KM KP

include hs maxI in
lemma indexNull (A : Submodule ℚ V) (s : ℚ) (ns : s ≠ 0) (y : V) (hy : y ∈ A)
    (h0 : B y y = 0) (x : V) (hx : x ∈ A) (hne : B y x ≠ 0) :
    I A s = I (A ⊓ LinearMap.ker (B y)) s + 1 := by
  let c := (s - B x x) / (2 * B y x)
  let u := x + c • y
  have eq : B u u = s := by
    simp only [u,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h0,hs x y]
    unfold c
    field_simp
    ring
  apply indexGain B hs I maxI A s y hy u (A.add_mem hx (A.smul_mem c hy))
  · rw [eq]; exact mul_self_pos.mpr ns
  · intro v _ _
    right
    exact ⟨h0,by rw [hs]; simpa [u,h0] using hne⟩

include hs maxI in
lemma indexDiag (A : Submodule ℚ V) (y : V) (hy : y ∈ A) (ne : B y y ≠ 0) :
    let W := A ⊓ LinearMap.ker (B y)
    (I A 1 : ℤ) - I A (-1) = (I W 1 : ℤ) - I W (-1) + (if 0 < B y y then 1 else -1) ∧
    I W 1 + I W (-1) < I A 1 + I A (-1) := by
  intro W
  rcases lt_or_gt_of_ne ne with h | h
  · have a := indexNeg B hs I maxI A 1 y hy (by simpa)
    have b := indexGain B hs I maxI A (-1) y hy y hy (by simpa) (fun _ _ h => Or.inl h)
    rw [if_neg (not_lt.mpr h.le)]
    unfold W
    omega
  · have a := indexNeg B hs I maxI A (-1) y hy (by simpa)
    have b := indexGain B hs I maxI A 1 y hy y hy (by simpa) (fun _ _ h => Or.inl h)
    rw [if_pos h]
    unfold W
    omega

include hs maxI in
lemma indexSplit (P : Submodule ℚ V) (A W : Submodule ℚ V) (hW : W ≤ A)
    (hP : ∀ x, x ∈ P ↔ x ∈ A ∧ ∀ u ∈ W, B u x = 0) :
    (I A 1 : ℤ) - I A (-1) = ((I W 1 : ℤ) - I W (-1)) + ((I P 1 : ℤ) - I P (-1)) := by
  induction em : I A 1 + I A (-1) using Nat.strong_induction_on generalizing A W with
  | h m ih =>
    by_cases hn : ∃ y ∈ W, B y y ≠ 0
    · obtain ⟨y,hy,ne⟩ := hn
      let K := LinearMap.ker (B y)
      have hP' : ∀ x, x ∈ P ↔ x ∈ A ⊓ K ∧ ∀ u ∈ W ⊓ K, B u x = 0 := by
        intro x
        rw [hP]
        constructor
        · rintro ⟨a,b⟩
          exact ⟨⟨a,b y hy⟩,fun u hu => b u hu.1⟩
        · rintro ⟨⟨a,b⟩,c⟩
          change B y x = 0 at b
          refine ⟨a,fun u hu => ?_⟩
          let t := B y u / B y y
          have ht : u - t • y ∈ K := by
            change B y (u - t • y) = 0
            rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]
          have e := c _ ⟨W.sub_mem hu (W.smul_mem _ hy),ht⟩
          simpa [b] using e
      obtain ⟨e,l⟩ := indexDiag B hs I maxI A y (hW hy) ne
      have f := (indexDiag B hs I maxI W y hy ne).1
      have g := ih _ (l.trans_eq em) (A ⊓ K) (W ⊓ K) (inf_le_inf_right _ hW) hP' rfl
      unfold K at g
      omega
    push Not at hn
    by_cases ht : ∀ y ∈ W, ∀ x ∈ A, B y x = 0
    · have e : P = A := by
        ext x
        rw [hP]
        exact ⟨fun h => h.1,fun h => ⟨h,fun y hy => ht y hy x h⟩⟩
      have z (s : ℚ) : I W s = 0 := by
        obtain ⟨F,hF,hq⟩ := (maxI W s).1
        by_contra h
        have hnz : (fun _ : Fin (I W s) => (1:ℚ)) ≠ 0 :=
          fun f => one_ne_zero (congrFun f ⟨0,Nat.pos_of_ne_zero h⟩)
        have b := hq _ hnz
        rw [hn _ (hF _),mul_zero] at b
        exact lt_irrefl _ b
      rw [e,z,z]
      omega
    push Not at ht
    obtain ⟨y,hy,x,hx,hne⟩ := ht
    let K := LinearMap.ker (B y)
    have hw : W ≤ A ⊓ K := by
      refine le_inf hW ?_
      intro u hu
      have e := hn _ (W.add_mem hy hu)
      simp only [map_add,LinearMap.add_apply,hn _ hy,hn _ hu,hs u y] at e
      change B y u = 0
      linarith
    have hP' : ∀ v, v ∈ P ↔ v ∈ A ⊓ K ∧ ∀ w ∈ W, B w v = 0 := by
      intro v
      rw [hP]
      exact ⟨fun h => ⟨⟨h.1,h.2 y hy⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    have a := indexNull B hs I maxI A 1 one_ne_zero y (hW hy) (hn _ hy) x hx hne
    have b := indexNull B hs I maxI A (-1) (by norm_num) y (hW hy) (hn _ hy) x hx hne
    have l : I (A ⊓ K) 1 + I (A ⊓ K) (-1) < m := by unfold K; omega
    have g := ih _ l _ _ hw hP' rfl
    unfold K at g
    omega
end Forms

section CupForms
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]

lemma cupPairing (y : Chain U (p+p)) :
    ∃ B : Cochain U p →ₗ[ℚ] Cochain U p →ₗ[ℚ] ℚ, ∀ a b,
      B a b = (pair (cup a b) y + pair (cup b a) y) / 2 := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add _ _ i j =>
    obtain ⟨B,hB⟩ := i
    obtain ⟨C,hC⟩ := j
    refine ⟨B+C,fun a b => ?_⟩
    simp only [LinearMap.add_apply,hB,hC,map_add]
    ring
  | single s r =>
    let L : Cochain U p →ₗ[ℚ] ℚ :=
      ⟨⟨fun a => a (restrict (n:=p) (fun i => ⟨i.val,by omega⟩) s),fun _ _ => rfl⟩,fun _ _ => rfl⟩
    let R : Cochain U p →ₗ[ℚ] ℚ :=
      ⟨⟨fun a => a (restrict (n:=p) (fun i => ⟨p+i.val,by omega⟩) s),fun _ _ => rfl⟩,fun _ _ => rfl⟩
    refine ⟨((r:ℚ)/2) • (L.smulRight R + R.smulRight L),fun a b => ?_⟩
    simp only [pair, Finsupp.linearCombination_single, zsmul_eq_mul, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smulRight_apply, smul_eq_mul]
    change (r:ℚ) / 2 * (L a * R b + R a * L b) = ((r:ℚ) * (L a * R b) + (r:ℚ) * (L b * R a)) / 2
    ring

lemma finiteSample (y : Chain U (p+p)) :
    ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℚ D) (_ : FiniteDimensional ℚ D)
      (L : Cochain U p →ₗ[ℚ] D), ∀ a, L a = 0 → pair (cup a a) y = 0 := by
  let get := fun a : Cochain U p => fun s : y.support =>
    a (restrict (fun i => ⟨i.val, by omega⟩) s.val)
  let L : Cochain U p →ₗ[ℚ] (y.support → ℚ) :=
    ⟨⟨get, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  refine ⟨_,inferInstance,inferInstance,inferInstance,L,fun a he => ?_⟩
  rw [pair,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  have h : get a ⟨s,hs⟩ = 0 := congrFun he ⟨s,hs⟩
  unfold get at h
  simp only [cup,h,zero_mul,smul_zero]

lemma closedSpace (U : Type) [TopologicalSpace U] (p : ℕ) :
    ∃ A : Submodule ℚ (Cochain U p), ∀ a, a ∈ A ↔ IsCocycle a := by
  refine ⟨{ carrier := {a | IsCocycle a}
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ },fun _ => Iff.rfl⟩
  · intro a b ha hb s
    have ea := ha s
    have eb := hb s
    rw [valueFace] at ea eb ⊢
    simp only [Pi.add_apply,mul_add, Finset.sum_add_distrib, ea,eb,add_zero]
  · intro s
    simp [valueFace]
  · intro c a ha s
    have ea := ha s
    rw [valueFace] at ea ⊢
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c, ← Finset.mul_sum, ea, mul_zero]

set_option maxHeartbeats 900000 in
lemma sigSplit (g : C(U,V)) (y : Chain U (Four k)) :
    let J := fun s : ℚ => sSup {l : ℕ | ∃ a : Fin l → Cochain U (Middle k),
      (∀ i, IsCocycle (a i) ∧ ∀ b : Cochain V (Middle k), IsCocycle b →
        let v := pull g b
        pair (cup v (a i)) y + pair (cup (a i) v) y = 0) ∧
        ∀ t : Fin l → ℚ, t ≠ 0 → let v := ∑ i, t i • a i; 0 < s * pair (cup v v) y}
    signature k y = signature k (push g y) + ((J 1 : ℤ) - J (-1)) := by
  intro J
  obtain ⟨B,hB⟩ := cupPairing (p:=Middle k) y
  have symm (x z) : B x z = B z x := by rw [hB,hB,add_comm]
  have diag (x) : B x x = pair (cup x x) y := by rw [hB]; ring
  obtain ⟨A,hA⟩ := closedSpace U (Middle k)
  obtain ⟨T,hT⟩ := closedSpace V (Middle k)
  let L : Cochain V (Middle k) →ₗ[ℚ] Cochain U (Middle k) :=
    ⟨⟨pull g,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let W := T.map L
  let P : Submodule ℚ (Cochain U (Middle k)) := A ⊓ ⨅ u : W, LinearMap.ker (B u.val)
  have hW : W ≤ A := by
    rintro _ ⟨a,ha,rfl⟩
    exact (hA _).mpr (closedPull g ((hT _).mp ha))
  have hP (x) : x ∈ P ↔ x ∈ A ∧ ∀ u ∈ W, B u x = 0 := by
    simp [P,Submodule.mem_iInf]
  have hP' (x) : x ∈ P ↔ IsCocycle x ∧ ∀ b : Cochain V (Middle k), IsCocycle b →
      pair (cup (pull g b) x) y + pair (cup x (pull g b)) y = 0 := by
    rw [hP,hA]
    apply and_congr_right
    intro _
    constructor
    · intro h b hb
      have e := h (pull g b) ⟨b,(hT b).mpr hb,rfl⟩
      rw [hB] at e
      linarith
    · rintro h _ ⟨b,hb,rfl⟩
      rw [hB]
      change (pair (cup (pull g b) x) y + pair (cup x (pull g b)) y) / 2 = 0
      rw [h b ((hT b).mp hb), zero_div]
  let I := fun (S : Submodule ℚ (Cochain U (Middle k))) (s : ℚ) =>
    sSup {l : ℕ | ∃ a : Fin l → Cochain U (Middle k), (∀ i, a i ∈ S) ∧
      ∀ t : Fin l → ℚ, t ≠ 0 → 0 < s * pair (cup (∑ i, t i • a i) (∑ i, t i • a i)) y}
  have hI (S : Submodule ℚ (Cochain U (Middle k))) (s : ℚ) :=
    inertiaMax (fun x => pair (cup x x) y) S s (finiteSample y)
  have eA (s) : I A s = inertia k y s := by simp only [I,hA,inertia]
  have eP (s) : I P s = J s := by simp only [I,hP',J]
  have eW (s) : I W s = inertia k (push g y) s := by
    unfold I inertia
    apply congrArg sSup
    ext r
    have e (a : Fin r → Cochain V (Middle k)) (t : Fin r → ℚ) :
        pair (cup (∑ i, t i • a i) (∑ i, t i • a i)) (push g y) =
        pair (cup (∑ i, t i • L (a i)) (∑ i, t i • L (a i))) y := by
      rw [pair_push, ← show L (∑ i, t i • a i) = ∑ i, t i • L (a i) by rw [map_sum]; simp]
      rfl
    constructor
    · rintro ⟨c,hc,hd⟩
      choose a ha he using fun i => (show ∃ a ∈ T, L a = c i from hc i)
      refine ⟨a,fun i => (hT _).mp (ha i),fun t ht => ?_⟩
      dsimp only
      simp only [e,he]
      exact hd t ht
    · rintro ⟨a,ha,hd⟩
      refine ⟨fun i => L (a i),fun i => ⟨a i,(hT _).mpr (ha i),rfl⟩,fun t ht => ?_⟩
      dsimp only
      rw [← e]
      exact hd t ht
  have H := indexSplit B symm I (by intro S s; simp only [diag]; exact hI S s) P A W hW hP
  rw [eA,eA,eW,eW,eP,eP] at H
  exact H
end CupForms

lemma integralCap (a : Cochain X p) (z : Chain X (p+q)) :
    ∃ (m : ℕ) (c : Chain X q), 0 < m ∧
      ∀ u : Cochain X q, pair u c = (m:ℚ) * pair (cup a u) z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨1,0, by decide,fun u => by simp⟩
  | add x y i j =>
    obtain ⟨m,c,hm,hc⟩ := i
    obtain ⟨n,b,hn,hb⟩ := j
    refine ⟨m*n, (n:ℤ) • c + (m:ℤ) • b, Nat.mul_pos hm hn,fun u => ?_⟩
    rw [map_add,map_smul,map_smul,hc,hb,map_add,zsmul_eq_mul,zsmul_eq_mul]
    push_cast
    ring
  | single s r =>
    let x := a (restrict (fun i => ⟨i.val, by omega⟩) s)
    let t := restrict (n:=q) (fun i => ⟨p+i.val, by omega⟩) s
    refine ⟨x.den,Finsupp.single t (r*x.num),x.den_pos,fun u => ?_⟩
    simp only [pair,Finsupp.linearCombination_single,zsmul_eq_mul,Int.cast_mul]
    change (r:ℚ) * (x.num:ℚ) * u t = _ * ((r:ℚ) * (x * u t))
    rw [← Rat.den_mul_eq_num]
    ring

lemma capCycle {a : Cochain X p} (ha : IsCocycle a)
    {z : Chain X (p+(q+1))} (hz : IsCycle z)
    (m : ℕ) (c : Chain X (q+1))
    (hc : ∀ u : Cochain X (q+1), pair u c = (m:ℚ) * pair (cup a u) z) :
    IsCycle c := by
  change boundary c = 0
  ext s
  classical
  let u : Cochain X q := fun v => if v = s then 1 else 0
  let f : Cochain X (q+1) := fun t => pair u (boundary (Finsupp.single t 1))
  have e (b : Chain X (q+1)) : pair f b = ((boundary b) s : ℚ) := by
    have a (w : Chain X q) : pair u w = (w s : ℚ) := by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add _ _ i j => rw [map_add,i,j];simp
      | single v r =>
        by_cases h : v = s <;> simp [h,u,pair,Finsupp.linearCombination_single]
    rw [← a]
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add _ _ i j => rw [map_add,i,j,map_add,map_add]
    | single v r =>
      rw [show Finsupp.single v r = r • Finsupp.single v (1:ℤ) by simp,
        map_smul,map_smul,map_smul]
      simp only [pair,Finsupp.linearCombination_single,one_smul]
      rfl
  have h := hc f
  rw [e,exactRight ha u z hz,mul_zero] at h
  exact_mod_cast h

lemma capEvaluate {a : Cochain X p} (ha : IsCocycle a) (z : Chain X (p+(q+1)))
    (hz : IsCycle z) (f : C(X,B)) (x v : Cochain B (q+1))
    (he : ∀ c : Chain B (q+1), IsCycle c → pair x c = pair v c) :
    pair (cup a (pull f x)) z = pair (cup a (pull f v)) z := by
  obtain ⟨m,c,hm,hc⟩ := integralCap (q:=q+1) a z
  have cy := capCycle ha hz m c hc
  change boundary c = 0 at cy
  have cp : IsCycle (push f c) := by
    change boundary (push f c) = 0
    rw [← boundaryPush,cy,map_zero]
  have h := he _ cp
  rw [pair_push,pair_push,hc,hc] at h
  exact mul_left_cancel₀ (by positivity : (m:ℚ) ≠ 0) h

lemma edgeOne (v : Cochain X 1) (s t : Simplex X 1)
    (e : ∀ i : Fin 2 → Fin 2, restrict i s = restrict i t) : v s = v t := by
  have h (u : Simplex X 1) : restrict id u = u := by ext; simp [restrict]
  exact congrArg v ((h s).symm.trans ((e id).trans (h t)))

lemma samePushed {U V M : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace M]
    (p : C(U,M)) (g : C(V,M)) (y : Chain U (Four k)) (t : Chain V (Four k))
    (h : ∀ b : Cochain M (Four k), IsCocycle b →
      pair (pull p b) y = pair (pull g b) t) :
    signature k (push p y) = signature k (push g t) := by
  have e (s : ℚ) : inertia k (push p y) s = inertia k (push g t) s := by
    unfold inertia
    apply congrArg sSup
    ext l
    simp only [Set.mem_ofPred_eq, pair_push]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    apply forall_congr'
    intro u
    have hc := closedLin a ha u
    rw [h _ (cupClosed hc hc)]
  rw [signature, signature, e, e]

set_option maxHeartbeats 1300000 in
lemma onCuts (thom : H2) (primitive : H3)
    (k d : ℕ) (hk : 0 < k) (hd : 0 < d)
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
    [CompactSpace M] [CompactSpace N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (Model (Four k+d)) M] [ChartedSpace (Model (Four k+d)) N]
    [IsManifold (𝓡 (Four k+d)) ∞ M] [IsManifold (𝓡 (Four k+d)) ∞ N]
    (z : Chain M (Four k+d)) (w : Chain N (Four k+d))
    (mz : IsFundamental z) (nw : IsFundamental w)
    (h : N ≃ₕ M) (t : ∃ c, push h.toFun w - z = boundary c)
    (u : Cochain M d) (hu : IsCocycle u)
    (he : ∀ s t : Simplex M d, (∀ v : Fin 2 → Fin (d+1), restrict v s = restrict v t) → u s = u t)
    (hn : ∃ c, IsCycle c ∧ pair u c ≠ 0)
    (a : Cochain M (Four k)) (b : Cochain N (Four k))
    (ha : RepresentsL (Four k+d) k M a) (hb : RepresentsL (Four k+d) k N b) :
    pair (cup a u) z = pair (cup b (pull h.toFun u)) w := by
  obtain ⟨r,hr,A⟩ := thom k d hk hd M z mz u hu
  obtain ⟨s,hs,D⟩ := thom k d hk hd N w nw (pull h.toFun u) (closedPull _ hu)
  let n := r*s
  have hpos : 0 < n := Nat.mul_pos hr hs
  obtain ⟨K,k1,k2,k3,k4,k5,k6,y,hy,i,j,e,hi,hj,ec⟩ :=
    A n hpos (dvd_mul_right r s)
  obtain ⟨T,t1,t2,t3,t4,t5,t6,v,hv,l,m,E,hl,hm,Ec⟩ :=
    D n hpos (dvd_mul_left s r)
  let p : C(K,M) := ⟨fun x => (e (x,0)).1,by fun_prop⟩
  let q : C(T,N) := ⟨fun x => (E (x,0)).1,by fun_prop⟩
  let g := h.toFun.comp q
  have hsame : signature k (push p y) = signature k (push g v) := by
    apply samePushed
    intro c hc
    change pair (pull p c) y = pair (pull q (pull h.toFun c)) v
    exact (ec c hc).trans ((congrArg ((n:ℚ) * ·) (orient h.toFun w z t hc hu)).trans
      (Ec _ (closedPull h.toFun hc)).symm)
  have hR := primitive k d hk hd M N z w mz nw h t u hu he hn n hpos
    (signature k y - signature k (push p y)) (signature k v - signature k (push g v))
  have R : signature k y - signature k (push p y) =
      signature k v - signature k (push g v) := by
    apply hR
    · refine ⟨K,k1,k2,k3,k4,k5,k6,y,hy,i,j,e,hi,hj,?_,ec⟩
      exact eq_sub_of_add_eq' (sigSplit p y).symm
    · refine ⟨T,t1,t2,t3,t4,t5,t6,v,hv,l,m,E,hl,hm,?_,Ec⟩
      exact eq_sub_of_add_eq' (sigSplit g v).symm
  have eSig : signature k y = signature k v := by omega
  apply mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity)
  rw [← ec _ ha.1, ← Ec _ hb.1]
  exact (ha.2 K y hy i j e hi hj).trans ((congrArg Int.cast eSig).trans
    (hb.2 T v hv l m E hl hm).symm)

section
open CategoryTheory Opposite
universe u v

lemma descendSmall (A : SSet.{u}) (Q : TopCat.{u})
    (a : ∀ n : SimplexCategory, A.obj (op n) → Simplex Q n.len)
    (ha : ∀ {m n : SimplexCategory} (f : m ⟶ n) s x,
      a m (A.map f.op s) x = a n s (stdSimplex.map f x)) :
    ∃ g : C(SSet.toTop.obj A, Q), ∀ n s x,
      g (((SSet.toTop.obj A).toSSetObjEquiv (op n)) ((sSetTopAdj.unit.app A).app (op n) s) x) =
        a n s x := by
  let j : A ⟶ TopCat.toSSet.obj Q :=
    { app := fun n => TypeCat.ofHom fun s => (Q.toSSetObjEquiv n).symm (a n.unop s)
      naturality := by
        intro m n f
        ext s
        change (Q.toSSetObjEquiv n).symm (a n.unop (A.map f s)) =
          (TopCat.toSSet.obj Q).map f ((Q.toSSetObjEquiv m).symm (a m.unop s))
        exact (congrArg (Q.toSSetObjEquiv n).symm (ContinuousMap.ext
          (g := (a m.unop s).comp ⟨stdSimplex.map f.unop, stdSimplex.continuous_map _⟩)
          (fun x => ha f.unop s x))).trans
          (TopCat.toSSetObjEquiv_symm_naturality f.unop (a m.unop s)).symm }
  let g := (sSetTopAdj.homEquiv A Q).symm j
  have h : sSetTopAdj.unit.app A ≫ TopCat.toSSet.map g = j := by
    exact (sSetTopAdj.homEquiv_unit A Q g).symm.trans ((sSetTopAdj.homEquiv A Q).apply_symm_apply j)
  refine ⟨g.hom, fun n s x => ?_⟩
  have eq := congrArg (fun i : A ⟶ TopCat.toSSet.obj Q => i.app (op n) s) h
  have t := congrArg (Q.toSSetObjEquiv (op n)) eq
  change _ = Q.toSSetObjEquiv (op n) ((Q.toSSetObjEquiv (op n)).symm (a n s)) at t
  rw [Equiv.apply_symm_apply] at t
  exact DFunLike.congr_fun t x

lemma realizationCover (A : SSet.{u}) (x : SSet.toTop.obj A) :
    ∃ (n : SimplexCategory) (s : A.obj (op n)) (t : stdSimplex ℝ (Fin (n.len+1))),
      ((SSet.toTop.obj A).toSSetObjEquiv (op n)) ((sSetTopAdj.unit.app A).app (op n) s) t = x := by
  let R := SSet.toTop.obj A
  let p : R → Prop := fun y => ∃ (n : SimplexCategory) (s : A.obj (op n)) (t : stdSimplex ℝ (Fin (n.len+1))),
      (R.toSSetObjEquiv (op n)) ((sSetTopAdj.unit.app A).app (op n) s) t = y
  let : TopologicalSpace (ULift.{u} Prop) := ⊤
  let Q := TopCat.of (ULift.{u} Prop)
  let g : R ⟶ Q := TopCat.ofHom ⟨fun t => ULift.up (p t), continuous_top⟩
  let h : R ⟶ Q := TopCat.ofHom ⟨fun _ => ULift.up True, continuous_top⟩
  have eh : g = h := by
    apply (sSetTopAdj.homEquiv A Q).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    apply NatTrans.ext
    funext m
    ext w
    apply (Q.toSSetObjEquiv m).injective
    apply ContinuousMap.ext
    intro t
    exact congrArg ULift.up (eq_true (show p _ from ⟨m.unop,w,t,rfl⟩))
  exact of_eq_true (congrArg (fun l : R ⟶ Q => (l x).down) eh)

lemma descendAny (A : SSet.{u}) {Y : Type v} [TopologicalSpace Y]
    (a : ∀ n : SimplexCategory, A.obj (op n) → Simplex Y n.len)
    (ha : ∀ {m n : SimplexCategory} (f : m ⟶ n) s x,
      a m (A.map f.op s) x = a n s (stdSimplex.map f x)) :
    ∃ g : C(SSet.toTop.obj A, Y), ∀ n s x,
      g (((SSet.toTop.obj A).toSSetObjEquiv (op n)) ((sSetTopAdj.unit.app A).app (op n) s) x) =
        a n s x := by
  let D := Σ n : SimplexCategory, A.obj (op n) × stdSimplex ℝ (Fin (n.len+1))
  let ev : D → Y := fun v => a v.1 v.2.1 v.2.2
  let P := Shrink.{u} (Set.range ev)
  let e := equivShrink.{u} (Set.range ev)
  let i : P → Y := fun x => (e.symm x).val
  let : TopologicalSpace P := TopologicalSpace.induced i ‹TopologicalSpace Y›
  let c := fun n s x => e (Set.rangeFactorization ev ⟨n,s,x⟩)
  have ei (n s x) : i (c n s x) = a n s x := by simp [i,c,Set.rangeFactorization,ev]
  have ci (n s) : Continuous (c n s) := by
    apply continuous_induced_rng.mpr
    rw [show i ∘ c n s = a n s from funext (ei n s)]
    exact (a n s).continuous
  let b := fun (n : SimplexCategory) (s : A.obj (op n)) =>
    (⟨c n s,ci n s⟩ : Simplex P n.len)
  have hb {m n : SimplexCategory} (f : m ⟶ n) s x :
      b m (A.map f.op s) x = b n s (stdSimplex.map f x) := by
    apply (show Function.Injective i from Subtype.val_injective.comp e.symm.injective)
    exact (ei _ _ _).trans ((ha f s x).trans (ei _ _ _).symm)
  obtain ⟨g,hg⟩ := descendSmall A (TopCat.of P) b hb
  refine ⟨⟨i ∘ g,continuous_induced_dom.comp g.continuous⟩,fun n s x => ?_⟩
  exact (congrArg i (hg n s x)).trans (ei _ _ _)

lemma chooseBack {m n : SimplexCategory} (f : m ⟶ n) (x : stdSimplex ℝ (Fin (m.len+1))) :
    ∃ g : n ⟶ m, (∀ j, x.val (g j) ≠ 0) ∧ ∀ i, x.val i ≠ 0 → f (g (f i)) = f i := by
  classical
  let A := Finset.univ.filter fun i => x.val i ≠ 0
  have hA : A.Nonempty := by
    by_contra h
    have h0 : ∀ i, x.val i = 0 := by
      intro i
      by_contra hn
      exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    have e := x.property.2
    simp [h0] at e
  let s := A.min' hA
  let T := fun j => insert s (A.filter fun i => f i ≤ j)
  have hT (j) : (T j).Nonempty := Finset.insert_nonempty _ _
  let g := fun j => (T j).max' (hT j)
  have hg (j) : g j ∈ T j := Finset.max'_mem _ _
  have gm : Monotone g := by
    intro a b hab
    apply Finset.le_max'
    rcases Finset.mem_insert.mp (hg a) with hh|hh
    · exact Finset.mem_insert.mpr (Or.inl hh)
    · obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hf.trans hab⟩))
  refine ⟨SimplexCategory.Hom.mk ⟨g,gm⟩,fun j => ?_,fun i hi => ?_⟩
  · have h : g j ∈ A := by
      rcases Finset.mem_insert.mp (hg j) with h|h
      · rw [h];exact Finset.min'_mem _ _
      · exact (Finset.mem_filter.mp h).1
    exact (Finset.mem_filter.mp h).2
  · change f (g (f i)) = f i
    have mem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have mono := f.toOrderHom.monotone
    apply le_antisymm
    · rcases Finset.mem_insert.mp (hg (f i)) with h|h
      · rw [h]
        exact mono (Finset.min'_le A i mem)
      · exact (Finset.mem_filter.mp h).2
    · exact mono (Finset.le_max' (T (f i)) _ (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨mem,le_rfl⟩))))

lemma cellNat (A : SSet.{u}) :
    let R := SSet.toTop.obj A
    let j : A ⟶ TopCat.toSSet.obj R := sSetTopAdj.unit.app A
    let a := fun (n : SimplexCategory) s => R.toSSetObjEquiv (op n) (j.app (op n) s)
    ∀ {m n : SimplexCategory} (f : m ⟶ n) s x,
      a m (A.map f.op s) x = a n s (stdSimplex.map f x) := by
  intro R j a m n f s x
  unfold a
  rw [NatTrans.naturality_apply j f.op s]
  exact TopCat.toSSetObjEquiv_naturality_apply _ _ _

lemma mapActive {m n : SimplexCategory} (f : m ⟶ n) (x : stdSimplex ℝ (Fin (m.len+1))) (j)
    (h : (stdSimplex.map f x).val j ≠ 0) : ∃ i, x.val i ≠ 0 ∧ f i = j := by
  by_contra! hn
  apply h
  change (FunOnFinite.linearMap ℝ ℝ f x.val) j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => by
    by_contra he
    exact hn i he (Finset.mem_filter.mp hi).2

lemma mapActive' {m n : SimplexCategory} (f : m ⟶ n) (x : stdSimplex ℝ (Fin (m.len+1))) (i)
    (h : x.val i ≠ 0) : (stdSimplex.map f x).val (f i) ≠ 0 := by
  change (FunOnFinite.linearMap ℝ ℝ f x.val) (f i) ≠ 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact (Finset.sum_pos' (fun j _ => x.property.1 j)
    ⟨i,by simp,lt_of_le_of_ne (x.property.1 i) h.symm⟩).ne'

lemma fixedFace {n : SimplexCategory} (r : n ⟶ n) (x : stdSimplex ℝ (Fin (n.len+1)))
    (h : ∀ i, x.val i ≠ 0 → r i = i) : stdSimplex.map r x = x := by
  apply Subtype.ext
  funext i
  change (FunOnFinite.linearMap ℝ ℝ r x.val) i = x.val i
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  have he (j) : (if r j = i then x.val j else 0) = (if j = i then x.val j else 0) := by
    by_cases hj : x.val j = 0
    · simp [hj]
    rw [h j hj]
  simp_rw [he]
  simp

variable {S : SSet.{0}} {A : SSet.{u}}
    (ι : ∀ n : SimplexCategory, S.obj (op n) → A.obj (op n))
    (inj : ∀ n, Function.Injective (ι n))
    (nat : ∀ {m n : SimplexCategory} (f : m ⟶ n) t, ι m (S.map f.op t) = A.map f.op (ι n t))
    (b : ∀ n : SimplexCategory, S.obj (op n) → Simplex (SSet.toTop.obj S) n.len)
    (hb : ∀ {m n : SimplexCategory} (f : m ⟶ n) s x,
      b m (S.map f.op s) x = b n s (stdSimplex.map f x))

include inj nat hb in
lemma agreeOnFace {m : SimplexCategory} (s t : S.obj (op m)) (x : stdSimplex ℝ (Fin (m.len+1)))
    (h : ∀ r : m ⟶ m, (∀ i, x.val (r i) ≠ 0) → A.map r.op (ι m s) = A.map r.op (ι m t)) :
    b m s x = b m t x := by
  obtain ⟨r,hr,hq⟩ := chooseBack (𝟙 m) x
  have eq : S.map r.op s = S.map r.op t := inj _ (by rw [nat,nat];exact h r hr)
  have hx : stdSimplex.map r x = x := fixedFace r x hq
  exact (congrArg _ hx.symm).trans ((hb r s x).symm.trans
    ((congrArg (fun u => b m u x) eq).trans ((hb r t x).trans (congrArg _ hx))))

include inj nat hb in
lemma hitNat (C : Set (SSet.toTop.obj S)) :
    let P := fun (n : SimplexCategory) (s : A.obj (op n)) (x : stdSimplex ℝ (Fin (n.len+1))) =>
      ∃ (r : n ⟶ n) (t : S.obj (op n)), ι n t = A.map r.op s ∧
        (∀ i, x.val i ≠ 0 → r i = i) ∧ b n t x ∈ C
    ∀ {m n : SimplexCategory} (f : m ⟶ n) s x,
      P m (A.map f.op s) x ↔ P n s (stdSimplex.map f x) := by
  intro P m n f s x
  constructor
  · rintro ⟨r,t,ht,hr,hc⟩
    obtain ⟨g,hg,hf⟩ := chooseBack f x
    refine ⟨g ≫ r ≫ f, S.map g.op t, ?_, ?_, ?_⟩
    · rw [nat,ht]
      simp only [op_comp,CategoryTheory.Functor.map_comp_apply]
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mapActive f x i hi
      change f (r (g (f j))) = f j
      rw [hr _ (hg _),hf _ hj]
    · rw [← hb f]
      have eq : b m (S.map f.op (S.map g.op t)) x = b m t x := by
        apply agreeOnFace ι inj nat b hb
        intro v hv
        have eq' : v ≫ f ≫ g ≫ r ≫ f = v ≫ r ≫ f := by
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext i
          change f (r (g (f (v i)))) = f (r (v i))
          rw [hr _ (hg _),hr _ (hv _),hf _ (hv _)]
        rw [nat,nat,ht]
        simpa only [op_comp,CategoryTheory.Functor.map_comp_apply] using
          congrArg (fun u => A.map u.op s) eq'
      rwa [eq]
  · rintro ⟨r,t,ht,hr,hc⟩
    obtain ⟨g,hg,hf⟩ := chooseBack (𝟙 m) x
    refine ⟨g,S.map g.op (S.map f.op t),?_,hf,?_⟩
    · have e : g ≫ f ≫ r = g ≫ f := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact hr _ (mapActive' f x _ (hg i))
      rw [nat,nat,ht]
      simpa only [op_comp,CategoryTheory.Functor.map_comp_apply] using
        congrArg (fun u => A.map u.op s) e
    · rw [hb, fixedFace g x hf, hb]
      exact hc

include inj nat hb in
lemma closedLift (C : Set (SSet.toTop.obj S)) (hC : IsClosed C) :
    ∃ D : Set (SSet.toTop.obj A), IsClosed D ∧ ∀ n t x,
      ((SSet.toTop.obj A).toSSetObjEquiv (op n)) ((sSetTopAdj.unit.app A).app (op n) (ι n t)) x ∈ D
      ↔ b n t x ∈ C := by
  classical
  let P := fun (n : SimplexCategory) (s : A.obj (op n)) (x : stdSimplex ℝ (Fin (n.len+1))) =>
      ∃ (r : n ⟶ n) (t : S.obj (op n)), ι n t = A.map r.op s ∧
        (∀ i, x.val i ≠ 0 → r i = i) ∧ b n t x ∈ C
  have e (n s) : IsClosed {x | P n s x} := by
    let E := fun (r : n ⟶ n) (t : S.obj (op n)) =>
      {x : stdSimplex ℝ (Fin (n.len+1)) | (∀ i, x.val i ≠ 0 → r i = i) ∧ b n t x ∈ C}
    have he (r t) : IsClosed (E r t) := by
      change IsClosed ({x : stdSimplex ℝ (Fin (n.len+1)) | ∀ i, x.val i ≠ 0 → r i = i} ∩ b n t ⁻¹' C)
      refine IsClosed.inter ?_ (hC.preimage (b _ t).continuous)
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      by_cases h : r i = i
      · simp [h]
      · simp only [h,imp_false,not_not]
        exact isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
    have he' (r : n ⟶ n) :
        IsClosed {x : stdSimplex ℝ (Fin (n.len+1)) | ∃ t, ι n t = A.map r.op s ∧ (∀ i, x.val i ≠ 0 → r i = i) ∧ b n t x ∈ C} := by
      by_cases h : ∃ t, ι n t = A.map r.op s
      · obtain ⟨t,ht⟩ := h
        simp only [← ht, (inj n).eq_iff, exists_eq_left]
        exact he r t
      · simp [not_exists.mp h]
    simp only [P,Set.ofPred_exists]
    exact isClosed_iUnion_of_finite (fun r => by simpa only [Set.ofPred_exists] using he' r)

  let d := fun n s => (⟨fun x => ¬ P n s x,continuous_Prop.mpr (e n s).isOpen_compl⟩ :
    Simplex Prop n.len)
  have hd {m n : SimplexCategory} (f : m ⟶ n) s x :
      d m (A.map f.op s) x = d n s (stdSimplex.map f x) :=
    propext (not_congr (hitNat ι inj nat b hb C f s x))
  obtain ⟨g,hg⟩ := descendAny A d hd
  refine ⟨{z | g z}ᶜ, (continuous_Prop.mp g.continuous).isClosed_compl,fun n t x => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [hg]
  change (¬ ¬ P n (ι n t) x) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨r,t',ht,hr,hc⟩
    have eq := inj n (ht.trans (nat r t).symm)
    rw [eq,hb,fixedFace r x hr] at hc
    exact hc
  · exact fun h => ⟨𝟙 n,t,by simp,fun _ _ => rfl,h⟩

end

section
open CategoryTheory Opposite
universe u
variable {G : Type u} [Group G] {P : Type} [Group P]

lemma eqArrow {x y : SingleObj G} (h : x = y) : (eqToHom h : G) = 1 := by
  subst y
  rfl

lemma extArr {n : ℕ} {s t : ComposableArrows (SingleObj G) n}
    (h : ∀ i j (f : i ⟶ j), (s.map f : G) = t.map f) : s = t := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
  intro i j f
  rw [SingleObj.comp_as_mul,SingleObj.comp_as_mul,eqArrow,one_mul,mul_one]
  exact h i j f

lemma nerveLift (π : P →* G) (hp : Function.Injective π) :
    let S := nerve (SingleObj P)
    let A := nerve (SingleObj G)
    ∃ ι : ∀ n : SimplexCategory, S.obj (op n) → A.obj (op n),
      (∀ n, Function.Injective (ι n)) ∧
      (∀ {m n : SimplexCategory} (f : m ⟶ n) t, ι m (S.map f.op t) = A.map f.op (ι n t)) ∧
      ∀ (n : SimplexCategory) (s : ComposableArrows (SingleObj G) n.len),
       (∀ i j (h : i ⟶ j), (s.map h : G) ∈ Set.range π) → ∃ t, ι n t = s := by
  intro S A
  let F := SingleObj.mapHom P G π
  let ι := fun (n : SimplexCategory) (t : ComposableArrows (SingleObj P) n.len) => t ⋙ F
  refine ⟨ι,?_,fun _ _ => rfl,?_⟩
  · intro n s t e
    apply extArr
    intro i j h
    apply hp
    exact congrArg (fun v : ComposableArrows (SingleObj G) n.len => (v.map h : G)) e

  · intro n s h
    choose a ha using h
    let t : ComposableArrows (SingleObj P) n.len :=
      { obj := fun _ => SingleObj.star P
        map := fun {i j} f => a i j f
        map_id := by
          intro i
          apply hp
          rw [ha]
          change s.map (𝟙 i) = π 1
          rw [CategoryTheory.Functor.map_id, map_one]
          rfl
        map_comp := by
          intro i j k f g
          apply hp
          change π (a i k (f ≫ g)) = π (a j k g * a i j f)
          rw [ha, map_mul,ha,ha,CategoryTheory.Functor.map_comp]
          rfl }
    refine ⟨t,?_⟩
    exact extArr (fun i j f => ha i j f)

lemma smallGroup {D : Type} (a : D → G) :
    ∃ (P : Type) (_ : Group P) (π : P →* G),
      Function.Injective π ∧ ∀ i, a i ∈ Set.range π := by
  let f := FreeGroup.lift a
  let H := f.range
  let s : Small.{0} H := small_of_surjective f.rangeRestrict_surjective
  let E := (equivShrink.{0} H).symm
  let : Group (Shrink.{0} H) := E.group
  let π : Shrink.{0} H →* G := H.subtype.comp E.mulEquiv.toMonoidHom
  refine ⟨_,inferInstance,π,Subtype.val_injective.comp E.injective,fun i => ?_⟩
  refine ⟨E.symm (f.rangeRestrict (FreeGroup.of i)), ?_⟩
  change (E (E.symm _)).val = _
  rw [Equiv.apply_symm_apply]
  exact FreeGroup.lift_apply_of

-- The labels of one simplex per point suffice. The size bound uses only
-- the universe of X. The controlled support argument is inspired by
-- @KOTATOYADA, board 3405777.
set_option maxHeartbeats 950000 in
lemma smallFactor {X : Type} [TopologicalSpace X] (f : C(X,BG G)) :
    ∃ (P : Type) (_ : Group P) (g : C(X,BG P)) (p : C(BG P,BG G)), p.comp g = f := by
  let A := nerve (SingleObj G)
  let R := SSet.toTop.obj A
  let a := fun (n : SimplexCategory) s =>
    R.toSSetObjEquiv (op n) ((sSetTopAdj.unit.app A).app (op n) s)
  choose n s t ht using fun x : X => realizationCover A (f x)
  let sx : ∀ x, ComposableArrows (SingleObj G) (n x).len := s
  let D := Σ x : X, Σ i j : Fin ((n x).len + 1), (i ⟶ j)
  let label : D → G := fun v => (sx v.1).map v.2.2.2
  obtain ⟨P,pP,π,hπ,h⟩ := smallGroup label
  let S := nerve (SingleObj P)
  let b := fun (n : SimplexCategory) s =>
    (BG P).toSSetObjEquiv (op n) ((sSetTopAdj.unit.app S).app (op n) s)
  obtain ⟨ι,hi,hn,lift⟩ := nerveLift π hπ
  choose c hc using fun x => lift (n x) (sx x) (fun i j w => h ⟨x,i,j,w⟩)
  let g := fun x => b (n x) (c x) (t x)
  have cg : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro C hC
    obtain ⟨Z,hZ,hz⟩ := closedLift ι hi hn b (cellNat S) C hC
    have H : g ⁻¹' C = f ⁻¹' Z := by
      ext x
      have e := hz (n x) (c x) (t x)
      rw [hc x] at e
      change a (n x) (s x) (t x) ∈ Z ↔ g x ∈ C at e
      rw [show a (n x) (s x) (t x) = f x from ht x] at e
      exact e.symm
    exact H.symm ▸ hZ.preimage f.continuous
  let L : ∀ n : SimplexCategory, S.obj (op n) → Simplex (BG G) n.len :=
    fun n t => a n (ι n t)
  have Lnat {m n : SimplexCategory} (r : m ⟶ n) v x :
      L m (S.map r.op v) x = L n v (stdSimplex.map r x) := by
    unfold L
    rw [hn]
    exact cellNat A r _ _
  obtain ⟨p,hp⟩ := descendAny S L Lnat
  refine ⟨P,pP,⟨g,cg⟩,p,ContinuousMap.ext fun x => ?_⟩
  have e := hp (n x) (c x) (t x)
  unfold L at e
  rw [hc] at e
  exact e.trans (ht x)

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_novikov_conjecture.main := by
  intro edge thom primitive k d M N _ _ _ _ _ _ _ _ _ _ _ _ z w mz nw h t G _ f x hx a b ha hb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact vanishingLeft z w h.toFun t a b ha hb _ (closedPull f hx)
  cases d with
  | zero => exact weightZero z w mz nw h t G f x hx a b ha hb
  | succ q =>
    obtain ⟨P,gP,j,p,heq⟩ := smallFactor f
    rw [← heq]
    let y := pull p x
    have hy : IsCocycle y := closedPull p hx
    obtain ⟨v,hv,he,hs⟩ : ∃ v : Cochain (BG P) (q+1), IsCocycle v ∧
        (∀ s t : Simplex (BG P) (q+1),
          (∀ i : Fin 2 → Fin (q+2), restrict i s = restrict i t) → v s = v t) ∧
        ∀ c : Chain (BG P) (q+1), IsCycle c → pair y c = pair v c := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact ⟨y,hy,edgeOne y,fun _ _ => rfl⟩
      exact edge P q hq y hy
    change pair (cup a (pull j y)) z = pair (cup b (pull (j.comp h.toFun) y)) w
    rw [capEvaluate ha.1 z mz.1 j y v hs, capEvaluate hb.1 w nw.1 (j.comp h.toFun) y v hs]
    let u := pull j v
    have hu : IsCocycle u := closedPull j hv
    have eu : ∀ s t : Simplex M (q+1),
        (∀ i : Fin 2 → Fin (q+2), restrict i s = restrict i t) → u s = u t := by
      intro s t e
      exact he _ _ fun i => congrArg (fun w => j.comp w) (e i)
    by_cases hn : ∃ c, IsCycle c ∧ pair u c ≠ 0
    · exact onCuts thom primitive k (q+1) hk (by omega) M N z w mz nw h t u hu eu hn a b ha hb
    push Not at hn
    have eq (c : Chain M (q+1)) (hc : IsCycle c) : pair u c = pair 0 c := by
      rw [hn c hc]
      simp [pair]
    have e1 := capEvaluate ha.1 z mz.1 (ContinuousMap.id M) u 0 eq
    have e2 := capEvaluate hb.1 w nw.1 h.toFun u 0 eq
    refine e1.trans (Eq.trans ?_ e2.symm)
    have zn {X : Type} [TopologicalSpace X] (c : Chain X (Four k+(q+1))) (a : Cochain X (Four k))
        (p : C(X,M)) : pair (cup a (pull p (0 : Cochain M (q+1)))) c = 0 := by
      have e : cup a (pull p (0 : Cochain M (q+1))) = 0 := by funext s; simp [cup,pull]
      simp [e,pair]
    rw [zn,zn]

end OMA.R_wp_novikov_conjecture_R1
