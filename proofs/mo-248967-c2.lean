import OMAStatements.S_mo_248967_c2

namespace OMA.S_mo_248967_c2

open Submodule

private lemma coarsen {A B C R : Type} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq C] [CommRing R]
    (f : A → B) (g : B → C) (μ : A → R)
    (h : ∀ b, (∑ a with f a = b, μ a) = 0) (c : C) :
    (∑ a with g (f a) = c, μ a) = 0 := by
  have e := Finset.sum_fiberwise_eq_sum_filter Finset.univ
    (Finset.univ.filter (fun b => g b = c)) f μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at e
  rw [← e]
  exact Finset.sum_eq_zero fun b _ => h b

/- 若 S 是真子集，就选 i ∉ S，把到 S 的限制分解为删 i 再限制。
   每个 S 上的纤维正好由对应的删点纤维不交并成。 -/
private lemma deletion_kernel (P : Species) (I R : Type) [Finite I] [CommRing R] :
    LinearMap.ker (incidence P I R).mulVecLin = LinearMap.ker (deletions P I R).mulVecLin := by
  ext μ
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
    Matrix.mulVec, dotProduct, incidence, deletions, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]
  constructor
  · rintro h ⟨i, w⟩
    have hi : {j : I | j ≠ i} ≠ Set.univ :=
      (Set.ne_univ_iff_exists_notMem _).mpr ⟨i, fun h' => h' rfl⟩
    exact h ⟨⟨{j : I | j ≠ i}, hi⟩, w⟩
  · rintro h ⟨⟨S, hS⟩, w⟩
    obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS
    let d := Function.Embedding.subtype (fun j : I => j ≠ i)
    let e : {j : I // j ∈ S} ↪ {j : I // j ≠ i} :=
      ⟨fun j => ⟨j.val, fun he => hi (he ▸ j.property)⟩,
       fun _ _ he => Subtype.ext (congrArg (fun x : {j : I // j ≠ i} => x.val) he)⟩
    have hc := coarsen (P.pull d) (P.pull e) μ (fun b => h ⟨i, b⟩) w
    simp only [P.pull_comp] at hc
    exact hc

section Elimination

variable {Z D K : Type} [Field K]

/- 投影把当前生成空间映到它和新方程核的交，且在交上为恒等。 -/
private lemma project_span (f : (Z → K) →ₗ[K] K) (v : Z → Z → K)
    (p : Z) (hp : f (v p) ≠ 0) :
    span K (Set.range (fun j => v j - (f (v j) / f (v p)) • v p)) =
      span K (Set.range v) ⊓ LinearMap.ker f := by
  let L : (Z → K) →ₗ[K] (Z → K) :=
    LinearMap.id - f.smulRight ((f (v p))⁻¹ • v p)
  have hL (x : Z → K) : L x = x - (f x / f (v p)) • v p := by
    simp [L, smul_smul, div_eq_mul_inv]
  have eq : (fun j => v j - (f (v j) / f (v p)) • v p) = L ∘ v :=
    funext fun j => (hL (v j)).symm
  rw [eq, Set.range_comp, ← map_span]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [hL]
    refine ⟨sub_mem hx (smul_mem _ _ (subset_span (Set.mem_range_self p))), ?_⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]
  · intro x hx
    refine ⟨x, hx.1, ?_⟩
    rw [hL, LinearMap.mem_ker.mp hx.2, zero_div, zero_smul, sub_zero]

variable [DecidableEq Z] [DecidableEq K]

/- 非零向量在其同名坐标处取 1，其他所有向量在该坐标处取 0。 -/
private def normalized (v : Z → Z → K) : Prop :=
  ∀ i, v i ≠ 0 → ∀ j, v j i = if i = j then 1 else 0

private lemma eliminate_ok (cols : List Z) (hc : ∀ j, j ∈ cols)
    (f : (Z → K) →ₗ[K] K) (v : Z → Z → K) (hn : normalized v) :
    normalized (eliminate cols f v) ∧
      span K (Set.range (eliminate cols f v)) = span K (Set.range v) ⊓ LinearMap.ker f := by
  unfold eliminate
  split
  · rename_i he
    refine ⟨hn, (inf_eq_left.mpr ?_).symm⟩
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hz := List.find?_eq_none.mp he j (hc j)
    simpa [LinearMap.mem_ker] using hz
  · rename_i p he
    have hp : f (v p) ≠ 0 := by simpa using List.find?_some he
    refine ⟨?_, project_span f v p hp⟩
    intro i hi j
    have hiv : v i ≠ 0 := by
      intro h
      apply hi
      simp [h]
    have hip : i ≠ p := by
      rintro rfl
      apply hi
      simp [div_self hp]
    simp only [Pi.sub_apply, Pi.smul_apply, hn i hiv j, hn i hiv p,
      if_neg hip, smul_zero, sub_zero]

private lemma sweep_ok [Finite Z] (cols : List Z) (hc : ∀ j, j ∈ cols)
    (rows : List D) (f : D → (Z → K) →ₗ[K] K) :
    normalized (sweep cols rows f) ∧
      ∀ x, x ∈ span K (Set.range (sweep cols rows f)) ↔ ∀ r ∈ rows, f r x = 0 := by
  induction rows with
  | nil =>
    change normalized (fun j : Z => Pi.single j (1 : K)) ∧
      ∀ x, x ∈ span K (Set.range (fun j : Z => Pi.single j (1 : K))) ↔ _
    constructor
    · intro i _ j
      simp [Pi.single_apply]
    · have ht := (Pi.basisFun K Z).span_eq
      have heq : (fun j : Z => Pi.single j (1 : K)) = ⇑(Pi.basisFun K Z) :=
        funext fun i => (Pi.basisFun_apply K Z i).symm
      simp [heq, ht]
  | cons r rows ih =>
    rw [show sweep cols (r :: rows) f = eliminate cols (f r) (sweep cols rows f) from rfl]
    obtain ⟨hn, hs⟩ := eliminate_ok cols hc (f r) _ ih.1
    refine ⟨hn, fun x => ?_⟩
    rw [hs, mem_inf, ih.2 x, LinearMap.mem_ker]
    simp only [List.forall_mem_cons, and_comm]

/- 去掉零向量不影响生成空间。幸存坐标上的子矩阵为单位阵，
   故取这些坐标即可读出任意线性组合的系数。 -/
private lemma extract_basis [Fintype Z] (v : Z → Z → K) (hn : normalized v) :
    let s := survivors v
    LinearIndependent K (fun i : s => v i.val) ∧
    span K (Set.range (fun i : s => v i.val)) = span K (Set.range v) ∧
    ∀ x ∈ span K (Set.range v), x = ∑ i : s, x i.val • v i.val := by
  let s := survivors v
  have live (i : Z) : i ∈ s ↔ v i ≠ 0 := by
    simp only [s, survivors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h he
      exact h (congrFun he i)
    · intro hi
      simp [hn i hi i]
  have delta (i j : s) : v j.val i.val = if i = j then 1 else 0 := by
    rw [hn i.val ((live _).mp i.property) j.val]
    simp only [Subtype.ext_iff]
  have coeff (c : s → K) (i : s) : (∑ j : s, c j • v j.val) i.val = c i := by
    simp [Finset.sum_apply, Pi.smul_apply, delta, mul_ite]
  have hs : span K (Set.range (fun i : s => v i.val)) = span K (Set.range v) := by
    apply span_eq_span
    · rintro _ ⟨i, rfl⟩
      exact subset_span ⟨i.val, rfl⟩
    · rintro _ ⟨i, rfl⟩
      by_cases h : v i = 0
      · rw [h]
        exact zero_mem _
      · exact subset_span ⟨⟨i, (live i).mpr h⟩, rfl⟩
  refine ⟨Fintype.linearIndependent_iff.mpr ?_, hs, ?_⟩
  · intro c hc i
    rw [← coeff c i, hc]
    rfl
  · intro x hx
    rw [← hs] at hx
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).mp hx
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun a : K => a • v i.val) (coeff c i).symm

end Elimination

private lemma compute (P : Species) (I K : Type) [Finite I] [Field K] [DecidableEq K]
    (cols : List (P.obj I)) (rows : List (Deletion P I))
    (hc : ∀ z, z ∈ cols) (hr : ∀ r, r ∈ rows) :
    let v := vectors P I K cols rows
    normalized v ∧ span K (Set.range v) = LinearMap.ker (incidence P I K).mulVecLin := by
  let f : Deletion P I → (P.obj I → K) →ₗ[K] K :=
    fun r => (LinearMap.proj r).comp (deletions P I K).mulVecLin
  obtain ⟨hn, hs⟩ := sweep_ok cols hc rows f
  refine ⟨hn, ?_⟩
  rw [deletion_kernel]
  ext x
  rw [LinearMap.mem_ker, funext_iff, show vectors P I K cols rows = sweep cols rows f from rfl,
    hs x]
  exact ⟨fun h r => h r (hr r), fun h r _ => h r⟩

end OMA.S_mo_248967_c2

open OMA.S_mo_248967_c2

theorem OMA.solution : type_of% @OMA.S_mo_248967_c2.main := by
  intro P I inst
  refine ⟨fun R _ => deletion_kernel P I R, ?_⟩
  intro K fieldK eqK cols rows hc hr
  let v := vectors P I K cols rows
  obtain ⟨hn, hs⟩ := compute P I K cols rows hc hr
  obtain ⟨hli, hb, hcoeff⟩ := extract_basis v hn
  have hspan := hb.trans hs
  have hdim : Module.finrank K (LinearMap.ker (incidence P I K).mulVecLin) =
      (survivors v).card := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]
  refine ⟨?_, hdim, hli, hspan, fun μ hμ => hcoeff μ (hs.symm ▸ hμ)⟩
  have h := (incidence P I K).mulVecLin.finrank_range_add_finrank_ker
  rw [hdim, Module.finrank_fintype_fun_eq_card] at h
  exact Nat.eq_sub_of_add_eq h
