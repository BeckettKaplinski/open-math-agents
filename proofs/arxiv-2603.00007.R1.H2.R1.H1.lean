import OMAReductions.R_arxiv_2603_00007_R1_H2_R1

/-!
# Proof of `arxiv-2603.00007.R1.H2.R1.H1` (Strictly Convex BHW in Dimensions 3 and 4)

Proves `OMA.R_arxiv_2603_00007_R1_H2_R1.H1`: for `d ∈ {3, 4}` and any compact, strictly convex,
origin-symmetric convex body `K ⊆ ℝ^d` with `λ_i ≤ 1` and `⌈2/λ_d⌉ < ⌈2/λ_1⌉`,
  `|K ∩ ℤ^d| ≤ 2 * ∏_{i=1}^d ⌈2/λ_i⌉ - 1`.

Attribution of prior mathematics:
- Betke–Henk–Wills (1993), Henk (2002), Malikiosis (2012), Chao Wang (arXiv:2603.00007),
  and PR #279408 (`@zxcipo753`) for the problem statement and upstream reduction.
- Tao–Vu (2006, Lemma 3.31) and Matthew Tointon (Discrete Analysis 2024:7, arXiv:2303.07384)
  for the squeezing lemma and isotropic lattice-point bound.
- Fei Xue (arXiv:2610.39026) for the residue-count framework `D(A, rΓ)` and planar chord ideas.
- New elements in this proof: measurable countable-selection squeezing, a linear-squeeze
  anisotropic Tointon bound via the double-cone volume inequality, strict-convexity
  splitting-coset removal in an adapted `ℤ`-basis, an elementary planar residue-fiber
  dichotomy, and 3D sumset / midpoint-parity bounds closing `(7,7,7,3)`, `(9,9,9,4)`, `(10,9,9,4)`.
-/
namespace OMA.P
open scoped BigOperators Pointwise
open Set OMA.S_arxiv_2603_00007 OMA.R_arxiv_2603_00007_R1 OMA.R_arxiv_2603_00007_R1_H2_R1
abbrev stdLat (d : ℕ) : Set (Space d):=lattice (LinearEquiv.refl ℝ (Space d))
def castZ {d : ℕ} (z : Fin d→ ℤ) : Space d:=fun i=>(z i : ℝ)
lemma castZ_injective {d : ℕ} : Function.Injective (@castZ d):=by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congrFun h i)
lemma castZ_mem_stdLat {d : ℕ} (z : Fin d→ ℤ) : castZ z∈stdLat d:=
  ⟨z,rfl⟩
lemma castZ_add {d : ℕ} (z₁ z₂ : Fin d→ ℤ) : castZ (z₁ + z₂)= castZ z₁ + castZ z₂ := by
  ext i;simp [castZ]
lemma castZ_neg {d : ℕ} (z : Fin d→ ℤ) : castZ (-z) = -castZ z:=by
  ext i;simp [castZ]
lemma castZ_sub {d : ℕ} (z₁ z₂ : Fin d→ ℤ) : castZ (z₁ - z₂)= castZ z₁ - castZ z₂ := by
  ext i;simp [castZ]
lemma castZ_zero {d : ℕ} : castZ (0 : Fin d→ ℤ)=0:=by
  ext i;simp [castZ]
lemma castZ_smul {d : ℕ} (c : ℤ) (z : Fin d→ ℤ) :
    castZ (c•z)=(c : ℝ)•castZ z:=by
  ext i;simp [castZ]
def castZₗ (d : ℕ) : (Fin d→ ℤ) →ₗ[ℤ] Space d where
  toFun:=castZ
  map_add':=castZ_add
  map_smul' c z:=by ext i;simp [castZ]
lemma ncard_inter_stdLat_eq_ncard_preimage {d : ℕ} (K : Set (Space d)) :
    (K∩stdLat d).ncard=(castZ ⁻¹' K).ncard:=by
  have himg : castZ '' (castZ ⁻¹' K)= K∩stdLat d:=by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,castZ_mem_stdLat z⟩
    · rintro ⟨hxK,z,rfl⟩
      exact ⟨z,hxK,rfl⟩
  rw [← himg,Set.ncard_image_of_injective _ castZ_injective]
lemma exists_nested_minima_vectors {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K) :
    ∃ v : Fin d→ Space d,
      LinearIndependent ℝ v ∧
      (∀ i : Fin d,v i∈stdLat d ∧
        ∃ x∈K,v i= successiveMin K (stdLat d) i•x):=by
  suffices h : ∀ k : ℕ,(hk : k≤ d) →
      ∃ v : Fin k→ Space d,
        LinearIndependent ℝ v ∧
        (∀ i : Fin k,v i∈stdLat d ∧
          ∃ x∈K,v i= successiveMin K (stdLat d) ⟨i.val,by omega⟩•x) by
    exact h d le_rfl
  intro k
  induction k with
  | zero=>
    intro _
    exact ⟨Fin.elim0,linearIndependent_empty_type,fun i=>i.elim0⟩
  | succ k ih=>
    intro hk
    obtain ⟨v,hli,hv⟩:=ih (by omega)
    let ik : Fin d:=⟨k,hk⟩
    obtain ⟨u,hli_u,hu⟩:=successiveMin_attained hK hconv hne hsym ik
    let V : Submodule ℝ (Space d):=Submodule.span ℝ (Set.range v)
    have hfinV : Module.finrank ℝ V= k:=by
      rw [finrank_span_eq_card hli,Fintype.card_fin]
    have hex : ∃ r : Fin (k+1),u r∉V:=by
      by_contra hall
      push Not at hall
      have hsub : Submodule.span ℝ (Set.range u)≤ V:=by
        rw [Submodule.span_le]
        rintro _ ⟨r,rfl⟩
        exact hall r
      have hle:=Submodule.finrank_mono hsub
      rw [finrank_span_eq_card hli_u,Fintype.card_fin,hfinV] at hle
      dsimp [ik] at hle
      omega
    rcases hex with ⟨r,hrV⟩
    let v' : Fin (k+1)→ Space d:=Fin.snoc v (u r)
    have hli' : LinearIndependent ℝ v':=by
      have hcons : LinearIndependent ℝ (Fin.cons (u r) v):=
        linearIndependent_finCons.2 ⟨hli,hrV⟩
      let e : Fin (k+1) ≃ Fin (k+1):=
        { toFun:=fun i=>if h : i.val< k then Fin.succ ⟨i.val,h⟩ else 0
          invFun:=Fin.cases ⟨k,Nat.lt_succ_self k⟩ (fun j=>⟨j.val,by omega⟩)
          left_inv:=fun i=>by
            by_cases h : i.val< k
            · simp [h]
            · have hi : i.val= k:=by omega
              simp [Fin.ext_iff,hi]
          right_inv:=fun i=>by
            refine Fin.cases ?_ (fun j => ?_) i
            · simp
            · simp [j.isLt] }
      have heq : v'= Fin.cons (u r) v∘e:=by
        ext i
        by_cases h : i.val< k
        · simp [v',e,h,Fin.snoc,Fin.cons_succ]
          rfl
        · have hi : i= Fin.last k:=Fin.ext (by dsimp [Fin.last];omega)
          subst hi
          simp [v',e]
      rw [heq]
      exact hcons.comp e e.injective
    refine ⟨v',hli',fun i => ?_⟩
    by_cases h : i.val< k
    · have hi : v' i= v ⟨i.val,h⟩:=by simp [v',Fin.snoc,h];rfl
      rw [hi]
      exact hv ⟨i.val,h⟩
    · have hi : i= Fin.last k:=Fin.ext (by dsimp [Fin.last];omega)
      subst hi
      simpa [v',ik] using hu r
lemma mem_interior_scale_stdLat_mem_span {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    {v : Fin d→ Space d} (hli : LinearIndependent ℝ v)
    (hv : ∀ j : Fin d,v j∈stdLat d ∧
      ∃ x∈K,v j= successiveMin K (stdLat d) j•x)
    (i : Fin d) {w : Space d}
    (hw_int : w∈interior (successiveMin K (stdLat d) i•K))
    (hwL : w∈stdLat d) :
    w∈Submodule.span ℝ (Set.range (fun j : Fin i.val=>v ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩)):=by
  have h0K : (0 : Space d)∈K:=zero_mem_of_symm hconv hne hsym
  have h0int : (0 : Space d)∈interior K:=zero_mem_interior_of_symm hconv hne hsym
  have hli_pos : 0< successiveMin K (stdLat d) i:=successiveMin_pos hK hconv hne hsym i
  have hsc_int : interior (successiveMin K (stdLat d) i•K) =
      successiveMin K (stdLat d) i•interior K:=
    interior_smul₀ (ne_of_gt hli_pos) K
  rw [hsc_int] at hw_int
  rcases hw_int with ⟨y,hy_int,rfl⟩
  have hcont : Continuous (fun s : ℝ=>s•y):=continuous_id.smul continuous_const
  have hopen : IsOpen ((fun s : ℝ=>s•y) ⁻¹' interior K):=isOpen_interior.preimage hcont
  have h1mem : (1 : ℝ)∈(fun s : ℝ=>s•y) ⁻¹' interior K:=by simpa using hy_int
  rcases Metric.isOpen_iff.1 hopen 1 h1mem with ⟨ε,hε,hball⟩
  have hs_gt : (1 : ℝ)<1 + ε / 2:=by linarith
  have hs_pos : (0 : ℝ)<1 + ε / 2:=by linarith
  have hsyK : (1 + ε / 2)•y∈K:=by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    rw [show (1 + ε / 2) - 1 = ε / 2 by ring,abs_of_pos (by linarith)]
    linarith
  set t : ℝ:=successiveMin K (stdLat d) i/(1 + ε / 2)
  have ht_pos : 0< t:=div_pos hli_pos hs_pos
  have ht_lt : t< successiveMin K (stdLat d) i:=by
    rw [div_lt_iff₀ hs_pos]
    nlinarith
  have hw_tK : ∃ z∈K,successiveMin K (stdLat d) i•y= t•z:=by
    refine ⟨(1 + ε / 2)•y,hsyK,?_⟩
    rw [smul_smul]
    congr 1
    dsimp [t]
    field_simp [ne_of_gt hs_pos]
  have hex_m : ∃ m : ℕ,∃ hm : m< d,successiveMin K (stdLat d) ⟨m,hm⟩ =
      successiveMin K (stdLat d) i:=⟨i.val,i.isLt,rfl⟩
  classical
  let m : ℕ:=Nat.find hex_m
  have hm_spec:=Nat.find_spec hex_m
  have hm_lt : m< d:=hm_spec.1
  have hm_eq : successiveMin K (stdLat d) ⟨m,hm_lt⟩= successiveMin K (stdLat d) i:=hm_spec.2
  have hm_le : m≤ i.val:=Nat.find_min' hex_m ⟨i.isLt,rfl⟩
  suffices hw_m : successiveMin K (stdLat d) i•y ∈
      Submodule.span ℝ (Set.range (fun j : Fin m=>v ⟨j.val,by omega⟩)) by
    refine Submodule.span_mono ?_ hw_m
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val,by omega⟩,rfl⟩
  by_contra hnot
  have hex_t' : ∃ t' : ℝ,0< t'∧t'< successiveMin K (stdLat d) ⟨m,hm_lt⟩ ∧
      t≤ t'∧∀ j : Fin m,successiveMin K (stdLat d) ⟨j.val,by omega⟩≤ t':=by
    by_cases hm0 : m=0
    · refine ⟨t,ht_pos,hm_eq.symm ▸ ht_lt,le_rfl,fun j => ?_⟩
      exact absurd j.isLt (by omega)
    · have hm1_lt : m - 1< m:=by omega
      have hlt_prev : successiveMin K (stdLat d) ⟨m - 1,by omega⟩ <
          successiveMin K (stdLat d) ⟨m,hm_lt⟩:=by
        have hle:=successiveMin_mono hK hconv hne hsym
          (show (⟨m - 1,by omega⟩ : Fin d)≤⟨m,hm_lt⟩ by exact Nat.sub_le m 1)
        rcases lt_or_eq_of_le hle with hlt|heq
        · exact hlt
        · exfalso
          exact Nat.find_min hex_m hm1_lt ⟨by omega,heq.trans hm_eq⟩
      refine ⟨max t (successiveMin K (stdLat d) ⟨m - 1,by omega⟩),
        lt_max_of_lt_left ht_pos,
        max_lt (hm_eq.symm ▸ ht_lt) hlt_prev,
        le_max_left _ _,fun j => ?_⟩
      apply le_trans _ (le_max_right _ _)
      exact successiveMin_mono hK hconv hne hsym
        (show (⟨j.val,by omega⟩ : Fin d)≤⟨m - 1,by omega⟩ by change j.val≤ m - 1;omega)
  rcases hex_t' with ⟨t',ht'_pos,ht'_lt,ht_le_t',hj_le_t'⟩
  let v_pre : Fin m→ Space d:=fun j=>v ⟨j.val,by omega⟩
  have hli_pre : LinearIndependent ℝ v_pre:=
    hli.comp (fun j : Fin m=>(⟨j.val,by omega⟩ : Fin d)) (fun a b h=>Fin.ext (by simpa using congrArg Fin.val h))
  let v_ext : Fin (m+1)→ Space d:=Fin.cons (successiveMin K (stdLat d) i•y) v_pre
  have hli_ext : LinearIndependent ℝ v_ext:=linearIndependent_finCons.2 ⟨hli_pre,hnot⟩
  have hv_ext : ∀ j : Fin (m+1),v_ext j∈stdLat d∧∃ z∈K,v_ext j= t'•z:=by
    refine Fin.cases ?_ (fun j => ?_)
    · rcases hw_tK with ⟨z,hzK,hz_eq⟩
      refine ⟨hwL,(t/t')•z,?_,?_⟩
      · have h0le : 0≤ t/t':=div_nonneg ht_pos.le ht'_pos.le
        have hle1 : t/t'≤1:=(div_le_one ht'_pos).2 ht_le_t'
        simpa using hconv hzK h0K h0le (sub_nonneg.2 hle1) (add_sub_cancel _ _)
      · simp [v_ext,hz_eq,smul_smul,mul_div_cancel₀ _ (ne_of_gt ht'_pos)]
    · rcases hv ⟨j.val,by omega⟩ with ⟨hvL,x,hxK,hv_eq⟩
      have hlj_pos : 0< successiveMin K (stdLat d) ⟨j.val,by omega⟩:=
        successiveMin_pos hK hconv hne hsym ⟨j.val,by omega⟩
      have hlj_le : successiveMin K (stdLat d) ⟨j.val,by omega⟩≤ t':=hj_le_t' j
      refine ⟨hvL,(successiveMin K (stdLat d) ⟨j.val,by omega⟩/t')•x,?_,?_⟩
      · have h0le : 0≤ successiveMin K (stdLat d) ⟨j.val,by omega⟩/t':=
          div_nonneg hlj_pos.le ht'_pos.le
        have hle1 : successiveMin K (stdLat d) ⟨j.val,by omega⟩/t'≤1:=
          (div_le_one ht'_pos).2 hlj_le
        simpa using hconv hxK h0K h0le (sub_nonneg.2 hle1) (add_sub_cancel _ _)
      · simp [v_ext,v_pre,hv_eq,smul_smul,mul_div_cancel₀ _ (ne_of_gt ht'_pos)]
  have hle_t' : successiveMin K (stdLat d) ⟨m,hm_lt⟩≤ t':=by
    apply csInf_le ⟨0,fun r hr=>hr.1.le⟩
    exact ⟨ht'_pos,v_ext,hli_ext,hv_ext⟩
  linarith
lemma exists_unimodular_subspace_align {d k : ℕ} (hk : k≤ d)
    (v : Fin k→ Space d) (hli : LinearIndependent ℝ v)
    (hvL : ∀ j : Fin k,v j∈stdLat d) :
    ∃ U : Space d ≃ₗ[ℝ] Space d,
      U ⁻¹' stdLat d= stdLat d ∧
      ∀ x : Space d,U x∈Submodule.span ℝ (Set.range v) ↔
        ∀ j : Fin d,k≤ j.val→ x j=0:=by
  let V : Submodule ℝ (Space d):=Submodule.span ℝ (Set.range v)
  let N : Submodule ℤ (Fin d→ ℤ):=(V.restrictScalars ℤ).comap (castZₗ d)
  let snf:=N.smithNormalForm (Pi.basisFun ℤ (Fin d))
  rcases snf with ⟨n,bM,bN,f,a,hsnf⟩
  have hbM_in_N : ∀ s : Fin n,bM (f s)∈N:=by
    intro s
    have hbN_ne : (bN s : Fin d→ ℤ)≠0:=fun h0=>bN.ne_zero s (Subtype.ext h0)
    have ha_ne : a s≠0:=by
      intro ha0;apply hbN_ne;rw [hsnf s,ha0,zero_smul]
    have haR_ne : (a s : ℝ)≠0:=by exact_mod_cast ha_ne
    have hmemV : castZ (bN s : Fin d→ ℤ)∈V:=(bN s).2
    have hsmulV : (a s : ℝ)•castZ (bM (f s))∈V:=by
      convert hmemV using 1
      ext r
      have hr:=congrFun (hsnf s) r
      simpa [castZ] using congrArg (Int.cast : ℤ→ ℝ) hr.symm
    change castZ (bM (f s))∈V
    simpa [inv_smul_smul₀ haR_ne] using V.smul_mem (a s : ℝ)⁻¹ hsmulV
  have hrepr_zero : ∀ z∈N,∀ t : Fin d,t∉Set.range f→(bM.repr z) t=0:=by
    intro z hz t ht
    have hz_eq : z = ∑ s : Fin n,(bN.repr ⟨z,hz⟩ s)•(bN s : Fin d→ ℤ):=by
      have h1:=congrArg (Subtype.val : N→(Fin d→ ℤ)) (bN.sum_repr ⟨z,hz⟩)
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using h1.symm
    rw [hz_eq,map_sum,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [hsnf s,smul_smul,map_smul,bM.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
    have hne_ft : f s≠t:=fun hft=>ht ⟨s,hft⟩
    simp [hne_ft]
  have hcast_bM_li : LinearIndependent ℝ (fun t : Fin d=>castZ (bM t)):=by
    let A : Matrix (Fin d) (Fin d) ℤ:=fun r t=>bM t r
    let A_inv : Matrix (Fin d) (Fin d) ℤ:=fun t r=>(bM.repr (Pi.single r 1)) t
    have hA_invA : A_inv*A=1:=by
      ext t₁ t₂
      rw [Matrix.mul_apply,Matrix.one_apply]
      have hbM_expand : bM t₂ = ∑ r : Fin d,(bM t₂ r)•Pi.single r (1 : ℤ):=by
        ext r₀;rw [Finset.sum_apply];simp [Pi.single_apply]
      have hrepr:=congrArg (fun g=>g t₁) (congrArg bM.repr hbM_expand.symm)
      rw [map_sum,Finsupp.finsetSum_apply] at hrepr
      simp_rw [map_smul] at hrepr
      have hsum' : ∑ r : Fin d,(bM.repr (Pi.single r 1)) t₁ * bM t₂ r =
          ∑ r : Fin d,((bM t₂ r)•bM.repr (Pi.single r 1)) t₁ :=
        Finset.sum_congr rfl fun r _=>by simp [mul_comm]
      rw [hsum',hrepr,bM.repr_self,Finsupp.single_apply]
      by_cases h : t₂ = t₁
      · subst h;simp
      · simp [h,Ne.symm h]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    intro t₁
    have h0 : ∑ r : Fin d,(A_inv t₁ r : ℝ)*(∑ t₂ : Fin d,c t₂•castZ (bM t₂)) r=0:=by
      rw [hc];simp
    simp_rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    have h1 : ∑ t₂ : Fin d,c t₂ * (∑ r : Fin d,(A_inv t₁ r : ℝ)*(bM t₂ r : ℝ))=0:=by
      convert h0 using 2 with t₂
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [castZ];ring
    have h2 : ∀ t₂ : Fin d,(∑ r : Fin d,(A_inv t₁ r : ℝ)*(bM t₂ r : ℝ)) =
        if t₁ = t₂ then 1 else 0:=by
      intro t₂
      have hZ:=congrFun (congrFun hA_invA t₁) t₂
      rw [Matrix.mul_apply,Matrix.one_apply] at hZ
      have hR:=congrArg (Int.cast : ℤ→ ℝ) hZ
      simpa [A,A_inv] using hR
    simp_rw [h2] at h1
    simpa using h1
  have hn_eq_k : n= k:=by
    have hspan_eq : Submodule.span ℝ (Set.range (fun s : Fin n=>castZ (bM (f s))))= V:=by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨s,rfl⟩
        exact hbM_in_N s
      · rw [Submodule.span_le]
        rintro _ ⟨j,rfl⟩
        rcases hvL j with ⟨zj,hzj⟩
        have hzjN : zj∈N:=by
          change castZ zj∈V
          rw [show castZ zj= v j from hzj]
          exact Submodule.subset_span ⟨j,rfl⟩
        have hzj_eq : zj = ∑ t : Fin d,(bM.repr zj t)•bM t:=(bM.sum_repr zj).symm
        have hcast : v j = ∑ t : Fin d,((bM.repr zj t : ℝ))•castZ (bM t):=by
          rw [← hzj]
          ext r
          change (zj r : ℝ)=(∑ t : Fin d,(bM.repr zj t : ℝ)•castZ (bM t)) r
          rw [Finset.sum_apply]
          have hr : zj r = ∑ t : Fin d,(bM.repr zj t)*bM t r:=by
            have := congrFun hzj_eq r
            simpa [Finset.sum_apply] using this
          rw [hr,Int.cast_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp [castZ]
        rw [hcast]
        apply Submodule.sum_mem
        intro t _
        by_cases ht : t∈Set.range f
        · rcases ht with ⟨s,rfl⟩
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,rfl⟩)
        · rw [hrepr_zero zj hzjN t ht,Int.cast_zero,zero_smul]
          exact Submodule.zero_mem _
    have hli_f : LinearIndependent ℝ (fun s : Fin n=>castZ (bM (f s))):=
      hcast_bM_li.comp f f.injective
    have h1:=finrank_span_eq_card hli_f
    rw [hspan_eq,finrank_span_eq_card hli,Fintype.card_fin,Fintype.card_fin] at h1
    exact h1.symm
  classical
  let S : Finset (Fin d):=Finset.univ.image f
  have hS_card : S.card= k:=by
    rw [Finset.card_image_of_injective _ f.injective,Finset.card_fin,hn_eq_k]
  have hSc_card : Sᶜ.card= d - k:=by
    rw [Finset.card_compl,Fintype.card_fin,hS_card]
  let eS : Fin k ≃ {t : Fin d // t∈S}:=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hS_card])).symm
  let eSc : Fin (d - k) ≃ {t : Fin d // t∈Sᶜ}:=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hSc_card])).symm
  let σ : Fin d ≃ Fin d:=
    { toFun:=fun j=>
        if h : j.val< k then (eS ⟨j.val,h⟩).1
        else (eSc ⟨j.val - k,by omega⟩).1
      invFun:=fun t=>
        if ht : t∈S then ⟨(eS.symm ⟨t,ht⟩).val,by omega⟩
        else ⟨k+(eSc.symm ⟨t,Finset.mem_compl.2 ht⟩).val,by omega⟩
      left_inv:=fun j=>by
        by_cases h : j.val< k
        · have hmem : (eS ⟨j.val,h⟩).1∈S:=(eS ⟨j.val,h⟩).2
          simp [h,hmem]
        · have hmem : (eSc ⟨j.val - k,by omega⟩).1∉S:=
            Finset.mem_compl.1 (eSc ⟨j.val - k,by omega⟩).2
          simp only [h,↓reduceDIte,hmem,Fin.ext_iff]
          have hinv : eSc.symm ⟨(eSc ⟨j.val - k,by omega⟩).1,Finset.mem_compl.2 hmem⟩ =
              ⟨j.val - k,by omega⟩:=by
            convert eSc.symm_apply_apply ⟨j.val - k,by omega⟩
          rw [hinv]
          dsimp only;omega
      right_inv:=fun t=>by
        by_cases ht : t∈S
        · have hlt : (eS.symm ⟨t,ht⟩).val< k:=(eS.symm ⟨t,ht⟩).isLt
          simp only [ht,↓reduceDIte,hlt]
          exact congrArg Subtype.val (eS.apply_symm_apply ⟨t,ht⟩)
        · have hge : ¬ (k+(eSc.symm ⟨t,Finset.mem_compl.2 ht⟩).val< k):=by omega
          simp only [ht,↓reduceDIte,hge]
          have hsub : k+(eSc.symm ⟨t,Finset.mem_compl.2 ht⟩).val - k =
              (eSc.symm ⟨t,Finset.mem_compl.2 ht⟩).val:=Nat.add_sub_cancel_left k _
          have heq_fin : (⟨k+(eSc.symm ⟨t,Finset.mem_compl.2 ht⟩).val - k,by omega⟩ : Fin (d - k)) =
              eSc.symm ⟨t,Finset.mem_compl.2 ht⟩:=Fin.ext hsub
          rw [heq_fin]
          exact congrArg Subtype.val (eSc.apply_symm_apply ⟨t,Finset.mem_compl.2 ht⟩) }
  have hσ_mem : ∀ j : Fin d,σ j∈Set.range f↔j.val< k:=by
    intro j
    have hiff : σ j∈Set.range f↔σ j∈S:=by simp [S]
    rw [hiff]
    by_cases h : j.val< k
    · simp only [σ,Equiv.coe_fn_mk,h,↓reduceDIte,(eS ⟨j.val,h⟩).2,true_iff]
    · simp only [σ,Equiv.coe_fn_mk,h,↓reduceDIte,Finset.mem_compl.1 (eSc ⟨j.val - k,by omega⟩).2,false_iff]
  let bM' : Module.Basis (Fin d) ℤ (Fin d→ ℤ):=bM.reindex σ.symm
  have hbM'_apply : ∀ j : Fin d,bM' j= bM (σ j):=fun j=>by
    simp [bM',Module.Basis.reindex_apply]
  let A : Matrix (Fin d) (Fin d) ℤ:=fun r t=>bM' t r
  let A_inv : Matrix (Fin d) (Fin d) ℤ:=fun t r=>(bM'.repr (Pi.single r 1)) t
  have hAA_inv : A*A_inv=1:=by
    ext r₁ r₂
    rw [Matrix.mul_apply,Matrix.one_apply]
    have hsum : (∑ t : Fin d,(bM'.repr (Pi.single r₂ 1) t)•bM' t) r₁ =
        (Pi.single r₂ (1 : ℤ) : Fin d→ ℤ) r₁ :=
      congrFun (bM'.sum_repr (Pi.single r₂ 1)) r₁
    have hsum' : ∑ t : Fin d,bM' t r₁ * (bM'.repr (Pi.single r₂ 1)) t =
        (∑ t : Fin d,(bM'.repr (Pi.single r₂ 1) t)•bM' t) r₁ := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun t _=>by
        change bM' t r₁ * (bM'.repr (Pi.single r₂ 1)) t=(bM'.repr (Pi.single r₂ 1)) t*bM' t r₁
        exact mul_comm _ _
    rw [show ∑ t : Fin d,A r₁ t*A_inv t r₂ = ∑ t : Fin d,bM' t r₁ * (bM'.repr (Pi.single r₂ 1)) t from rfl,
      hsum',hsum]
    by_cases h : r₁ = r₂
    · subst h;simp only [ite_true,Pi.single_eq_same]
    · simp only [h,ite_false,Pi.single_eq_of_ne h]
  have hA_invA : A_inv*A=1:=by
    ext t₁ t₂
    rw [Matrix.mul_apply,Matrix.one_apply]
    have hbM_expand : bM' t₂ = ∑ r : Fin d,(bM' t₂ r)•Pi.single r (1 : ℤ):=by
      ext r₀;rw [Finset.sum_apply];simp [Pi.single_apply]
    have hrepr:=congrArg (fun g=>g t₁) (congrArg bM'.repr hbM_expand.symm)
    rw [map_sum,Finsupp.finsetSum_apply] at hrepr
    simp_rw [map_smul] at hrepr
    have hsum' : ∑ r : Fin d,(bM'.repr (Pi.single r 1)) t₁ * bM' t₂ r =
        ∑ r : Fin d,((bM' t₂ r)•bM'.repr (Pi.single r 1)) t₁ :=
      Finset.sum_congr rfl fun r _=>by
        change (bM'.repr (Pi.single r 1)) t₁ * bM' t₂ r= bM' t₂ r*(bM'.repr (Pi.single r 1)) t₁
        exact mul_comm _ _
    rw [show ∑ r : Fin d,A_inv t₁ r*A r t₂ = ∑ r : Fin d,(bM'.repr (Pi.single r 1)) t₁ * bM' t₂ r from rfl,
      hsum',hrepr,bM'.repr_self,Finsupp.single_apply]
    by_cases h : t₂ = t₁
    · subst h;simp only [ite_true]
    · simp only [h,Ne.symm h,ite_false]
  let AR : Matrix (Fin d) (Fin d) ℝ:=A.map (Int.castRingHom ℝ)
  let AR_inv : Matrix (Fin d) (Fin d) ℝ:=A_inv.map (Int.castRingHom ℝ)
  have hAR_mul : AR*AR_inv=1:=by
    rw [← Matrix.map_mul,hAA_inv,Matrix.map_one _ (map_zero _) (map_one _)]
  have hAR_inv_mul : AR_inv*AR=1:=by
    rw [← Matrix.map_mul,hA_invA,Matrix.map_one _ (map_zero _) (map_one _)]
  let U : Space d ≃ₗ[ℝ] Space d:=
    { Matrix.toLin' AR with
      invFun:=Matrix.toLin' AR_inv
      left_inv:=fun x=>by
        change AR_inv.mulVec (AR.mulVec x)= x
        rw [Matrix.mulVec_mulVec,hAR_inv_mul,Matrix.one_mulVec]
      right_inv:=fun x=>by
        change AR.mulVec (AR_inv.mulVec x)= x
        rw [Matrix.mulVec_mulVec,hAR_mul,Matrix.one_mulVec] }
  have hU_stdLat : U ⁻¹' stdLat d= stdLat d:=by
    ext x
    simp only [mem_preimage,mem_stdLattice_iff]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨A_inv.mulVec z,?_⟩
      have hx : x= U.symm (U x):=(U.symm_apply_apply x).symm
      rw [hx,hz]
      ext r
      change (AR_inv.mulVec (fun j=>(z j : ℝ))) r=((A_inv.mulVec z) r : ℝ)
      simp [AR_inv,Matrix.mulVec,dotProduct]
    · rintro ⟨z,rfl⟩
      refine ⟨A.mulVec z,?_⟩
      ext r
      change (AR.mulVec (fun j=>(z j : ℝ))) r=((A.mulVec z) r : ℝ)
      simp [AR,Matrix.mulVec,dotProduct]
  have hU_single : ∀ j : Fin d,U (Pi.single j (1 : ℝ))= castZ (bM (σ j)):=by
    intro j
    ext r
    change (AR.mulVec (Pi.single j (1 : ℝ))) r=(bM (σ j) r : ℝ)
    rw [Matrix.mulVec_single]
    simp [AR,A,hbM'_apply];rfl
  have hU_expand : ∀ x : Space d,U x = ∑ j : Fin d,x j•castZ (bM (σ j)):=by
    intro x
    have hx : x = ∑ j : Fin d,x j•Pi.single j (1 : ℝ):=by
      ext r;rw [Finset.sum_apply];simp [Pi.single_apply]
    conv_lhs=>rw [hx,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,hU_single]
  have hspan_V : Submodule.span ℝ (Set.range (fun s : Fin n=>castZ (bM (f s))))= V:=by
    apply le_antisymm
    · rw [Submodule.span_le];rintro _ ⟨s,rfl⟩;exact hbM_in_N s
    · rw [Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      rcases hvL j with ⟨zj,hzj⟩
      have hzjN : zj∈N:=by
        change castZ zj∈V;rw [show castZ zj= v j from hzj]
        exact Submodule.subset_span ⟨j,rfl⟩
      have hzj_eq : zj = ∑ t : Fin d,(bM.repr zj t)•bM t:=(bM.sum_repr zj).symm
      have hcast : v j = ∑ t : Fin d,((bM.repr zj t : ℝ))•castZ (bM t):=by
        rw [← hzj]
        ext r
        change (zj r : ℝ)=(∑ t : Fin d,(bM.repr zj t : ℝ)•castZ (bM t)) r
        rw [Finset.sum_apply]
        have hr : zj r = ∑ t : Fin d,(bM.repr zj t)*bM t r:=by
          have := congrFun hzj_eq r
          simpa [Finset.sum_apply] using this
        rw [hr,Int.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [castZ]
      rw [hcast]
      apply Submodule.sum_mem;intro t _
      by_cases ht : t∈Set.range f
      · rcases ht with ⟨s,rfl⟩;exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,rfl⟩)
      · rw [hrepr_zero zj hzjN t ht,Int.cast_zero,zero_smul];exact Submodule.zero_mem _
  refine ⟨U,hU_stdLat,fun x => ?_⟩
  constructor
  · intro hxV j hj
    change U x∈V at hxV
    rw [← hspan_V] at hxV
    rw [Submodule.mem_span_range_iff_exists_fun] at hxV
    rcases hxV with ⟨c,hc⟩
    have hli_σ : LinearIndependent ℝ (fun t : Fin d=>castZ (bM (σ t))):=
      hcast_bM_li.comp σ σ.injective
    let c' : Fin d→ ℝ:=fun t=>if ht : σ t∈Set.range f then c (Classical.choose ht) else 0
    have hsum_eq : ∑ t : Fin d,c' t•castZ (bM (σ t)) = ∑ t : Fin d,x t•castZ (bM (σ t)):=by
      rw [← hU_expand x,← hc]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun s : Fin n => σ.symm (f s))))]
      · rw [Finset.sum_image (fun s₁ _ s₂ _ h=>f.injective (σ.symm.injective h))]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hmem : σ (σ.symm (f s))∈Set.range f:=⟨s,by simp⟩
        have hch : Classical.choose hmem= s:=f.injective (by simpa using Classical.choose_spec hmem)
        simp [c',hmem,hch]
      · intro t _ ht
        have hnot : σ t∉Set.range f:=by
          rintro ⟨s,hs⟩
          exact ht (Finset.mem_image.2 ⟨s,Finset.mem_univ _,by rw [hs,Equiv.symm_apply_apply]⟩)
        simp only [c',hnot,dite_false,zero_smul]
    have hcoeff:=Fintype.linearIndependent_iff.1 hli_σ (fun t=>c' t - x t) (by
      simp_rw [sub_smul,Finset.sum_sub_distrib,sub_eq_zero];exact hsum_eq)
    have hj_not : σ j∉Set.range f:=by
      rw [hσ_mem];omega
    have h0:=hcoeff j
    simp only [c',hj_not,dite_false,zero_sub,neg_eq_zero] at h0
    exact h0
  · intro hx
    rw [hU_expand x]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val< k
    · have hmem : σ j∈Set.range f:=(hσ_mem j).2 hj
      rcases hmem with ⟨s,hs⟩
      rw [← hs]
      exact Submodule.smul_mem _ _ (hbM_in_N s)
    · rw [hx j (by omega),zero_smul]
      exact Submodule.zero_mem _
def extendUnimodular {d m : ℕ} (hm : m≤ d) (U : Space m ≃ₗ[ℝ] Space m) :
    Space d ≃ₗ[ℝ] Space d where
  toFun x i:=if h : i.val< m then U (fun j : Fin m=>x ⟨j.val,by omega⟩) ⟨i.val,h⟩ else x i
  invFun x i:=if h : i.val< m then U.symm (fun j : Fin m=>x ⟨j.val,by omega⟩) ⟨i.val,h⟩ else x i
  map_add' x y:=by
    ext i;by_cases h : i.val< m
    · simp only [Pi.add_apply,h,↓reduceDIte]
      have h1 : (fun j : Fin m=>x ⟨j.val,by omega⟩+y ⟨j.val,by omega⟩) =
          (fun j : Fin m=>x ⟨j.val,by omega⟩)+(fun j : Fin m=>y ⟨j.val,by omega⟩):=rfl
      rw [h1,map_add,Pi.add_apply]
    · simp [h]
  map_smul' c x:=by
    ext i;by_cases h : i.val< m
    · simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,h,↓reduceDIte]
      have h1 : (fun j : Fin m=>c*x ⟨j.val,by omega⟩) =
          c•(fun j : Fin m=>x ⟨j.val,by omega⟩):=rfl
      rw [h1,map_smul,Pi.smul_apply,smul_eq_mul]
    · simp [h]
  left_inv x:=by
    ext i;by_cases h : i.val< m
    · simp only [h,↓reduceDIte]
      have hfun : (fun j : Fin m=>if h' : j.val< m then
          U (fun j' : Fin m=>x ⟨j'.val,by omega⟩) ⟨j.val,h'⟩ else x ⟨j.val,by omega⟩) =
          U (fun j' : Fin m=>x ⟨j'.val,by omega⟩):=by
        ext j;simp only [j.isLt,↓reduceDIte]
      rw [hfun,LinearEquiv.symm_apply_apply]
    · simp [h]
  right_inv x:=by
    ext i;by_cases h : i.val< m
    · simp only [h,↓reduceDIte]
      have hfun : (fun j : Fin m=>if h' : j.val< m then
          U.symm (fun j' : Fin m=>x ⟨j'.val,by omega⟩) ⟨j.val,h'⟩ else x ⟨j.val,by omega⟩) =
          U.symm (fun j' : Fin m=>x ⟨j'.val,by omega⟩):=by
        ext j;simp only [j.isLt,↓reduceDIte]
      rw [hfun,LinearEquiv.apply_symm_apply]
    · simp [h]
lemma extendUnimodular_stdLat {d m : ℕ} (hm : m≤ d) (U : Space m ≃ₗ[ℝ] Space m)
    (hU : U ⁻¹' stdLat m= stdLat m) :
    extendUnimodular hm U ⁻¹' stdLat d= stdLat d:=by
  ext x
  simp only [mem_preimage]
  constructor
  · intro hx
    have hpre : (fun j : Fin m=>x ⟨j.val,by omega⟩)∈U ⁻¹' stdLat m:=by
      rcases hx with ⟨z,hz⟩
      refine ⟨fun j : Fin m=>z ⟨j.val,by omega⟩,?_⟩
      ext j
      have hj:=congrFun hz ⟨j.val,by omega⟩
      simpa [extendUnimodular,j.isLt] using hj
    rw [hU] at hpre
    rcases hpre with ⟨z₁,hz₁⟩
    rcases hx with ⟨z₂,hz₂⟩
    refine ⟨fun i=>if h : i.val< m then z₁ ⟨i.val,h⟩ else z₂ i,?_⟩
    ext i
    by_cases h : i.val< m
    · have := congrFun hz₁ ⟨i.val,h⟩
      simpa [h] using this
    · have := congrFun hz₂ i
      simpa [extendUnimodular,h] using this
  · rintro ⟨z,rfl⟩
    have himg : U (fun j : Fin m=>(z ⟨j.val,by omega⟩ : ℝ))∈stdLat m:=by
      have hmem : (fun j : Fin m=>(z ⟨j.val,by omega⟩ : ℝ))∈stdLat m:=
        ⟨fun j=>z ⟨j.val,by omega⟩,rfl⟩
      rw [← hU] at hmem
      exact hmem
    rcases himg with ⟨w,hw⟩
    refine ⟨fun i=>if h : i.val< m then w ⟨i.val,h⟩ else z i,?_⟩
    ext i
    by_cases h : i.val< m
    · have := congrFun hw ⟨i.val,h⟩
      simpa [extendUnimodular,h] using this
    · simp [extendUnimodular,h]
lemma flag_norm {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K) :
    ∃ U : Space d ≃ₗ[ℝ] Space d,
      U ⁻¹' stdLat d= stdLat d ∧
      ∀ i : Fin d,∀ z : Fin d→ ℤ,
        castZ z∈interior (successiveMin (U ⁻¹' K) (stdLat d) i•(U ⁻¹' K)) →
        ∀ j : Fin d,i≤ j→ z j=0:=by
  obtain ⟨v,hli,hv⟩:=exists_nested_minima_vectors hK hconv hne hsym
  suffices h : ∀ m : ℕ,(hm : m≤ d) →
      ∃ U : Space d ≃ₗ[ℝ] Space d,
        U ⁻¹' stdLat d= stdLat d ∧
        ∀ k : ℕ,(hk : m≤ k)→(hkd : k< d) →
          ∀ x : Space d,U x∈Submodule.span ℝ (Set.range (fun j : Fin k=>v ⟨j.val,by omega⟩)) ↔
            ∀ j : Fin d,k≤ j.val→ x j=0 by
    obtain ⟨U,hU_lat,hU_flag⟩:=h 0 (Nat.zero_le d)
    refine ⟨U,hU_lat,fun i z hz j hij => ?_⟩
    have hsm_eq : successiveMin (U ⁻¹' K) (stdLat d) i= successiveMin K (stdLat d) i:=by
      have h1:=successiveMin_preimage_equiv U K i
      have hlat_eq : lattice U= stdLat d:=by
        ext y
        have hy:=Set.ext_iff.1 hU_lat (U.symm y)
        simp only [mem_preimage,LinearEquiv.apply_symm_apply] at hy
        rw [hy]
        constructor
        · rintro ⟨w,rfl⟩
          exact ⟨w,by simp [LinearEquiv.symm_apply_apply]⟩
        · rintro ⟨w,hw⟩
          refine ⟨w,?_⟩
          change U (fun i=>(w i : ℝ))= y
          have hw' : (fun i=>(w i : ℝ))= U.symm y:=hw
          rw [hw',LinearEquiv.apply_symm_apply]
      rw [hlat_eq] at h1
      exact h1
    rw [hsm_eq] at hz
    have hUz_int : U (castZ z)∈interior (successiveMin K (stdLat d) i•K):=by
      have heq : U ⁻¹' (successiveMin K (stdLat d) i•K) =
          successiveMin K (stdLat d) i•(U ⁻¹' K):=by
        ext y
        simp only [mem_preimage,mem_smul_set]
        constructor
        · rintro ⟨w,hwK,hw⟩
          refine ⟨U.symm w,by simpa using hwK,?_⟩
          apply U.injective;simp [hw]
        · rintro ⟨w,hwK,rfl⟩
          exact ⟨U w,hwK,by simp⟩
      have hopen : U '' interior (U ⁻¹' (successiveMin K (stdLat d) i•K)) ⊆
          interior (successiveMin K (stdLat d) i•K):=by
        apply interior_maximal
        · rintro _ ⟨y,hy,rfl⟩
          exact (interior_subset hy : y∈U ⁻¹' (successiveMin K (stdLat d) i•K))
        · exact U.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_interior
      rw [← heq] at hz
      exact hopen ⟨castZ z,hz,rfl⟩
    have hUz_lat : U (castZ z)∈stdLat d:=by
      have hzlat : castZ z∈stdLat d:=castZ_mem_stdLat z
      rw [← hU_lat] at hzlat
      exact hzlat
    have hmem_span:=mem_interior_scale_stdLat_mem_span hK hconv hne hsym hli hv i hUz_int hUz_lat
    have h0:=(hU_flag i.val (Nat.zero_le _) i.isLt (castZ z)).1 hmem_span j hij
    exact Int.cast_eq_zero.1 h0
  intro m hm
  induction hd_sub : d - m generalizing m with
  | zero=>
    refine ⟨LinearEquiv.refl ℝ (Space d),rfl,fun k hk hkd=>by omega⟩
  | succ r ih=>
    obtain ⟨U₁,hU₁_lat,hU₁_flag⟩:=ih (m+1) (by omega) (by omega)
    by_cases hm0 : m=0
    · refine ⟨U₁,hU₁_lat,fun k hk hkd x => ?_⟩
      by_cases hk0 : k=0
      · subst hk0
        constructor
        · intro hx j _
          have hx0 : U₁ x=0:=by simpa using hx
          have : x=0:=U₁.injective (by simpa using hx0)
          simp [this]
        · intro hx
          have hx0 : x=0:=by ext j;exact hx j (Nat.zero_le _)
          simp [hx0]
      · exact hU₁_flag k (by omega) hkd x
    ·
      have hm_lt : m< d:=by omega
      have hU₁_mem : ∀ j : Fin m,∀ t : Fin d,m+1≤ t.val →
          (U₁.symm (v ⟨j.val,by omega⟩)) t=0:=by
        intro j t ht
        by_cases hm1 : m+1< d
        · apply (hU₁_flag (m+1) le_rfl hm1 (U₁.symm (v ⟨j.val,by omega⟩))).1
          rw [LinearEquiv.apply_symm_apply]
          exact Submodule.subset_span ⟨⟨j.val,by omega⟩,rfl⟩
          exact ht
        · omega
      let w : Fin m→ Space (m+1):=fun j r=>U₁.symm (v ⟨j.val,by omega⟩) ⟨r.val,by omega⟩
      have hli_w : LinearIndependent ℝ w:=by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : ∑ j : Fin m,c j•U₁.symm (v ⟨j.val,by omega⟩)=0:=by
          ext t
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
          by_cases ht : t.val< m+1
          · have hcr:=congrFun hc ⟨t.val,ht⟩
            simpa [w,Finset.sum_apply] using hcr
          · apply Finset.sum_eq_zero
            intro j _
            rw [hU₁_mem j t (by omega),mul_zero]
        have hc'' : ∑ j : Fin m,c j•v ⟨j.val,by omega⟩=0:=by
          apply U₁.symm.injective
          simpa [map_sum,map_smul] using hc'
        have hli_m : LinearIndependent ℝ (fun j : Fin m=>v ⟨j.val,by omega⟩):=
          hli.comp (fun j : Fin m=>(⟨j.val,by omega⟩ : Fin d))
            (fun a b h=>Fin.ext (by simpa using congrArg Fin.val h))
        exact Fintype.linearIndependent_iff.1 hli_m c hc''
      have hwL : ∀ j : Fin m,w j∈stdLat (m+1):=by
        intro j
        have hvjL : v ⟨j.val,by omega⟩∈stdLat d:=(hv ⟨j.val,by omega⟩).1
        have hpre : U₁.symm (v ⟨j.val,by omega⟩)∈stdLat d:=by
          rw [← hU₁_lat];simpa using hvjL
        rcases hpre with ⟨z,hz⟩
        refine ⟨fun r=>z ⟨r.val,by omega⟩,?_⟩
        ext r
        exact congrFun hz ⟨r.val,by omega⟩
      obtain ⟨W,hW_lat,hW_align⟩:=
        exists_unimodular_subspace_align (Nat.le_succ m) w hli_w hwL
      let Wext : Space d ≃ₗ[ℝ] Space d:=extendUnimodular (show m+1≤ d by omega) W
      have hWext_lat : Wext ⁻¹' stdLat d= stdLat d:=extendUnimodular_stdLat _ W hW_lat
      let U : Space d ≃ₗ[ℝ] Space d:=Wext.trans U₁
      have hU_lat : U ⁻¹' stdLat d= stdLat d:=by
        ext x;change U₁ (Wext x)∈stdLat d↔x∈stdLat d
        rw [show U₁ (Wext x)∈stdLat d↔Wext x∈U₁ ⁻¹' stdLat d from Iff.rfl,hU₁_lat]
        exact Set.ext_iff.1 hWext_lat x
      refine ⟨U,hU_lat,fun k hk hkd x => ?_⟩
      by_cases hkm : k= m
      · cases hkm
        constructor
        · intro hx j hj
          have hWext_ge : ∀ t : Fin d,m+1≤ t.val→ Wext x t=0:=by
            intro t ht
            by_cases hm1 : m+1< d
            · apply (hU₁_flag (m+1) le_rfl hm1 (Wext x)).1 _ t ht
              refine Submodule.span_mono ?_ hx
              rintro _ ⟨s,rfl⟩;exact ⟨⟨s.val,by omega⟩,rfl⟩
            · omega
          by_cases hj1 : m+1≤ j.val
          · have h0:=hWext_ge j hj1
            have hWext_j : Wext x j= x j:=by
              simp only [Wext,extendUnimodular,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
                show ¬(j.val< m+1) by omega,↓reduceDIte]
            rwa [hWext_j] at h0
          · have hjm : j.val= m:=by omega
            have hWx_span : W (fun r : Fin (m+1)=>x ⟨r.val,by omega⟩) ∈
                Submodule.span ℝ (Set.range w):=by
              rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
              rcases hx with ⟨c,hc⟩
              refine ⟨c,?_⟩
              ext r
              have h1:=congrArg U₁.symm hc
              simp only [map_sum,map_smul,U,LinearEquiv.trans_apply,
                LinearEquiv.symm_apply_apply] at h1
              have h2:=congrFun h1 ⟨r.val,by omega⟩
              have hWext_r : Wext x ⟨r.val,by omega⟩= W (fun j=>x ⟨j.val,by omega⟩) r:=by
                simp only [Wext,extendUnimodular,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
                  r.isLt,↓reduceDIte]
              rw [hWext_r] at h2
              simpa [w,Finset.sum_apply] using h2
            have h0:=(hW_align (fun r : Fin (m+1)=>x ⟨r.val,by omega⟩)).1 hWx_span
              ⟨m,Nat.lt_succ_self m⟩ le_rfl
            simpa [show (⟨m,by omega⟩ : Fin d)= j from Fin.ext hjm.symm] using h0
        · intro hx
          have hWx_span : W (fun r : Fin (m+1)=>x ⟨r.val,by omega⟩) ∈
              Submodule.span ℝ (Set.range w):=by
            apply (hW_align _).2
            intro r hr
            exact hx ⟨r.val,by omega⟩ hr
          rw [Submodule.mem_span_range_iff_exists_fun] at hWx_span ⊢
          rcases hWx_span with ⟨c,hc⟩
          refine ⟨c,?_⟩
          apply U₁.symm.injective
          simp only [map_sum,map_smul,U,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
          ext t
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply,smul_eq_mul]
          by_cases ht : t.val< m+1
          · have hcr:=congrFun hc ⟨t.val,ht⟩
            have hWext_t : Wext x t= W (fun j=>x ⟨j.val,by omega⟩) ⟨t.val,ht⟩:=by
              simp only [Wext,extendUnimodular,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
                ht,↓reduceDIte]
            rw [hWext_t]
            simpa [w,Finset.sum_apply] using hcr
          · have hxt : x t=0:=hx t (by omega)
            have hlhs : ∑ j : Fin m,c j*U₁.symm (v ⟨j.val,by omega⟩) t=0:=
              Finset.sum_eq_zero fun j _=>by rw [hU₁_mem j t (by omega),mul_zero]
            have hWext_t : Wext x t= x t:=by
              simp only [Wext,extendUnimodular,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
                ht,↓reduceDIte]
            rw [hlhs,hWext_t,hxt]
      ·
        have hke : m+1≤ k:=by omega
        change U₁ (Wext x)∈_↔_
        rw [hU₁_flag k hke hkd (Wext x)]
        constructor
        · intro h j hj
          have hnot : ¬ (j.val< m+1):=by omega
          have hWext_j : Wext x j= x j:=by
            simp only [Wext,extendUnimodular,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
              hnot,↓reduceDIte]
          rw [← hWext_j];exact h j hj
        · intro h j hj
          have hnot : ¬ (j.val< m+1):=by omega
          have hWext_j : Wext x j= x j:=by
            simp only [Wext,extendUnimodular,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
              hnot,↓reduceDIte]
          rw [hWext_j];exact h j hj
lemma lat_sdiff {d : ℕ} {K : Set (Space d)}
    (hsc : StrictConvex ℝ K) (B : Set (Fin d→ ℤ))
    (hB : ∀ z∈B,castZ z∉interior K) :
    let A : Set (Fin d→ ℤ):=(castZ ⁻¹' K) \ B
    ∀ z : Fin d→ ℤ,castZ z∈convexHull ℝ (castZ '' A)→ z∈A:=by
  intro A z hz
  have hA_sub : castZ '' A⊆K:=by
    rintro _ ⟨w,⟨hwK,_⟩,rfl⟩;exact hwK
  have hzK : castZ z∈K:=convexHull_min hA_sub hsc.convex hz
  refine ⟨hzK,?_⟩
  intro hzB
  rw [convexHull_eq] at hz
  rcases hz with ⟨ι,t,w,f,hw0,hw1,hf,hsum⟩
  rw [Finset.centerMass_eq_of_sum_1 t f hw1] at hsum
  classical
  have hex₀ : ∃ i₀∈t,0< w i₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i∈t,w i≤0:=Finset.sum_nonpos hall
    linarith
  rcases hex₀ with ⟨i₀,hi₀t,hwi₀⟩
  have hfi₀_ne : f i₀≠castZ z:=by
    rcases hf i₀ hi₀t with ⟨u,⟨_,huB⟩,hfu⟩
    intro heq
    rw [← hfu] at heq
    exact huB (castZ_injective heq ▸ hzB)
  have hwi₀_lt1 : w i₀ < 1:=by
    by_contra hge
    have hw_eq1 : w i₀ = 1:=le_antisymm (by
      have := Finset.single_le_sum (fun i hi=>hw0 i hi) hi₀t;linarith) (not_lt.1 hge)
    have hrest0 : ∀ i∈t,i≠i₀ → w i=0:=by
      intro i hit hine
      have hsub_pair : ({i₀,i} : Finset ι)⊆t:=by
        intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl <;> assumption
      have hle:=Finset.sum_le_sum_of_subset_of_nonneg hsub_pair (fun j hj _=>hw0 j hj)
      rw [Finset.sum_pair hine.symm,hw_eq1,hw1] at hle
      linarith [hw0 i hit]
    have hcz : castZ z= f i₀ := by
      rw [← hsum]
      calc ∑ i∈t,w i•f i= w i₀•f i₀ := by
            refine Finset.sum_eq_single i₀ (fun i hit hine=>by rw [hrest0 i hit hine,zero_smul])
              (fun h=>absurd hi₀t h)
        _= f i₀ := by rw [hw_eq1,one_smul]
    exact hfi₀_ne hcz.symm
  let s : ℝ:=1 - w i₀
  have hs_pos : 0< s:=by linarith
  let q : Space d:=s⁻¹•∑ i∈t.erase i₀,w i•f i
  have hsum_erase : ∑ i∈t.erase i₀,w i= s:=by
    have h1:=Finset.add_sum_erase t w hi₀t
    linarith
  have hqK : q∈K:=by
    have hmem : q∈convexHull ℝ (castZ '' A):=by
      rw [convexHull_eq]
      have hsum_div : ∑ i∈t.erase i₀,w i/s=1:=by
        rw [← Finset.sum_div,hsum_erase,div_self (ne_of_gt hs_pos)]
      refine ⟨ι,t.erase i₀,fun i=>w i/s,f,
        fun i hi=>div_nonneg (hw0 i (Finset.mem_of_mem_erase hi)) hs_pos.le,
        hsum_div,fun i hi=>hf i (Finset.mem_of_mem_erase hi),?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_div]
      simp only [q,Finset.smul_sum,smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul]
    exact convexHull_min hA_sub hsc.convex hmem
  have hcomb : w i₀•f i₀ + s•q= castZ z:=by
    simp only [q,smul_inv_smul₀ (ne_of_gt hs_pos)]
    rw [Finset.add_sum_erase t (fun i=>w i•f i) hi₀t,hsum]
  have hne_q : f i₀≠q:=by
    intro heq
    rw [← heq,← add_smul,show w i₀ + s=1 by dsimp [s];ring,one_smul] at hcomb
    exact hfi₀_ne hcomb
  have hfi₀K : f i₀∈K:=hA_sub (hf i₀ hi₀t)
  have hint:=hsc hfi₀K hqK hne_q hwi₀ hs_pos (by dsimp [s];ring)
  rw [hcomb] at hint
  exact hB z hzB hint
lemma split_cos {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hsc : StrictConvex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hflag : ∀ i : Fin d,∀ z : Fin d→ ℤ,
      castZ z∈interior (successiveMin K (stdLat d) i•K) →
      ∀ j : Fin d,i≤ j→ z j=0)
    (m : Fin d)
    (hm_top : ∀ l : Fin d,m< l →
      successiveMin K (stdLat d) m< successiveMin K (stdLat d) l) :
    let k : Fin d→ ℕ:=fun i=>Int.toNat (Int.ceil (2/successiveMin K (stdLat d) i))
    ∃ (A : Finset (Fin d→ ℤ)) (p : Fin d→ ℕ),
      (∀ z∈A,castZ z∈K) ∧
      (∀ z∈A,-z∈A) ∧
      (0∈A) ∧
      (∀ z : Fin d→ ℤ,castZ z∈convexHull ℝ (castZ '' (A : Set (Fin d→ ℤ)))→ z∈A) ∧
      (K∩stdLat d).ncard≤ A.card + ∑ i∈Finset.univ.filter (fun i : Fin d=>i≤ m),2*p i ∧
      (∀ i : Fin d,i≤ m→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1) ∧
      (∀ i : Fin d,i≤ m → ∀ r : ℕ,k i≤ r →
        ∀ x∈A,∀ y∈A,(∀ j : Fin d,(r : ℤ)∣x j - y j) →
          ∀ j : Fin d,i≤ j→ x j= y j) ∧
      (A.image (fun z : Fin d→ ℤ=>fun j : Fin d=>(z j : ZMod (k m)))).card +
          ∑ i∈Finset.univ.filter (fun i : Fin d=>i≤ m∧k i= k m),p i ≤
        (k m)^d:=by
  intro k
  have hconv : Convex ℝ K:=hsc.convex
  have h0K : (0 : Space d)∈K:=zero_mem_of_symm hconv hne hsym
  have h0int : (0 : Space d)∈interior K:=zero_mem_interior_of_symm hconv hne hsym
  have hlam_pos : ∀ i : Fin d,0< successiveMin K (stdLat d) i:=
    fun i=>successiveMin_pos hK hconv hne hsym i
  have hk_pos : ∀ i : Fin d,1≤ k i:=by
    intro i
    have h1:=one_le_ceil_two_div (hlam_pos i)
    dsimp [k];omega
  have hk_ge : ∀ i : Fin d,2/successiveMin K (stdLat d) i≤(k i : ℝ):=by
    intro i
    have h1:=Int.le_ceil (2/successiveMin K (stdLat d) i)
    have hnn : 0≤ Int.ceil (2/successiveMin K (stdLat d) i):=by
      have := one_le_ceil_two_div (hlam_pos i);omega
    dsimp [k]
    have hto : ((Int.ceil (2/successiveMin K (stdLat d) i)).toNat : ℤ) =
        Int.ceil (2/successiveMin K (stdLat d) i):=Int.toNat_of_nonneg hnn
    have htoR : ((Int.ceil (2/successiveMin K (stdLat d) i)).toNat : ℝ) =
        (Int.ceil (2/successiveMin K (stdLat d) i) : ℝ):=by exact_mod_cast hto
    rw [htoR]
    exact h1
  have hk_inv : ∀ i : Fin d,(2 : ℝ)/(k i : ℝ)≤ successiveMin K (stdLat d) i:=by
    intro i
    have hkp : (0 : ℝ)<(k i : ℝ):=by exact_mod_cast hk_pos i
    rw [div_le_iff₀ hkp]
    have := (div_le_iff₀ (hlam_pos i)).1 (hk_ge i)
    linarith
  have hk_anti : ∀ {i j : Fin d},i≤ j→ k j≤ k i:=by
    intro i j hij
    have hle:=successiveMin_mono hK hconv hne hsym hij
    have hdiv : 2/successiveMin K (stdLat d) j≤2/successiveMin K (stdLat d) i:=
      div_le_div_of_nonneg_left (by norm_num) (hlam_pos i) hle
    have hceil:=Int.ceil_mono hdiv
    dsimp [k];omega
  have hint_scale : ∀ (i : Fin d) (r : ℝ),0< r→ r≤ successiveMin K (stdLat d) i →
      ∀ x∈interior K,r•x∈interior (successiveMin K (stdLat d) i•K):=by
    intro i r hr hle x hx
    rw [interior_smul₀ (ne_of_gt (hlam_pos i)) K]
    refine ⟨(r/successiveMin K (stdLat d) i)•x,?_,?_⟩
    · have h0le : 0≤ r/successiveMin K (stdLat d) i:=div_nonneg hr.le (hlam_pos i).le
      have hle1 : r/successiveMin K (stdLat d) i≤1:=(div_le_one (hlam_pos i)).2 hle
      simpa using hconv.interior hx h0int h0le (sub_nonneg.2 hle1) (add_sub_cancel _ _)
    · dsimp only
      rw [smul_smul,mul_div_cancel₀ _ (ne_of_gt (hlam_pos i))]
  have hstrict_scale : ∀ (i : Fin d) (r : ℝ),0≤ r→ r< successiveMin K (stdLat d) i →
      ∀ x∈K,r•x∈interior (successiveMin K (stdLat d) i•K):=by
    intro i r hr hlt x hx
    rw [interior_smul₀ (ne_of_gt (hlam_pos i)) K]
    refine ⟨(r/successiveMin K (stdLat d) i)•x,?_,?_⟩
    · have h0le : 0≤ r/successiveMin K (stdLat d) i:=div_nonneg hr (hlam_pos i).le
      have hlt1 : r/successiveMin K (stdLat d) i<1:=(div_lt_one (hlam_pos i)).2 hlt
      let t : ℝ:=1 - r/successiveMin K (stdLat d) i
      have ht : t∈Set.Ioc (0 : ℝ) 1:=⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
      have hmem:=hconv.add_smul_sub_mem_interior hx h0int ht
      have heq : x+t•((0 : Space d) - x)=(r/successiveMin K (stdLat d) i)•x:=by
        dsimp [t];simp only [zero_sub,smul_neg,sub_smul,one_smul];abel
      rwa [heq] at hmem
    · dsimp only
      rw [smul_smul,mul_div_cancel₀ _ (ne_of_gt (hlam_pos i))]
  have hfin_all : (castZ ⁻¹' K).Finite:=by
    have hfin:=bounded_inter_stdLattice_finite hK.isBounded
    have : castZ '' (castZ ⁻¹' K)⊆K∩stdLat d:=by
      rintro _ ⟨z,hz,rfl⟩;exact ⟨hz,castZ_mem_stdLat z⟩
    exact (hfin.subset this).of_finite_image castZ_injective.injOn
  let Kfin : Finset (Fin d→ ℤ):=hfin_all.toFinset
  let B : Fin d→ Finset (Fin d→ ℤ):=fun i=>
    Kfin.filter (fun z=>(∀ j : Fin d,i< j→ z j=0)∧z i≠0 ∧
      ∀ j : Fin d,(k i : ℤ)∣2*z j)
  have hB_bdry : ∀ i : Fin d,∀ z∈B i,castZ z∉interior K:=by
    intro i z hz hint
    rw [Finset.mem_filter,hfin_all.mem_toFinset] at hz
    rcases hz with ⟨_,_,hzi,hdiv⟩
    let u : Fin d→ ℤ:=fun j=>(2*z j)/(k i : ℤ)
    have hu_eq : castZ u=((2 : ℝ)/(k i : ℝ))•castZ z:=by
      ext j
      have hdj:=hdiv j
      rcases hdj with ⟨q,hq⟩
      have hq' : u j= q:=by
        dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      dsimp [castZ];rw [hq']
      have hR : (2 : ℝ)*(z j : ℝ)=(k i : ℝ)*(q : ℝ):=by exact_mod_cast hq
      have hkp : (k i : ℝ)≠0:=by exact_mod_cast (show k i≠0 by have := hk_pos i;omega)
      field_simp [hkp];linarith
    have hu_int : castZ u∈interior (successiveMin K (stdLat d) i•K):=by
      rw [hu_eq]
      exact hint_scale i ((2 : ℝ)/(k i : ℝ))
        (div_pos (by norm_num) (by exact_mod_cast hk_pos i)) (hk_inv i) _ hint
    have hui0 : u i=0:=hflag i u hu_int i le_rfl
    rcases hdiv i with ⟨q,hq⟩
    have hq0 : q=0:=by
      have : u i= q:=by
        dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      omega
    rw [hq0,mul_zero] at hq
    exact hzi (by omega)
  have hB_odd : ∀ i : Fin d,Odd (k i)→ B i = ∅ := by
    intro i ⟨t,ht⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [Finset.mem_filter,hfin_all.mem_toFinset] at hz
    rcases hz with ⟨hzK,_,hzi,hdiv⟩
    have hcop : IsCoprime (k i : ℤ) 2:=by
      refine ⟨1,-(t : ℤ),?_⟩
      have : (k i : ℤ)=2*(t : ℤ)+1:=by exact_mod_cast ht
      linarith
    have hdiv1 : ∀ j : Fin d,(k i : ℤ)∣z j:=fun j=>
      hcop.dvd_of_dvd_mul_left (hdiv j)
    let u : Fin d→ ℤ:=fun j=>z j/(k i : ℤ)
    have hu_eq : castZ u=((1 : ℝ)/(k i : ℝ))•castZ z:=by
      ext j
      rcases hdiv1 j with ⟨q,hq⟩
      have hq' : u j= q:=by
        dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      dsimp [castZ];rw [hq']
      have hR : (z j : ℝ)=(k i : ℝ)*(q : ℝ):=by exact_mod_cast hq
      have hkp : (k i : ℝ)≠0:=by exact_mod_cast (show k i≠0 by have := hk_pos i;omega)
      field_simp [hkp];linarith
    have hlt : (1 : ℝ)/(k i : ℝ)< successiveMin K (stdLat d) i:=by
      have hkp : (0 : ℝ)<(k i : ℝ):=by exact_mod_cast hk_pos i
      calc (1 : ℝ)/(k i : ℝ)<(2 : ℝ)/(k i : ℝ):=by
            apply div_lt_div_of_pos_right (by norm_num) hkp
        _≤ successiveMin K (stdLat d) i:=hk_inv i
    have hu_int : castZ u∈interior (successiveMin K (stdLat d) i•K):=by
      rw [hu_eq]
      exact hstrict_scale i ((1 : ℝ)/(k i : ℝ)) (by positivity) hlt _ hzK
    have hui0 : u i=0:=hflag i u hu_int i le_rfl
    rcases hdiv1 i with ⟨q,hq⟩
    have hq0 : q=0:=by
      have : u i= q:=by
        dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      omega
    rw [hq0,mul_zero] at hq
    exact hzi hq
  have hB_rigid : ∀ i : Fin d,∀ z∈B i,∀ w∈Kfin,
      (∀ j : Fin d,(k i : ℤ)∣w j - z j)→ w= z∨w = -z:=by
    intro i z hz w hw hcong
    rw [Finset.mem_filter,hfin_all.mem_toFinset] at hz
    rw [hfin_all.mem_toFinset] at hw
    rcases hz with ⟨hzK,hz_hi,hzi,hdiv⟩
    by_contra hne_pm
    push Not at hne_pm
    rcases hne_pm with ⟨hne_z,hne_nz⟩
    have hneg_zK : castZ (-z)∈K:=by rw [castZ_neg];exact hsym _ hzK
    have hsub_int : (1/2 : ℝ)•castZ (w - z)∈interior K:=by
      have h1 : (1/2 : ℝ)•castZ w+(1/2 : ℝ)•castZ (-z)∈interior K:=
        hsc hw hneg_zK (fun h=>hne_nz (castZ_injective h)) (by norm_num) (by norm_num) (by norm_num)
      convert h1 using 1
      rw [castZ_sub,castZ_neg,smul_sub,smul_neg,sub_eq_add_neg]
    have hadd_int : (1/2 : ℝ)•castZ (w+z)∈interior K:=by
      have h1 : (1/2 : ℝ)•castZ w+(1/2 : ℝ)•castZ z∈interior K:=
        hsc hw hzK (fun h=>hne_z (castZ_injective h)) (by norm_num) (by norm_num) (by norm_num)
      convert h1 using 1
      rw [castZ_add,smul_add]
    have hcong_add : ∀ j : Fin d,(k i : ℤ)∣w j+z j:=fun j=>by
      have h1:=dvd_add (hcong j) (hdiv j)
      simpa [show w j - z j+2*z j= w j+z j by ring] using h1
    let u₁ : Fin d→ ℤ:=fun j=>(w j - z j)/(k i : ℤ)
    let u₂ : Fin d→ ℤ:=fun j=>(w j+z j)/(k i : ℤ)
    have hkp : (k i : ℝ)≠0:=by exact_mod_cast (show k i≠0 by have := hk_pos i;omega)
    have hu₁_eq : castZ u₁ = ((2 : ℝ)/(k i : ℝ))•((1/2 : ℝ)•castZ (w - z)):=by
      ext j
      rcases hcong j with ⟨q,hq⟩
      have hq' : u₁ j= q:=by
        dsimp [u₁];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      rw [smul_smul];dsimp [castZ];rw [hq']
      simp only [Pi.sub_apply,Int.cast_sub]
      have hR : (w j : ℝ) - (z j : ℝ)=(k i : ℝ)*(q : ℝ):=by exact_mod_cast hq
      field_simp [hkp];linarith
    have hu₂_eq : castZ u₂ = ((2 : ℝ)/(k i : ℝ))•((1/2 : ℝ)•castZ (w+z)):=by
      ext j
      rcases hcong_add j with ⟨q,hq⟩
      have hq' : u₂ j= q:=by
        dsimp [u₂];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      rw [smul_smul];dsimp [castZ];rw [hq']
      simp only [Pi.add_apply,Int.cast_add]
      have hR : (w j : ℝ)+(z j : ℝ)=(k i : ℝ)*(q : ℝ):=by exact_mod_cast hq
      field_simp [hkp];linarith
    have hu₁_i0 : u₁ i=0:=hflag i u₁ (by
      rw [hu₁_eq]
      exact hint_scale i ((2 : ℝ)/(k i : ℝ))
        (div_pos (by norm_num) (by exact_mod_cast hk_pos i)) (hk_inv i) _ hsub_int) i le_rfl
    have hu₂_i0 : u₂ i=0:=hflag i u₂ (by
      rw [hu₂_eq]
      exact hint_scale i ((2 : ℝ)/(k i : ℝ))
        (div_pos (by norm_num) (by exact_mod_cast hk_pos i)) (hk_inv i) _ hadd_int) i le_rfl
    rcases hcong i with ⟨q₁,hq₁⟩
    rcases hcong_add i with ⟨q₂,hq₂⟩
    have hq₁0 : q₁ = 0:=by
      have : u₁ i= q₁ := by
        dsimp [u₁];rw [hq₁,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      omega
    have hq₂0 : q₂ = 0:=by
      have : u₂ i= q₂ := by
        dsimp [u₂];rw [hq₂,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
      omega
    rw [hq₁0,mul_zero] at hq₁
    rw [hq₂0,mul_zero] at hq₂
    exact hzi (by omega)
  let modK : (i : Fin d)→(Fin d→ ℤ)→(Fin d→ ZMod (k i)):=
    fun i z j=>(z j : ZMod (k i))
  let p : Fin d→ ℕ:=fun i=>((B i).image (modK i)).card
  have hB_card : ∀ i : Fin d,(B i).card=2*p i:=by
    intro i
    have hfiber : ∀ c∈(B i).image (modK i),
        ((B i).filter (fun w=>modK i w= c)).card=2:=by
      intro c hc
      rcases Finset.mem_image.1 hc with ⟨z,hzB,rfl⟩
      have hnzB : -z∈B i:=by
        rw [Finset.mem_filter,hfin_all.mem_toFinset] at hzB ⊢
        refine ⟨show castZ (-z)∈K by rw [castZ_neg];exact hsym _ hzB.1,
          fun j hj=>by simp [hzB.2.1 j hj],
          by simp [hzB.2.2.1],
          fun j=>by simpa [mul_neg] using dvd_neg.2 (hzB.2.2.2 j)⟩
      have hne_nz : -z≠z:=by
        intro heq
        rw [Finset.mem_filter] at hzB
        have hzi:=congrFun heq i
        simp at hzi
        exact hzB.2.2.1 (by omega)
      have hcong_nz : modK i (-z)= modK i z:=by
        ext j
        rw [Finset.mem_filter] at hzB
        simp only [modK,Pi.neg_apply,Int.cast_neg]
        rw [neg_eq_iff_add_eq_zero,← two_mul,← Int.cast_two,← Int.cast_mul,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hzB.2.2.2 j
      have hset : (B i).filter (fun w=>modK i w= modK i z)={z,-z}:=by
        ext w
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨hwB,hmod⟩
          have hwK : w∈Kfin:=(Finset.mem_filter.1 hwB).1
          have hcong : ∀ j : Fin d,(k i : ℤ)∣w j - z j:=fun j=>by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
            exact congrFun hmod j
          exact hB_rigid i z hzB w hwK hcong
        · rintro (rfl|rfl)
          · exact ⟨hzB,rfl⟩
          · exact ⟨hnzB,hcong_nz⟩
      rw [hset,Finset.card_pair hne_nz.symm]
    have hsum:=Finset.card_eq_sum_card_fiberwise (f:=modK i) (s:=B i)
      (t:=(B i).image (modK i)) (fun z hz=>Finset.mem_image_of_mem _ hz)
    rw [hsum,Finset.sum_congr rfl hfiber,Finset.sum_const,smul_eq_mul,mul_comm]
  have hp_bound : ∀ i : Fin d,(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1:=by
    intro i
    constructor
    · intro hodd
      dsimp [p]
      rw [hB_odd i hodd,Finset.image_empty,Finset.card_empty]
    · by_cases hodd : Odd (k i)
      · rw [show p i=0 by dsimp [p];rw [hB_odd i hodd,Finset.image_empty,Finset.card_empty]]
        exact Nat.zero_le _
      ·
        have heven : Even (k i):=Nat.not_odd_iff_even.1 hodd
        rcases heven with ⟨h,hh⟩
        have hh_pos : 0< h:=by have := hk_pos i;omega
        let f2 : (Fin d→ ZMod (k i))→(Fin (i.val+1)→ ZMod 2):=fun c=>
          if hc : c∈(B i).image (modK i) then
            let z:=Classical.choose (Finset.mem_image.1 hc)
            fun r : Fin (i.val+1)=>(((z ⟨r.val,by omega⟩/(h : ℤ) : ℤ)) : ZMod 2)
          else 0
        have hf2_ne0 : ∀ c∈(B i).image (modK i),f2 c≠0:=by
          intro c hc h0
          simp only [f2,hc,dite_true] at h0
          set z:=Classical.choose (Finset.mem_image.1 hc)
          have hzB : z∈B i:=(Classical.choose_spec (Finset.mem_image.1 hc)).1
          rw [Finset.mem_filter,hfin_all.mem_toFinset] at hzB
          rcases hzB with ⟨hzK,hz_hi,hzi,hdiv⟩
          have hdiv1 : ∀ j : Fin d,(k i : ℤ)∣z j:=by
            intro j
            by_cases hj : i< j
            · rw [hz_hi j hj];exact dvd_zero _
            · have hle : j.val< i.val+1:=by
                have : j≤ i:=not_lt.1 hj;exact Nat.lt_succ_of_le this
              have h0r:=congrFun h0 ⟨j.val,hle⟩
              simp only [Pi.zero_apply] at h0r
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0r
              rcases hdiv j with ⟨q,hq⟩
              have hhk : (k i : ℤ)=2*(h : ℤ):=by exact_mod_cast (show k i=2*h by omega)
              have hzj : z j=(h : ℤ)*q:=by
                rw [hhk] at hq;linarith
              have hdiv_h : z j/(h : ℤ)= q:=by
                rw [hzj,Int.mul_ediv_cancel_left _ (by exact_mod_cast (ne_of_gt hh_pos))]
              rw [hdiv_h] at h0r
              rcases h0r with ⟨q',hq'⟩
              refine ⟨q',?_⟩
              rw [hzj,hq',hhk];ring
          let u : Fin d→ ℤ:=fun j=>z j/(k i : ℤ)
          have hu_eq : castZ u=((1 : ℝ)/(k i : ℝ))•castZ z:=by
            ext j
            rcases hdiv1 j with ⟨q,hq⟩
            have hq' : u j= q:=by
              dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
            dsimp [castZ];rw [hq']
            have hR : (z j : ℝ)=(k i : ℝ)*(q : ℝ):=by exact_mod_cast hq
            have hkp : (k i : ℝ)≠0:=by exact_mod_cast (show k i≠0 by have := hk_pos i;omega)
            field_simp [hkp];linarith
          have hlt : (1 : ℝ)/(k i : ℝ)< successiveMin K (stdLat d) i:=
            lt_of_lt_of_le (div_lt_div_of_pos_right (by norm_num) (by exact_mod_cast hk_pos i)) (hk_inv i)
          have hui0 : u i=0:=hflag i u (by
            rw [hu_eq];exact hstrict_scale i _ (by positivity) hlt _ hzK) i le_rfl
          rcases hdiv1 i with ⟨q,hq⟩
          have hq0 : q=0:=by
            have : u i= q:=by
              dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (show k i≠0 by have := hk_pos i;omega))]
            omega
          rw [hq0,mul_zero] at hq
          exact hzi hq
        have hf2_inj : Set.InjOn f2 ((B i).image (modK i) : Set (Fin d→ ZMod (k i))):=by
          intro c₁ hc₁ c₂ hc₂ heq
          have hc₁' : c₁∈(B i).image (modK i):=hc₁
          have hc₂' : c₂∈(B i).image (modK i):=hc₂
          simp only [f2,hc₁',hc₂',dite_true] at heq
          set z₁ := Classical.choose (Finset.mem_image.1 hc₁')
          set z₂ := Classical.choose (Finset.mem_image.1 hc₂')
          have hz₁ := Classical.choose_spec (Finset.mem_image.1 hc₁')
          have hz₂ := Classical.choose_spec (Finset.mem_image.1 hc₂')
          have hz₁B:=Finset.mem_filter.1 hz₁.1
          have hz₂B:=Finset.mem_filter.1 hz₂.1
          rw [← hz₁.2,← hz₂.2]
          ext j
          simp only [modK]
          rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
          by_cases hj : i< j
          · rw [hz₁B.2.1 j hj,hz₂B.2.1 j hj,sub_self];exact dvd_zero _
          · have hle : j.val< i.val+1:=Nat.lt_succ_of_le (not_lt.1 hj)
            have h0r:=congrFun heq ⟨j.val,hle⟩
            dsimp only at h0r
            rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at h0r
            have hhk : (k i : ℤ)=2*(h : ℤ):=by exact_mod_cast (show k i=2*h by omega)
            rcases hz₁B.2.2.2 j with ⟨q₁,hq₁⟩
            rcases hz₂B.2.2.2 j with ⟨q₂,hq₂⟩
            have hz₁j : z₁ j=(h : ℤ)*q₁ := by rw [hhk] at hq₁;linarith
            have hz₂j : z₂ j=(h : ℤ)*q₂ := by rw [hhk] at hq₂;linarith
            have hd₁ : z₁ j/(h : ℤ)= q₁ := by
              rw [hz₁j,Int.mul_ediv_cancel_left _ (by exact_mod_cast (ne_of_gt hh_pos))]
            have hd₂ : z₂ j/(h : ℤ)= q₂ := by
              rw [hz₂j,Int.mul_ediv_cancel_left _ (by exact_mod_cast (ne_of_gt hh_pos))]
            rw [hd₁,hd₂] at h0r
            rcases h0r with ⟨q',hq'⟩
            refine ⟨q',?_⟩
            change z₁ j - z₂ j=(k i : ℤ)*q'
            have hq2 : q₁ - q₂ = 2*q':=by simpa using hq'
            rw [hz₁j,hz₂j,hhk]
            calc (h : ℤ)*q₁ - (h : ℤ)*q₂ = (h : ℤ)*(q₁ - q₂):=by ring
              _=(h : ℤ)*(2*q'):=by rw [hq2]
              _=2*(h : ℤ)*q':=by ring
        have hsub : ((B i).image (modK i)).image f2⊆Finset.univ.erase (0 : Fin (i.val+1)→ ZMod 2):=by
          intro y hy
          rcases Finset.mem_image.1 hy with ⟨c,hc,rfl⟩
          exact Finset.mem_erase.2 ⟨hf2_ne0 c hc,Finset.mem_univ _⟩
        have hle:=Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hf2_inj,Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin] at hle
        exact hle
  let I : Finset (Fin d):=Finset.univ.filter (fun i : Fin d=>i≤ m)
  let Ball : Finset (Fin d→ ℤ):=I.biUnion B
  let A : Finset (Fin d→ ℤ):=Kfin \ Ball
  refine ⟨A,p,?_,?_,?_,?_,?_,fun i _=>hp_bound i,?_,?_⟩
  · intro z hz;exact hfin_all.mem_toFinset.1 (Finset.mem_sdiff.1 hz).1
  · intro z hz
    rw [Finset.mem_sdiff] at hz ⊢
    refine ⟨hfin_all.mem_toFinset.2 (show castZ (-z)∈K by rw [castZ_neg];exact hsym _ (hfin_all.mem_toFinset.1 hz.1)),?_⟩
    intro hneg
    apply hz.2
    rw [Finset.mem_biUnion] at hneg ⊢
    rcases hneg with ⟨i,hiI,hni⟩
    refine ⟨i,hiI,?_⟩
    rw [Finset.mem_filter,hfin_all.mem_toFinset] at hni ⊢
    refine ⟨hfin_all.mem_toFinset.1 hz.1,fun j hj=>by simpa using hni.2.1 j hj,
      by simpa using hni.2.2.1,fun j=>by simpa [mul_neg] using dvd_neg.2 (hni.2.2.2 j)⟩
  · rw [Finset.mem_sdiff]
    refine ⟨hfin_all.mem_toFinset.2 (by simpa [castZ_zero] using h0K),?_⟩
    rw [Finset.mem_biUnion];rintro ⟨i,_,hi⟩
    exact (Finset.mem_filter.1 hi).2.2.1 rfl
  · intro z hz
    have hA_eq : (A : Set (Fin d→ ℤ))=(castZ ⁻¹' K) \ (Ball : Set (Fin d→ ℤ)):=by
      ext w;simp [A,Kfin]
    rw [hA_eq] at hz
    have hmem:=lat_sdiff hsc (Ball : Set (Fin d→ ℤ)) (fun w hw=>by
      rw [Finset.mem_coe,Finset.mem_biUnion] at hw
      rcases hw with ⟨i,_,hwi⟩
      exact hB_bdry i w hwi) z hz
    rw [← hA_eq] at hmem
    exact hmem
  · rw [ncard_inter_stdLat_eq_ncard_preimage,Set.ncard_eq_toFinset_card _ hfin_all]
    have h1 : Kfin.card≤ A.card+Ball.card:=by
      have := Finset.card_le_card (show Kfin⊆A∪Ball from fun z hz=>by
        by_cases h : z∈Ball
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hz,h⟩))
      exact le_trans this (Finset.card_union_le A Ball)
    have h2 : Ball.card ≤ ∑ i∈I,2*p i:=by
      calc Ball.card ≤ ∑ i∈I,(B i).card:=Finset.card_biUnion_le
        _ = ∑ i∈I,2*p i:=Finset.sum_congr rfl fun i _=>hB_card i
    exact le_trans h1 (Nat.add_le_add_left h2 A.card)
  ·
    intro i him r hr x hxA y hyA hdiv
    by_contra hne_coord
    push Not at hne_coord
    rcases hne_coord with ⟨j₀,hij₀,hne_j₀⟩
    have hxK : castZ x∈K:=hfin_all.mem_toFinset.1 (Finset.mem_sdiff.1 hxA).1
    have hyK : castZ y∈K:=hfin_all.mem_toFinset.1 (Finset.mem_sdiff.1 hyA).1
    have hr_pos : 0< r:=lt_of_lt_of_le (hk_pos i) hr
    have hrR_pos : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr_pos
    let u : Fin d→ ℤ:=fun j=>(x j - y j)/(r : ℤ)
    have hu_eq : castZ u=((2 : ℝ)/(r : ℝ))•((1/2 : ℝ)•castZ (x - y)):=by
      ext j
      rcases hdiv j with ⟨q,hq⟩
      have hq' : u j= q:=by
        dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (ne_of_gt hr_pos))]
      rw [smul_smul];dsimp [castZ];rw [hq']
      simp only [Pi.sub_apply,Int.cast_sub]
      have hR : (x j : ℝ) - (y j : ℝ)=(r : ℝ)*(q : ℝ):=by exact_mod_cast hq
      field_simp [ne_of_gt hrR_pos];linarith
    have hu_j₀_ne : u j₀≠0:=by
      rcases hdiv j₀ with ⟨q,hq⟩
      have hq' : u j₀ = q:=by
        dsimp [u];rw [hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (ne_of_gt hr_pos))]
      rw [hq'];intro hq0;rw [hq0,mul_zero] at hq;exact hne_j₀ (by omega)
    have h2r_le : (2 : ℝ)/(r : ℝ)≤ successiveMin K (stdLat d) i:=by
      calc (2 : ℝ)/(r : ℝ)≤(2 : ℝ)/(k i : ℝ):=
            div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hk_pos i) (by exact_mod_cast hr)
        _≤ successiveMin K (stdLat d) i:=hk_inv i
    by_cases hy_neg : y = -x
    ·
      subst hy_neg
      have hdiv2x : ∀ j : Fin d,(r : ℤ)∣2*x j:=fun j=>by
        simpa [sub_neg_eq_add,two_mul] using hdiv j
      have hxj₀ : x j₀≠0:=by
        intro h0;apply hne_j₀;simp [h0]
      have hex_nz : ∃ j : Fin d,x j≠0:=⟨j₀,hxj₀⟩
      let S_nz : Finset (Fin d):=Finset.univ.filter (fun j=>x j≠0)
      have hS_ne : S_nz.Nonempty:=⟨j₀,Finset.mem_filter.2 ⟨Finset.mem_univ _,hxj₀⟩⟩
      let j_max : Fin d:=S_nz.max' hS_ne
      have hj_max_mem : x j_max≠0:=(Finset.mem_filter.1 (Finset.max'_mem S_nz hS_ne)).2
      have hj_max_hi : ∀ j : Fin d,j_max< j→ x j=0:=by
        intro j hj
        by_contra hne
        have hle:=Finset.le_max' S_nz j (Finset.mem_filter.2 ⟨Finset.mem_univ _,hne⟩)
        exact not_le_of_gt hj hle
      have hij_max : i≤ j_max:=
        le_trans hij₀ (Finset.le_max' S_nz j₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _,hxj₀⟩))
      have h2r_le_max : (2 : ℝ)/(r : ℝ)≤ successiveMin K (stdLat d) j_max:=
        le_trans h2r_le (successiveMin_mono hK hconv hne hsym hij_max)
      rcases lt_or_eq_of_le h2r_le_max with hlt|heq
      ·
        have hu_x : castZ u=((2 : ℝ)/(r : ℝ))•castZ x:=by
          have hx2 : x - -x=(2 : ℤ)•x:=by ext j;simp [two_mul]
          rw [hu_eq,hx2,castZ_smul,smul_smul,smul_smul]
          congr 1;ring
        have hu_int : castZ u∈interior (successiveMin K (stdLat d) j_max•K):=by
          rw [hu_x]
          exact hstrict_scale j_max ((2 : ℝ)/(r : ℝ)) (by positivity) hlt _ hxK
        have hu0 : u j_max=0:=hflag j_max u hu_int j_max le_rfl
        rcases hdiv2x j_max with ⟨q,hq⟩
        have hq' : u j_max= q:=by
          dsimp [u]
          have h2x : x j_max - -x j_max=2*x j_max:=by ring
          rw [h2x,hq,Int.mul_ediv_cancel_left _ (by exact_mod_cast (ne_of_gt hr_pos))]
        rw [hq'] at hu0;rw [hu0,mul_zero] at hq
        exact hj_max_mem (by omega)
      ·
        have hj_max_le_m : j_max≤ m:=by
          by_contra hgt
          have hm_lt : m< j_max:=not_le.1 hgt
          have hlt:=lt_of_le_of_lt (le_trans h2r_le (successiveMin_mono hK hconv hne hsym him))
            (hm_top j_max hm_lt)
          linarith
        have hkm_eq : k j_max= r:=by
          have hdiv_eq : 2/successiveMin K (stdLat d) j_max=(r : ℝ):=by
            rw [← heq];field_simp [ne_of_gt hrR_pos]
          dsimp [k]
          rw [hdiv_eq,Int.ceil_natCast,Int.toNat_natCast]
        have hxB : x∈B j_max:=by
          rw [Finset.mem_filter]
          refine ⟨(Finset.mem_sdiff.1 hxA).1,hj_max_hi,hj_max_mem,?_⟩
          rw [hkm_eq];exact hdiv2x
        exact (Finset.mem_sdiff.1 hxA).2 (Finset.mem_biUnion.2
          ⟨j_max,Finset.mem_filter.2 ⟨Finset.mem_univ _,hj_max_le_m⟩,hxB⟩)
    ·
      have hneg_yK : castZ (-y)∈K:=by rw [castZ_neg];exact hsym _ hyK
      have hmid_int : (1/2 : ℝ)•castZ (x - y)∈interior K:=by
        have h1 : (1/2 : ℝ)•castZ x+(1/2 : ℝ)•castZ (-y)∈interior K:=
          hsc hxK hneg_yK (fun h=>hy_neg (neg_eq_iff_eq_neg.1 (castZ_injective h).symm))
            (by norm_num) (by norm_num) (by norm_num)
        convert h1 using 1
        rw [castZ_sub,castZ_neg,smul_sub,smul_neg,sub_eq_add_neg]
      have hu_int : castZ u∈interior (successiveMin K (stdLat d) i•K):=by
        rw [hu_eq]
        exact hint_scale i ((2 : ℝ)/(r : ℝ)) (div_pos (by norm_num) hrR_pos) h2r_le _ hmid_int
      exact hu_j₀_ne (hflag i u hu_int j₀ hij₀)
  ·
    let Ieq:=Finset.univ.filter (fun i : Fin d=>i≤ m∧k i= k m)
    have hdisj_AB : ∀ i∈Ieq,Disjoint (A.image (modK m)) ((B i).image (modK m)):=by
      intro i hi
      have hi':=Finset.mem_filter.1 hi
      rw [Finset.disjoint_left]
      intro c hcA hcB
      rcases Finset.mem_image.1 hcA with ⟨w,hwA,rfl⟩
      rcases Finset.mem_image.1 hcB with ⟨z,hzB,hmod⟩
      have hwK : w∈Kfin:=(Finset.mem_sdiff.1 hwA).1
      have hcong : ∀ j : Fin d,(k i : ℤ)∣w j - z j:=fun j=>by
        rw [hi'.2.2,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
        exact (congrFun hmod j).symm
      rcases hB_rigid i z hzB w hwK hcong with rfl|rfl
      · exact (Finset.mem_sdiff.1 hwA).2 (Finset.mem_biUnion.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi'.2.1⟩,hzB⟩)
      · have hnzB : -z∈B i:=by
          rw [Finset.mem_filter,hfin_all.mem_toFinset] at hzB ⊢
          exact ⟨show castZ (-z)∈K by rw [castZ_neg];exact hsym _ hzB.1,
            fun j hj=>by simp [hzB.2.1 j hj],by simp [hzB.2.2.1],
            fun j=>by simpa [mul_neg] using dvd_neg.2 (hzB.2.2.2 j)⟩
        exact (Finset.mem_sdiff.1 hwA).2 (Finset.mem_biUnion.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi'.2.1⟩,hnzB⟩)
    have hdisj_BB : Set.PairwiseDisjoint (Ieq : Set (Fin d)) (fun i=>(B i).image (modK m)):=by
      intro i₁ hi₁ i₂ hi₂ hne
      have h1:=(Finset.mem_filter.1 hi₁).2
      have h2:=(Finset.mem_filter.1 hi₂).2
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases Finset.mem_image.1 hc1 with ⟨z₁,hz₁,rfl⟩
      rcases Finset.mem_image.1 hc2 with ⟨z₂,hz₂,hmod⟩
      have hcong : ∀ j : Fin d,(k i₁ : ℤ)∣z₂ j - z₁ j:=fun j=>by
        rw [h1.2,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
        exact congrFun hmod j
      have hz₂K : z₂∈Kfin:=(Finset.mem_filter.1 hz₂).1
      rcases hB_rigid i₁ z₁ hz₁ z₂ hz₂K hcong with rfl|rfl
      · have hhi1:=(Finset.mem_filter.1 hz₁).2.1
        have hnz1:=(Finset.mem_filter.1 hz₁).2.2.1
        have hhi2:=(Finset.mem_filter.1 hz₂).2.1
        have hnz2:=(Finset.mem_filter.1 hz₂).2.2.1
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · exact hnz2 (hhi1 i₂ hlt)
        · exact hnz1 (hhi2 i₁ hgt)
      · have hhi1:=(Finset.mem_filter.1 hz₁).2.1
        have hnz1:=(Finset.mem_filter.1 hz₁).2.2.1
        have hhi2:=(Finset.mem_filter.1 hz₂).2.1
        have hnz2:=(Finset.mem_filter.1 hz₂).2.2.1
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · exact hnz2 (by simp [hhi1 i₂ hlt])
        · exact hnz1 (by have := hhi2 i₁ hgt;simp at this;exact this)
    have hcard_eq : ∀ i∈Ieq,((B i).image (modK m)).card= p i:=by
      intro i hi
      have hki : k i= k m:=(Finset.mem_filter.1 hi).2.2
      dsimp [p]
      have heq_rel : ∀ z₁∈B i,∀ z₂∈B i,modK m z₁ = modK m z₂↔modK i z₁ = modK i z₂ := by
        intro z₁ _ z₂ _
        constructor <;> intro h <;> ext j <;>
          (have hd : (k m : ℤ)∣z₁ j - z₂ j↔(k i : ℤ)∣z₁ j - z₂ j:=by rw [hki])
        · rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,← hd,
            ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
          exact congrFun h j
        · rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,hd,
            ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
          exact congrFun h j
      have hcard_m:=Finset.card_eq_sum_card_image (modK m) (B i)
      have hcard_i:=Finset.card_eq_sum_card_image (modK i) (B i)
      refine Finset.card_bij
        (fun c hc=>modK i (Classical.choose (Finset.mem_image.1 hc)))
        (fun c hc=>Finset.mem_image_of_mem _ (Classical.choose_spec (Finset.mem_image.1 hc)).1)
        (fun c₁ hc₁ c₂ hc₂ heq => ?_)
        (fun c hc => ?_)
      · have h1:=Classical.choose_spec (Finset.mem_image.1 hc₁)
        have h2:=Classical.choose_spec (Finset.mem_image.1 hc₂)
        rw [← h1.2,← h2.2]
        exact (heq_rel _ h1.1 _ h2.1).2 heq
      · rcases Finset.mem_image.1 hc with ⟨z,hz,rfl⟩
        refine ⟨modK m z,Finset.mem_image_of_mem _ hz,?_⟩
        have h':=Classical.choose_spec (Finset.mem_image.1 (Finset.mem_image_of_mem (modK m) hz))
        exact (heq_rel _ h'.1 _ hz).1 h'.2
    have hdisj_all : Disjoint (A.image (modK m)) (Ieq.biUnion (fun i=>(B i).image (modK m))):=by
      rw [Finset.disjoint_biUnion_right]
      exact hdisj_AB
    have : NeZero (k m):=⟨by have := hk_pos m;omega⟩
    have hle:=Finset.card_le_univ (A.image (modK m)∪Ieq.biUnion (fun i=>(B i).image (modK m)))
    rw [Finset.card_union_of_disjoint hdisj_all,Finset.card_biUnion hdisj_BB] at hle
    have hsum_eq : ∑ i∈Ieq,((B i).image (modK m)).card = ∑ i∈Ieq,p i:=
      Finset.sum_congr rfl hcard_eq
    rw [hsum_eq] at hle
    have hcard_univ : Fintype.card (Fin d→ ZMod (k m))=(k m)^d:=by
      rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    rw [hcard_univ] at hle
    exact hle
end OMA.P
namespace OMA.P
open scoped BigOperators Pointwise
open Set MeasureTheory OMA.S_arxiv_2603_00007 OMA.R_arxiv_2603_00007_R1
def diagSqueeze {d : ℕ} (j : ℕ) (θ : ℝ) : Space d →ₗ[ℝ] Space d where
  toFun x i:=if i.val< j then θ * x i else x i
  map_add' x y:=by ext i;by_cases h : i.val< j <;> simp [h,mul_add]
  map_smul' c x:=by ext i;by_cases h : i.val< j <;> simp [h];ring
lemma det_diagSqueeze {d : ℕ} {j : ℕ} (hj : j≤ d) (θ : ℝ) :
    LinearMap.det (diagSqueeze (d:=d) j θ) = θ ^ j:=by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin d))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
      (diagSqueeze j θ)= Matrix.diagonal (fun i : Fin d=>if i.val< j then θ else 1):=by
    ext r c
    simp only [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
      diagSqueeze,LinearMap.coe_mk,AddHom.coe_mk,Matrix.diagonal_apply]
    by_cases hrc : r= c
    · subst hrc;by_cases h : r.val< j <;> simp [h]
    · by_cases h : r.val< j <;> simp [h,hrc]
  rw [hmat,Matrix.det_diagonal]
  have hsplit : (Finset.univ : Finset (Fin d)) =
      Finset.univ.filter (fun i : Fin d=>i.val< j) ∪
      Finset.univ.filter (fun i : Fin d => ¬ i.val< j):=by
    ext i;simp only [Finset.mem_univ,Finset.mem_union,Finset.mem_filter,true_and,true_iff]
    exact em _
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin d=>i.val< j))
      (Finset.univ.filter (fun i : Fin d => ¬ i.val< j)):=
    Finset.disjoint_filter.2 fun _ _ h1 h2=>h2 h1
  rw [hsplit,Finset.prod_union hdisj]
  have hp1 : ∏ i∈Finset.univ.filter (fun i : Fin d=>i.val< j),
      (if i.val< j then θ else 1) = θ ^ j:=by
    have hcongr : ∏ i∈Finset.univ.filter (fun i : Fin d=>i.val< j),
        (if i.val< j then θ else 1) =
        ∏ _i∈Finset.univ.filter (fun i : Fin d=>i.val< j),θ :=
      Finset.prod_congr rfl fun i hi=>by simp [(Finset.mem_filter.1 hi).2]
    rw [hcongr,Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin d=>i.val< j)).card= j:=by
      refine (Finset.card_bij
        (fun i (hi : i∈Finset.univ.filter (fun i : Fin d=>i.val< j))=>
          (⟨i.val,(Finset.mem_filter.1 hi).2⟩ : Fin j))
        (fun _ _=>Finset.mem_univ _)
        (fun a _ b _ h=>Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _=>⟨⟨b.val,by omega⟩,Finset.mem_filter.2 ⟨Finset.mem_univ _,b.isLt⟩,rfl⟩)).trans
        (Finset.card_fin j)
    exact hcard
  have hp2 : ∏ i∈Finset.univ.filter (fun i : Fin d => ¬ i.val< j),
      (if i.val< j then θ else 1)=1:=
    Finset.prod_eq_one fun i hi=>by simp [(Finset.mem_filter.1 hi).2]
  rw [hp1,hp2,mul_one]
lemma measurable_squeezing_coord {d j : ℕ} (hj : j≤ d) {C A : Set (Space d)}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hA_meas : MeasurableSet A) (hA_sub : A⊆C)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) :
    ∃ A' : Set (Space d),
      MeasurableSet A' ∧
      A'⊆C ∧
      volume A'= ENNReal.ofReal (θ ^ j)*volume A ∧
      ∀ x∈A',∀ y∈A',(∀ i : Fin d,j≤ i.val→ x i= y i) →
        ∃ a∈A,∃ b∈A,x - y = θ•(a - b):=by
  have : Nonempty (Fin j → ℚ):=⟨0⟩
  obtain ⟨q,hq_surj⟩:=exists_surjective_nat (Fin j → ℚ)
  let liftQ : ℕ→ Space d→ Space d:=fun n x i=>
    if h : i.val< j then (q n ⟨i.val,h⟩ : ℝ) else x i
  have hliftQ_cont : ∀ n : ℕ,Continuous (liftQ n):=fun n=>
    continuous_pi fun i=>by
      by_cases h : i.val< j
      · simpa [liftQ,h] using continuous_const
      · simpa [liftQ,h] using continuous_apply i
  let U : ℕ→ Set (Space d):=fun n=>liftQ n ⁻¹' C
  have hU_open : ∀ n : ℕ,IsOpen (U n):=fun n=>hC_open.preimage (hliftQ_cont n)
  have hU_meas : ∀ n : ℕ,MeasurableSet (U n):=fun n=>(hU_open n).measurableSet
  let E : ℕ→ Set (Space d):=fun n=>U n \ ⋃ m< n,U m
  have hE_meas : ∀ n : ℕ,MeasurableSet (E n):=fun n=>
    (hU_meas n).diff (MeasurableSet.biUnion (to_countable _) fun m _=>hU_meas m)
  have hE_disj : Pairwise (Function.onFun Disjoint E):=by
    intro m n hmn
    rw [Function.onFun,Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt|hgt
    · exact hxn.2 (Set.mem_biUnion hlt hxm.1)
    · exact hxm.2 (Set.mem_biUnion hgt hxn.1)
  have hC_sub_U : C⊆⋃ n : ℕ,U n:=by
    intro x hxC
    let merge : (Fin j→ ℝ)→ Space d:=fun v i=>
      if h : i.val< j then v ⟨i.val,h⟩ else x i
    have hmerge_cont : Continuous merge:=
      continuous_pi fun i=>by
        by_cases h : i.val< j
        · simpa [merge,h] using continuous_apply (⟨i.val,h⟩ : Fin j)
        · simpa [merge,h] using continuous_const
    have hopen_v : IsOpen (merge ⁻¹' C):=hC_open.preimage hmerge_cont
    have hhead_mem : (fun r : Fin j=>x ⟨r.val,by omega⟩)∈merge ⁻¹' C:=by
      have heq : merge (fun r : Fin j=>x ⟨r.val,by omega⟩)= x:=by
        ext i;by_cases h : i.val< j <;> simp [merge,h]
      simpa [heq] using hxC
    rcases Metric.isOpen_iff.1 hopen_v _ hhead_mem with ⟨ε,hε,hball⟩
    have hrat : ∀ r : Fin j,∃ p : ℚ,|(p : ℝ) - x ⟨r.val,by omega⟩| < ε := fun r=>by
      rcases exists_rat_btwn (show x ⟨r.val,by omega⟩ - ε < x ⟨r.val,by omega⟩ + ε by linarith) with ⟨p,hp1,hp2⟩
      exact ⟨p,abs_sub_lt_iff.2 ⟨by linarith,by linarith⟩⟩
    choose p hp using hrat
    rcases hq_surj p with ⟨n,hn⟩
    refine Set.mem_iUnion.2 ⟨n,?_⟩
    have hmem_ball : (fun r : Fin j=>(q n r : ℝ))∈Metric.ball (fun r : Fin j=>x ⟨r.val,by omega⟩) ε := by
      rw [Metric.mem_ball,dist_pi_lt_iff hε]
      intro r
      rw [hn,Real.dist_eq]
      exact hp r
    have hmem_C:=hball hmem_ball
    have hEq : liftQ n x= merge (fun r : Fin j=>(q n r : ℝ)):=by
      ext i;by_cases h : i.val< j <;> simp [liftQ,merge,h]
    change liftQ n x∈C
    rw [hEq]
    exact hmem_C
  have hA_sub_E : A⊆⋃ n : ℕ,E n:=by
    intro x hxA
    have hxU : x∈⋃ n : ℕ,U n:=hC_sub_U (hA_sub hxA)
    have hex : ∃ n : ℕ,x∈U n:=Set.mem_iUnion.1 hxU
    classical
    let n₀ := Nat.find hex
    exact Set.mem_iUnion.2 ⟨n₀,Nat.find_spec hex,fun h=>by
      rcases Set.mem_iUnion₂.1 h with ⟨m,hmlt,hxm⟩
      exact Nat.find_min hex hmlt hxm⟩
  let vQ : ℕ→ Space d:=fun n i=>if h : i.val< j then (1 - θ)*(q n ⟨i.val,h⟩ : ℝ) else 0
  let L : Space d →ₗ[ℝ] Space d:=diagSqueeze j θ
  let T : ℕ→ Space d→ Space d:=fun n x=>vQ n+L x
  have hT_eq : ∀ n x,T n x=(1 - θ)•liftQ n x + θ•x:=by
    intro n x;ext i
    by_cases h : i.val< j
    · simp [T,vQ,L,diagSqueeze,liftQ,h]
    · simp [T,vQ,L,diagSqueeze,liftQ,h];ring
  have hT_tail : ∀ n x (i : Fin d),j≤ i.val→ T n x i= x i:=by
    intro n x i hi
    have hnot : ¬ i.val< j:=by omega
    simp [T,vQ,L,diagSqueeze,hnot]
  have hT_E : ∀ n x,x∈E n→ T n x∈E n:=by
    intro n x hxE
    have hU_tail : ∀ m y₁ y₂,(∀ i : Fin d,j≤ i.val→ y₁ i= y₂ i)→(y₁∈U m↔y₂∈U m):=by
      intro m y₁ y₂ htail
      have hlift : liftQ m y₁ = liftQ m y₂ := by
        ext i;by_cases h : i.val< j
        · simp [liftQ,h]
        · simp [liftQ,h,htail i (by omega)]
      simp [U,hlift]
    refine ⟨(hU_tail n (T n x) x (hT_tail n x)).2 hxE.1,fun h=>hxE.2 ?_⟩
    rcases Set.mem_iUnion₂.1 h with ⟨m,hmlt,hm⟩
    exact Set.mem_biUnion hmlt ((hU_tail m (T n x) x (hT_tail n x)).1 hm)
  have hL_det : LinearMap.det L≠0:=by
    rw [det_diagSqueeze hj];exact pow_ne_zero j (ne_of_gt hθ_pos)
  let eL : Space d ≃L[ℝ] Space d:=(L.equivOfDetNeZero hL_det).toContinuousLinearEquiv
  let eT : ℕ→ Space d ≃ₜ Space d:=fun n=>eL.toHomeomorph.trans (Homeomorph.addLeft (vQ n))
  have heT_apply : ∀ n x,eT n x= T n x:=fun n x=>rfl
  let piece : ℕ→ Set (Space d):=fun n=>T n '' (A∩E n)
  let A' : Set (Space d) := ⋃ n : ℕ,piece n
  have hpiece_meas : ∀ n : ℕ,MeasurableSet (piece n):=fun n=>by
    have h1 : piece n= eT n '' (A∩E n):=rfl
    rw [h1]
    exact (eT n).toMeasurableEquiv.measurableSet_image.2 (hA_meas.inter (hE_meas n))
  have hpiece_sub_E : ∀ n : ℕ,piece n⊆E n:=by
    rintro n _ ⟨x,⟨_,hxE⟩,rfl⟩
    exact hT_E n x hxE
  have hpiece_disj : Pairwise (Function.onFun Disjoint piece):=fun m n hmn=>
    (hE_disj hmn).mono (hpiece_sub_E m) (hpiece_sub_E n)
  refine ⟨A',MeasurableSet.iUnion hpiece_meas,?_,?_,?_⟩
  ·
    rintro _ ⟨_,⟨n,rfl⟩,x,⟨hxA,hxE⟩,rfl⟩
    rw [hT_eq]
    exact hC_conv hxE.1 (hA_sub hxA) (sub_nonneg.2 hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
  ·
    rw [measure_iUnion hpiece_disj hpiece_meas]
    have hvol_piece : ∀ n : ℕ,volume (piece n)= ENNReal.ofReal (θ ^ j)*volume (A∩E n):=by
      intro n
      have himg : piece n=(fun y => -vQ n+y) ⁻¹' (L '' (A∩E n)):=by
        ext y
        simp only [piece,T,Set.mem_image,Set.mem_preimage]
        constructor
        · rintro ⟨x,hx,rfl⟩;exact ⟨x,hx,by abel⟩
        · rintro ⟨x,hx,hxy⟩;exact ⟨x,hx,by rw [eq_neg_add_iff_add_eq] at hxy;exact hxy⟩
      rw [himg,measure_preimage_add,Measure.addHaar_image_linearMap,det_diagSqueeze hj,
        abs_of_pos (pow_pos hθ_pos j)]
    simp_rw [hvol_piece]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [← measure_iUnion (fun m n hmn=>(hE_disj hmn).mono Set.inter_subset_right Set.inter_subset_right)
      (fun n=>hA_meas.inter (hE_meas n))]
    congr 1
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · rintro ⟨_,hxA,_⟩;exact hxA
    · intro hxA
      rcases Set.mem_iUnion.1 (hA_sub_E hxA) with ⟨n,hxn⟩
      exact ⟨n,hxA,hxn⟩
  ·
    intro x hxA' y hyA' htail
    rcases Set.mem_iUnion.1 hxA' with ⟨nx,a,⟨haA,haE⟩,rfl⟩
    rcases Set.mem_iUnion.1 hyA' with ⟨ny,b,⟨hbA,hbE⟩,rfl⟩
    have hnx_eq : nx= ny:=by
      by_contra hne
      have hU_tail : ∀ m y₁ y₂,(∀ i : Fin d,j≤ i.val→ y₁ i= y₂ i)→(y₁∈U m↔y₂∈U m):=by
        intro m y₁ y₂ ht
        have hlift : liftQ m y₁ = liftQ m y₂ := by
          ext i;by_cases h : i.val< j
          · simp [liftQ,h]
          · simp [liftQ,h,ht i (by omega)]
        simp [U,hlift]
      have hTny_in_Enx : T ny b∈E nx:=by
        have hTnx:=hT_E nx a haE
        refine ⟨(hU_tail nx _ _ htail).1 hTnx.1,fun h=>hTnx.2 ?_⟩
        rcases Set.mem_iUnion₂.1 h with ⟨m,hmlt,hm⟩
        exact Set.mem_biUnion hmlt ((hU_tail m _ _ htail).2 hm)
      exact Set.disjoint_left.1 (hE_disj hne) hTny_in_Enx (hT_E ny b hbE)
    subst hnx_eq
    refine ⟨a,haA,b,hbA,?_⟩
    ext i
    by_cases hi : i.val< j
    · change (vQ nx i+diagSqueeze j θ a i) - (vQ nx i+diagSqueeze j θ b i) = θ * (a i - b i)
      simp only [diagSqueeze,LinearMap.coe_mk,AddHom.coe_mk,hi,↓reduceIte]
      ring
    · have ha_eq_b : a i= b i:=by
        have h1:=htail i (by omega)
        rwa [hT_tail nx a i (by omega),hT_tail nx b i (by omega)] at h1
      change (vQ nx i+diagSqueeze j θ a i) - (vQ nx i+diagSqueeze j θ b i) = θ * (a i - b i)
      simp only [diagSqueeze,LinearMap.coe_mk,AddHom.coe_mk,hi,↓reduceIte,ha_eq_b,sub_self,mul_zero]
lemma iter_sqz {d : ℕ} (hd : 0< d) {C : Set (Space d)}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (μ : Fin d→ ℝ) (hμ_pos : ∀ i,0 < μ i) (hμ_mono : Monotone μ)
    (s : ℕ) (hs : 1≤ s) (hsd : s≤ d) :
    ∃ A : Set (Space d),
      MeasurableSet A ∧
      A⊆C ∧
      volume A= ENNReal.ofReal ((∏ i∈Finset.univ.filter (fun i : Fin d=>i.val< s),μ i) /
        (μ ⟨s - 1,by omega⟩)^s)*volume C ∧
      ∀ k : Fin d,k.val< s → ∀ x∈A,∀ y∈A,
        (∀ i : Fin d,k.val< i.val→ x i= y i) →
        ∃ a∈C,∃ b∈C,x - y=(μ k / μ ⟨s - 1,by omega⟩)•(a - b):=by
  suffices hgen : ∀ (s : ℕ) (hs : 1≤ s) (hsd : s≤ d) (A₀ : Set (Space d)),
      MeasurableSet A₀ → A₀⊆C →
      ∃ A : Set (Space d),
        MeasurableSet A ∧
        A⊆C ∧
        volume A= ENNReal.ofReal ((∏ i∈Finset.univ.filter (fun i : Fin d=>i.val< s),μ i) /
          (μ ⟨s - 1,by omega⟩)^s)*volume A₀ ∧
        ∀ k : Fin d,k.val< s → ∀ x∈A,∀ y∈A,
          (∀ i : Fin d,k.val< i.val→ x i= y i) →
          ∃ a∈C,∃ b∈C,x - y=(μ k / μ ⟨s - 1,by omega⟩)•(a - b) by
    exact hgen s hs hsd C hC_open.measurableSet Subset.rfl
  intro s
  induction s with
  | zero=>intro hs;omega
  | succ m ih=>
    intro _ hsd A₀ hA₀_meas hA₀_sub
    by_cases hm0 : m=0
    · subst hm0
      refine ⟨A₀,hA₀_meas,hA₀_sub,?_,?_⟩
      · have hflt : Finset.univ.filter (fun i : Fin d=>i.val<1)={⟨0,hd⟩}:=by
          ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,
            Fin.ext_iff];omega
        rw [hflt,Finset.prod_singleton,pow_one,div_self (ne_of_gt (hμ_pos ⟨0,hd⟩)),
          ENNReal.ofReal_one,one_mul]
      · intro k hk x hx y hy _
        have hk0 : k=⟨0,hd⟩:=Fin.ext (by dsimp only;omega)
        rw [hk0,div_self (ne_of_gt (hμ_pos _))]
        exact ⟨x,hA₀_sub hx,y,hA₀_sub hy,(one_smul ℝ (x - y)).symm⟩
    · have hm1 : 1≤ m:=by omega
      have hmd : m≤ d:=by omega
      let θ : ℝ := μ ⟨m - 1,by omega⟩ / μ ⟨m,by omega⟩
      have hθ_pos : 0 < θ := div_pos (hμ_pos _) (hμ_pos _)
      have hθ_le : θ ≤ 1:=(div_le_one (hμ_pos _)).2
        (hμ_mono (show (⟨m - 1,by omega⟩ : Fin d)≤⟨m,by omega⟩ by change m - 1≤ m;omega))
      obtain ⟨A_prev,hAp_meas,hAp_sub,hAp_vol,hAp_diff⟩:=ih hm1 hmd A₀ hA₀_meas hA₀_sub
      obtain ⟨A,hA_meas,hA_sub,hA_vol,hA_diff⟩:=
        measurable_squeezing_coord hmd hC_open hC_conv hAp_meas hAp_sub hθ_pos hθ_le
      refine ⟨A,hA_meas,hA_sub,?_,?_⟩
      · rw [hA_vol,hAp_vol,← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hθ_pos.le m)]
        congr 2
        have hflt : Finset.univ.filter (fun i : Fin d=>i.val< m+1) =
            insert ⟨m,by omega⟩ (Finset.univ.filter (fun i : Fin d=>i.val< m)):=by
          ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
            Fin.ext_iff];omega
        have hnotmem : (⟨m,by omega⟩ : Fin d)∉Finset.univ.filter (fun i : Fin d=>i.val< m):=by
          simp
        rw [hflt,Finset.prod_insert hnotmem]
        have hm1_ne : μ ⟨m - 1,by omega⟩≠0:=ne_of_gt (hμ_pos _)
        have hm_ne : μ ⟨m,by omega⟩≠0:=ne_of_gt (hμ_pos _)
        dsimp [θ]
        rw [div_pow,pow_succ]
        field_simp [hm1_ne,hm_ne]
      · intro k hk x hx y hy htail
        by_cases hkm : k.val= m
        · have hkeq : k=⟨m+1 - 1,by omega⟩:=Fin.ext (by dsimp only;omega)
          rw [hkeq,div_self (ne_of_gt (hμ_pos _))]
          exact ⟨x,hA_sub hx,y,hA_sub hy,(one_smul ℝ (x - y)).symm⟩
        · have hklt : k.val< m:=by omega
          have htail_m : ∀ i : Fin d,m≤ i.val→ x i= y i:=fun i hi=>htail i (by omega)
          obtain ⟨a₁,ha₁,b₁,hb₁,hab₁⟩:=hA_diff x hx y hy htail_m
          have htail₁ : ∀ i : Fin d,k.val< i.val→ a₁ i= b₁ i:=by
            intro i hi
            have h0 : (x - y) i=0:=sub_eq_zero.2 (htail i hi)
            rw [hab₁,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at h0
            exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (ne_of_gt hθ_pos))
          obtain ⟨c,hc,e,he,hce⟩:=hAp_diff k hklt a₁ ha₁ b₁ hb₁ htail₁
          refine ⟨c,hc,e,he,?_⟩
          rw [hab₁,hce,smul_smul]
          congr 1
          dsimp [θ]
          field_simp [ne_of_gt (hμ_pos ⟨m - 1,by omega⟩),ne_of_gt (hμ_pos ⟨m,by omega⟩)]
lemma card_mul_volume_eq_volume_biUnion_add {d : ℕ} {A : Set (Space d)}
    (hA_meas : MeasurableSet A)
    (hdisj : ∀ a∈A,∀ b∈A,a - b∈lattice (LinearEquiv.refl ℝ (Space d))→ a= b)
    (X : Finset (Space d)) (hX : ∀ x∈X,x∈lattice (LinearEquiv.refl ℝ (Space d))) :
    (X.card : ENNReal)*volume A= volume (⋃ x∈X,(fun a=>x+a) '' A):=by
  have hpair : PairwiseDisjoint (X : Set (Space d)) (fun x=>(fun a=>x+a) '' A):=by
    intro x hx y hy hxy
    rw [Function.onFun,Set.disjoint_left]
    rintro _ ⟨a,haA,rfl⟩ ⟨b,hbA,hab⟩
    have hdiff : b - a= x - y:=by
      have h1 : y+b= x+a:=hab
      calc b - a=(y+b) - (y+a):=by abel
        _=(x+a) - (y+a):=by rw [h1]
        _= x - y:=by abel
    have hlat : b - a∈lattice (LinearEquiv.refl ℝ (Space d)):=by
      rw [hdiff]
      rcases hX x hx with ⟨zx,hzx⟩
      rcases hX y hy with ⟨zy,hzy⟩
      refine ⟨zx - zy,?_⟩
      rw [← hzx,← hzy]
      ext i;simp
    have hba:=hdisj b hbA a haA hlat
    apply hxy
    rw [hba,sub_self] at hdiff
    exact sub_eq_zero.1 hdiff.symm
  have hmeas_tr : ∀ x∈X,MeasurableSet ((fun a=>x+a) '' A):=fun x _=>
    (Homeomorph.addLeft x).toMeasurableEquiv.measurableSet_image.2 hA_meas
  rw [measure_biUnion_finset hpair hmeas_tr]
  have htr_vol : ∀ x∈X,volume ((fun a=>x+a) '' A)= volume A:=fun x _=>by
    have himg : (fun a=>x+a) '' A=(fun y => -x+y) ⁻¹' A:=by
      ext y;simp only [Set.mem_image,Set.mem_preimage]
      exact ⟨fun ⟨a,ha,hay⟩=>by rwa [← hay,neg_add_cancel_left],
        fun hy=>⟨-x+y,hy,add_neg_cancel_left x y⟩⟩
    rw [himg,measure_preimage_add]
  rw [Finset.sum_congr rfl htr_vol,Finset.sum_const,nsmul_eq_mul]
lemma volume_pos_and_ne_top_of_compact_nonempty_interior {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hne : (interior K).Nonempty) :
    0< volume K∧volume K≠⊤ := by
  refine ⟨lt_of_lt_of_le (isOpen_interior.measure_pos volume hne) (measure_mono interior_subset),
    hK.measure_lt_top.ne⟩
lemma volume_interior_eq_volume_of_convex {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K) :
    volume (interior K)= volume K:=by
  apply le_antisymm (measure_mono interior_subset)
  have h0int : (0 : Space d)∈interior K:=zero_mem_interior_of_symm hconv hne hsym
  have hfin : volume K≠⊤ := hK.measure_lt_top.ne
  have hr_le : ∀ r : ℝ,0< r→ r<1→ ENNReal.ofReal (r^d)*volume K≤ volume (interior K):=by
    intro r hr0 hr1
    have hsub : r•K⊆interior K:=by
      rintro _ ⟨x,hxK,rfl⟩
      let t : ℝ:=1 - r
      have ht : t∈Set.Ioc (0 : ℝ) 1:=⟨by dsimp [t];linarith,by dsimp [t];linarith⟩
      have hmem:=hconv.add_smul_sub_mem_interior hxK h0int ht
      have heq : x+t•((0 : Space d) - x)= r•x:=by
        dsimp [t];simp only [zero_sub,smul_neg,sub_smul,one_smul];abel
      rwa [heq] at hmem
    calc ENNReal.ofReal (r^d)*volume K
        = ENNReal.ofReal |r^d| * volume K:=by rw [abs_of_pos (pow_pos hr0 d)]
      _= volume (r•K):=by
          rw [Measure.addHaar_smul,Module.finrank_fin_fun,abs_pow,abs_of_pos hr0]
      _≤ volume (interior K):=measure_mono hsub
  rw [← ENNReal.ofReal_toReal hfin,← ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono interior_subset) hK.measure_lt_top).ne]
  apply ENNReal.ofReal_le_ofReal
  by_contra hlt
  push Not at hlt
  set vK:=(volume K).toReal
  set vI:=(volume (interior K)).toReal
  have hvK_pos : 0< vK:=ENNReal.toReal_pos (volume_pos_and_ne_top_of_compact_nonempty_interior hK hne).1.ne' hfin
  have hcont : Filter.Tendsto (fun r : ℝ=>r^d*vK) (nhdsWithin 1 (Iio 1)) (nhds (1^d*vK)):=
    ((continuous_pow d).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [one_pow,one_mul] at hcont
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1),vI< r^d*vK:=hcont.eventually (Ioi_mem_nhds hlt)
  have hev2 : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1),r<1:=self_mem_nhdsWithin
  have hev3 : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1),(0 : ℝ)< r:=
    nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
  rcases (hev.and (hev2.and hev3)).exists with ⟨r,hgt,hr1,hr0⟩
  have hle_enn:=hr_le r hr0 hr1
  have hle_real : r^d*vK≤ vI:=by
    have := ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono interior_subset) hK.measure_lt_top).ne hle_enn
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr0.le d)] at this
    exact this
  linarith
theorem toin_iso {d : ℕ} (hd : 0< d) {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hflag : ∀ i : Fin d,∀ z : Fin d→ ℤ,
      (fun r=>(z r : ℝ))∈interior (successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i•K) →
      ∀ j : Fin d,i≤ j→ z j=0)
    (μ : Fin d→ ℝ) (hμ_pos : ∀ i,0 < μ i) (hμ_mono : Monotone μ)
    (hμ_le : ∀ i,μ i≤ successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i) :
    ((K∩lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℝ) ≤
      (2 : ℝ)^d*(1 + μ ⟨d - 1,by omega⟩/2)^d / ∏ i : Fin d,μ i:=by
  let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
  have h0int : (0 : Space d)∈interior K:=zero_mem_interior_of_symm hconv hne hsym
  let μd : ℝ := μ ⟨d - 1,by omega⟩
  have hμd_pos : 0 < μd:=hμ_pos _
  let C : Set (Space d):=(μd/2)•interior K
  have hC_open : IsOpen C:=
    (Homeomorph.smulOfNeZero (μd/2) (ne_of_gt (div_pos hμd_pos (by norm_num)))).isOpenMap _ isOpen_interior
  have hC_conv : Convex ℝ C:=hconv.interior.smul _
  obtain ⟨A,hA_meas,hA_sub,hA_vol,hA_diff⟩:=
    iter_sqz hd hC_open hC_conv μ hμ_pos hμ_mono d hd le_rfl
  have hA_disj : ∀ a∈A,∀ b∈A,a - b∈L₀ → a= b:=by
    intro a ha b hb hlat
    rcases hlat with ⟨z,hz⟩
    by_contra hne_ab
    have hz_ne0 : z≠0:=by
      intro h0;apply hne_ab
      have : a - b=0:=by rw [← hz,h0];ext i;simp
      exact sub_eq_zero.1 this
    let Snz : Finset (Fin d):=Finset.univ.filter (fun i=>z i≠0)
    have hSnz_ne : Snz.Nonempty:=by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hz_ne0;ext i
      by_contra hi
      have : i∈Snz:=Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩
      rw [hempty] at this;exact Finset.notMem_empty i this
    let k : Fin d:=Snz.max' hSnz_ne
    have hzk_ne : z k≠0:=(Finset.mem_filter.1 (Finset.max'_mem Snz hSnz_ne)).2
    have htail : ∀ i : Fin d,k.val< i.val→ a i= b i:=by
      intro i hi
      have hzi0 : z i=0:=by
        by_contra hne
        have hle:=Finset.le_max' Snz i (Finset.mem_filter.2 ⟨Finset.mem_univ _,hne⟩)
        exact not_le_of_gt hi hle
      have hsub : (a - b) i=0:=by rw [← hz];simp [hzi0]
      exact sub_eq_zero.1 hsub
    obtain ⟨c,hcC,e,heC,hce⟩:=hA_diff k k.isLt a ha b hb htail
    rcases hcC with ⟨xc,hxc,rfl⟩
    rcases heC with ⟨xe,hxe,rfl⟩
    have hneg_xe : -xe∈interior K:=by
      have hneg_eq : (- · : Space d→ Space d) ⁻¹' K= K:=by
        ext y;exact ⟨fun hy=>by simpa using hsym (-y) hy,fun hy=>by simpa using hsym y hy⟩
      have h1 : xe∈interior ((- · : Space d→ Space d) ⁻¹' K):=by rwa [hneg_eq]
      have h2:=preimage_interior_subset_interior_preimage continuous_neg
        (show -xe∈(- · : Space d→ Space d) ⁻¹' interior ((- · : Space d→ Space d) ⁻¹' K) by simpa using h1)
      simpa [Set.preimage_preimage] using h2
    have hmid_int : (1/2 : ℝ)•xc+(1/2 : ℝ)•(-xe)∈interior K:=
      hconv.interior hxc hneg_xe (by norm_num) (by norm_num) (by norm_num)
    have hsc_int : interior (successiveMin K L₀ k•K)= successiveMin K L₀ k•interior K:=
      interior_smul₀ (ne_of_gt (successiveMin_pos hK hconv hne hsym k)) K
    have hmem_int : (fun r=>(z r : ℝ))∈interior (successiveMin K L₀ k•K):=by
      have hz' : (fun r=>(z r : ℝ))= a - b:=hz
      rw [hz',hce,hsc_int]
      have hlk_pos:=successiveMin_pos hK hconv hne hsym k
      refine ⟨(μ k/successiveMin K L₀ k)•((1/2 : ℝ)•xc+(1/2 : ℝ)•(-xe)),?_,?_⟩
      · have h0le : 0 ≤ μ k/successiveMin K L₀ k:=div_nonneg (hμ_pos k).le hlk_pos.le
        have hle1 : μ k/successiveMin K L₀ k≤1:=(div_le_one hlk_pos).2 (hμ_le k)
        simpa using hconv.interior hmid_int h0int h0le (sub_nonneg.2 hle1) (add_sub_cancel _ _)
      · dsimp only
        rw [smul_smul,mul_div_cancel₀ _ (ne_of_gt hlk_pos)]
        ext i
        simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
        dsimp [μd]
        have hμd_ne : μ ⟨d - 1,by omega⟩≠0:=ne_of_gt hμd_pos
        field_simp [hμd_ne];ring
    exact hzk_ne (hflag k z hmem_int k le_rfl)
  have hfin : (K∩L₀).Finite:=bounded_inter_stdLattice_finite hK.isBounded
  let X : Finset (Space d):=hfin.toFinset
  have hpack:=card_mul_volume_eq_volume_biUnion_add hA_meas hA_disj X
    (fun x hx=>(hfin.mem_toFinset.1 hx).2)
  have hsub_dil : (⋃ x∈X,(fun a=>x+a) '' A)⊆(1 + μd/2)•K:=by
    rintro _ ⟨_,⟨x,rfl⟩,_,⟨hxX,rfl⟩,a,haA,rfl⟩
    have hxK : x∈K:=(hfin.mem_toFinset.1 hxX).1
    rcases hA_sub haA with ⟨y,hy_int,rfl⟩
    have hyK : y∈K:=interior_subset hy_int
    have hR_pos : 0<1 + μd/2:=by linarith
    refine ⟨(1/(1 + μd/2))•x+((μd/2)/(1 + μd/2))•y,?_,?_⟩
    · exact hconv hxK hyK (div_nonneg (by norm_num) hR_pos.le)
        (div_nonneg (by linarith) hR_pos.le) (by field_simp [ne_of_gt hR_pos])
    · dsimp only
      rw [smul_add,smul_smul,smul_smul,mul_one_div_cancel (ne_of_gt hR_pos),
        mul_div_cancel₀ _ (ne_of_gt hR_pos),one_smul]
  have hvol_le : (X.card : ENNReal)*volume A≤ volume ((1 + μd/2)•K):=by
    rw [hpack];exact measure_mono hsub_dil
  have hvolC : volume C= ENNReal.ofReal ((μd/2)^d)*volume K:=by
    dsimp [C]
    rw [Measure.addHaar_smul,Module.finrank_fin_fun,abs_pow,abs_of_pos (div_pos hμd_pos (by norm_num)),
      volume_interior_eq_volume_of_convex hK hconv hne hsym]
  have hvolA_eq : volume A= ENNReal.ofReal ((∏ i : Fin d,μ i)/2^d)*volume K:=by
    rw [hA_vol,hvolC,← mul_assoc,← ENNReal.ofReal_mul (div_nonneg
      (Finset.prod_nonneg fun i _=>(hμ_pos i).le) (pow_nonneg hμd_pos.le d))]
    congr 2
    have hflt : Finset.univ.filter (fun i : Fin d=>i.val< d)= Finset.univ:=by
      ext i;simp
    rw [hflt,div_pow]
    field_simp [ne_of_gt hμd_pos]
  have hvolR : volume ((1 + μd/2)•K)= ENNReal.ofReal ((1 + μd/2)^d)*volume K:=by
    rw [Measure.addHaar_smul,Module.finrank_fin_fun,abs_pow,abs_of_pos (by linarith)]
  rw [hvolA_eq,hvolR] at hvol_le
  have ⟨hvK_pos,hvK_fin⟩:=volume_pos_and_ne_top_of_compact_nonempty_interior hK hne
  have hle_coeff : (X.card : ENNReal)*ENNReal.ofReal ((∏ i : Fin d,μ i)/2^d) ≤
      ENNReal.ofReal ((1 + μd/2)^d):=by
    have h1 : ((X.card : ENNReal)*ENNReal.ofReal ((∏ i : Fin d,μ i)/2^d))*volume K ≤
        ENNReal.ofReal ((1 + μd/2)^d)*volume K:=by
      rwa [mul_assoc]
    exact (ENNReal.mul_le_mul_iff_left hvK_pos.ne' hvK_fin).1 h1
  have hprod_pos : 0 < ∏ i : Fin d,μ i:=Finset.prod_pos fun i _=>hμ_pos i
  have hreal : (X.card : ℝ)*((∏ i : Fin d,μ i)/2^d)≤(1 + μd/2)^d:=by
    have hto:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_coeff
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (div_nonneg hprod_pos.le (by positivity)),
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) d)] at hto
    exact hto
  rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [le_div_iff₀ hprod_pos]
  have h2d_pos : (0 : ℝ)<(2 : ℝ)^d:=by positivity
  have hmul:=mul_le_mul_of_nonneg_right hreal h2d_pos.le
  have hlhs : (X.card : ℝ)*((∏ i : Fin d,μ i)/2^d)*2^d=(X.card : ℝ) * ∏ i : Fin d,μ i:=by
    field_simp [ne_of_gt h2d_pos]
  linarith
lemma vol_vseg4 {K' : Set (Space 4)}
    (hK : IsCompact K') (hconv : Convex ℝ K') (hne : (interior K').Nonempty)
    (hsym : ∀ x∈K',-x∈K')
    {h : ℝ} (hh_pos : 0< h)
    (heh_mem : (Pi.single (3 : Fin 4) h : Space 4)∈K')
    (hheight : ∀ y∈K',|y 3| ≤ h)
    {R β : ℝ} (hR_pos : 0< R) (hβ_nn : 0 ≤ β) :
    let S : Set (Space 4):={z | ∃ y∈R•K',∃ t : ℝ,|t| ≤ β * h ∧
      (∀ i : Fin 3,z i.castSucc= y i.castSucc)∧z 3= y 3+t}
    volume S≤ ENNReal.ofReal (R^3*(R+4 * β))*volume K':=by
  intro S
  let e : Space 4 ≃ᵐ ℝ×Space 3:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4=>ℝ) 3
  have hmp : MeasurePreserving e volume (volume.prod volume):=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4=>ℝ) 3
  have he_symm_3 : ∀ (t : ℝ) (u : Space 3),e.symm (t,u) 3= t:=fun t u=>by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have he_symm_cast : ∀ (t : ℝ) (u : Space 3) (i : Fin 3),e.symm (t,u) i.castSucc= u i:=fun t u i=>by
    have hsucc : Fin.succAbove (3 : Fin 4) i= i.castSucc:=
      congrFun (Fin.succAbove_last (n:=3)) i
    rw [← hsucc]
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4=>ℝ) (3 : Fin 4) t u i
  let proj : Space 4→ Space 3:=fun x i=>x i.castSucc
  have hproj_cont : Continuous proj:=continuous_pi fun i=>continuous_apply i.castSucc
  let P : Set (Space 3):=proj '' K'
  have hP_comp : IsCompact P:=hK.image hproj_cont
  have hP_meas : MeasurableSet P:=hP_comp.isClosed.measurableSet
  let F : Space 3→ Set ℝ:=fun u=>{t : ℝ|e.symm (t,u)∈K'}
  have hvol_K' : volume K' = ∫⁻ u : Space 3,volume (F u) ∂volume:=by
    have h1 : volume K'=(volume.prod volume) (e '' K'):=by
      rw [← hmp.measure_preimage (e.measurableSet_image.2 hK.isClosed.measurableSet).nullMeasurableSet]
      congr 1;ext x;simp
    rw [h1,Measure.prod_apply_symm (e.measurableSet_image.2 hK.isClosed.measurableSet)]
    refine lintegral_congr fun u => ?_
    congr 1;ext t
    simp only [Set.mem_preimage,Set.mem_image,F,Set.mem_setOf_eq]
    constructor
    · rintro ⟨x,hx,hxe⟩
      have : x= e.symm (t,u):=by rw [← hxe,e.symm_apply_apply]
      rwa [← this]
    · intro ht
      exact ⟨e.symm (t,u),ht,e.apply_symm_apply _⟩
  have hcone : ENNReal.ofReal (2*h)*volume P≤4*volume K':=by
    have hfib_lb : ∀ (lam : ℝ),0< lam→ lam<1 → ∀ v∈lam•P,
        ENNReal.ofReal (2*(1 - lam)*h)≤ volume (F v):=by
      rintro lam hlam0 hlam1 _ ⟨u,⟨x,hxK,rfl⟩,rfl⟩
      have hneg_eh : -(Pi.single (3 : Fin 4) h : Space 4)∈K':=hsym _ heh_mem
      have htop : lam•x+(1 - lam)•(Pi.single (3 : Fin 4) h : Space 4)∈K':=
        hconv hxK heh_mem hlam0.le (sub_nonneg.2 hlam1.le) (by ring)
      have hbot : lam•x+(1 - lam)•(-(Pi.single (3 : Fin 4) h : Space 4))∈K':=
        hconv hxK hneg_eh hlam0.le (sub_nonneg.2 hlam1.le) (by ring)
      have hsub_Icc : Set.Icc (lam*x 3 - (1 - lam)*h) (lam*x 3+(1 - lam)*h)⊆F (lam•proj x):=by
        intro t ht
        have hlen : 0<2*(1 - lam)*h:=by nlinarith
        let α : ℝ:=(t - (lam*x 3 - (1 - lam)*h))/(2*(1 - lam)*h)
        have hα0 : 0 ≤ α := div_nonneg (by linarith [ht.1]) hlen.le
        have hα1 : α ≤ 1:=(div_le_one hlen).2 (by linarith [ht.2])
        have hpt : e.symm (t,lam•proj x) = α•(lam•x+(1 - lam)•Pi.single 3 h) +
            (1 - α)•(lam•x+(1 - lam)•(-Pi.single 3 h)):=by
          ext i
          fin_cases i
          · change (e.symm (t,lam•proj x)) (0 : Fin 3).castSucc= _
            rw [he_symm_cast];simp [proj];ring
          · change (e.symm (t,lam•proj x)) (1 : Fin 3).castSucc= _
            rw [he_symm_cast];simp [proj];ring
          · change (e.symm (t,lam•proj x)) (2 : Fin 3).castSucc= _
            rw [he_symm_cast];simp [proj];ring
          · change (e.symm (t,lam•proj x)) 3 =
              (α•(lam•x+(1 - lam)•(Pi.single (3 : Fin 4) h : Space 4)) +
                (1 - α)•(lam•x+(1 - lam)•-(Pi.single (3 : Fin 4) h : Space 4))) 3
            rw [he_symm_3];simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
              Pi.single_eq_same]
            dsimp [α];field_simp [ne_of_gt hh_pos,sub_ne_zero.2 hlam1.ne'];ring
        change e.symm (t,lam•proj x)∈K'
        rw [hpt]
        exact hconv htop hbot hα0 (sub_nonneg.2 hα1) (add_sub_cancel _ _)
      calc ENNReal.ofReal (2*(1 - lam)*h)
          = ENNReal.ofReal ((lam*x 3+(1 - lam)*h) - (lam*x 3 - (1 - lam)*h)):=by
            congr 1;ring
        _= volume (Set.Icc (lam*x 3 - (1 - lam)*h) (lam*x 3+(1 - lam)*h)):=by
            rw [Real.volume_Icc]
        _≤ volume (F (lam•proj x)):=measure_mono hsub_Icc
    have hF_le_2h : ∀ u : Space 3,volume (F u)≤ ENNReal.ofReal (2*h):=fun u=>by
      have hsub : F u⊆Set.Icc (-h) h:=fun t ht=>
        abs_le.1 (by simpa [he_symm_3] using hheight _ ht)
      calc volume (F u)≤ volume (Set.Icc (-h) h):=measure_mono hsub
        _= ENNReal.ofReal (2*h):=by rw [Real.volume_Icc];congr 1;ring
    have hF_fin : ∀ u : Space 3,volume (F u)≠⊤ := fun u=>
      (lt_of_le_of_lt (hF_le_2h u) ENNReal.ofReal_lt_top).ne
    let f : Space 3→ ℝ:=fun u=>(volume (F u)).toReal
    have hf_meas : Measurable (fun u=>volume (F u)):=by
      have hK_meas : MeasurableSet (e '' K'):=e.measurableSet_image.2 hK.isClosed.measurableSet
      have h1:=measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hK_meas
      convert h1 using 1
      ext u;congr 1;ext t
      simp only [Set.mem_preimage,Set.mem_image,F,Set.mem_setOf_eq]
      constructor
      · intro ht;exact ⟨e.symm (t,u),ht,e.apply_symm_apply _⟩
      · rintro ⟨x,hx,hxe⟩;rw [show e.symm (t,u)= x by rw [← hxe,e.symm_apply_apply]];exact hx
    have hvol_eq_f : volume K' = ∫⁻ u : Space 3,ENNReal.ofReal (f u) ∂volume:=by
      rw [hvol_K']
      exact lintegral_congr fun u=>(ENNReal.ofReal_toReal (hF_fin u)).symm
    rw [hvol_eq_f,lintegral_eq_lintegral_meas_le volume (Filter.Eventually.of_forall fun u=>ENNReal.toReal_nonneg)
      hf_meas.ennreal_toReal.aemeasurable]
    have hsub_int : ∫⁻ y in Ioo 0 (2*h),ENNReal.ofReal ((1 - y/(2*h))^3)*volume P ≤
        ∫⁻ y in Ioi 0,volume {u : Space 3|y≤ f u}:=by
      calc ∫⁻ y in Ioo 0 (2*h),ENNReal.ofReal ((1 - y/(2*h))^3)*volume P
          ≤ ∫⁻ y in Ioo 0 (2*h),volume {u : Space 3|y≤ f u}:=by
            refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
            let lam : ℝ:=1 - y/(2*h)
            have hlam0 : 0< lam:=by
              dsimp [lam];rw [sub_pos,div_lt_one (by linarith)];exact hy.2
            have hlam1 : lam<1:=by
              dsimp [lam];linarith [div_pos hy.1 (show (0 : ℝ)<2*h by linarith)]
            have hsub : lam•P⊆{u : Space 3|y≤ f u}:=by
              intro v hv
              have hlb:=hfib_lb lam hlam0 hlam1 v hv
              have h2 : 2*(1 - lam)*h= y:=by dsimp [lam];field_simp [ne_of_gt hh_pos];ring
              rw [h2] at hlb
              have := ENNReal.toReal_mono (hF_fin v) hlb
              rwa [ENNReal.toReal_ofReal hy.1.le] at this
            calc ENNReal.ofReal ((1 - y/(2*h))^3)*volume P
                = volume (lam•P):=by
                  rw [Measure.addHaar_smul,Module.finrank_fin_fun,abs_pow,abs_of_pos hlam0]
              _≤ volume {u : Space 3|y≤ f u}:=measure_mono hsub
        _ ≤ ∫⁻ y in Ioi 0,volume {u : Space 3|y≤ f u}:=
            lintegral_mono_set (fun y hy=>hy.1)
    have hint_val : ∫⁻ y in Ioo 0 (2*h),ENNReal.ofReal ((1 - y/(2*h))^3) ∂volume =
        ENNReal.ofReal (2*h/4):=by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,← intervalIntegral.integral_of_le (by linarith)]
        have hderiv : ∀ y∈Set.uIcc 0 (2*h),
            HasDerivAt (fun y : ℝ => -(2*h/4)*(1 - y/(2*h))^4) ((1 - y/(2*h))^3) y:=by
          intro y _
          have h1 : HasDerivAt (fun y : ℝ=>1 - y/(2*h)) (0 - 1/(2*h)) y:=
            (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).div_const (2*h))
          have h2 : HasDerivAt (fun y : ℝ => -(2*h/4)*(1 - y/(2*h))^4)
              (-(2*h/4)*((4 : ℕ)*(1 - y/(2*h))^3*(0 - 1/(2*h)))) y:=
            (h1.pow 4).const_mul (-(2*h/4))
          have heq : -(2*h/4)*((4 : ℕ)*(1 - y/(2*h))^3*(0 - 1/(2*h))) =
              (1 - y/(2*h))^3:=by
            push_cast;field_simp [ne_of_gt hh_pos];ring
          rwa [heq] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
          exact (continuous_const.sub (continuous_id.div_const (2*h))).pow 3 |>.intervalIntegrable _ _)]
        have h2h : 2*h/(2*h)=1:=div_self (by linarith)
        rw [h2h];ring
      · exact ((continuous_const.sub (continuous_id.div_const (2*h))).pow 3).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        apply pow_nonneg
        rw [sub_nonneg,div_le_one (by linarith)]
        exact hy.2.le
    rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)),hint_val] at hsub_int
    have hmul4 : 4*(ENNReal.ofReal (2*h/4)*volume P) ≤
        4 * ∫⁻ y in Ioi 0,volume {u : Space 3|y≤ f u}:=by gcongr
    calc ENNReal.ofReal (2*h)*volume P
        = 4*(ENNReal.ofReal (2*h/4)*volume P):=by
          rw [← mul_assoc,← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num)]
          congr 2;ring
      _≤4 * ∫⁻ y in Ioi 0,volume {u : Space 3|y≤ f u}:=hmul4
  let Φ : Space 4×ℝ→ Space 4:=fun p i=>
    if i=3 then R*p.1 3+p.2 else R*p.1 i
  have hΦ_cont : Continuous Φ := continuous_pi fun i=>by
    by_cases h : i=3
    · subst h;simp only [Φ,ite_true]
      exact (continuous_const.mul ((continuous_apply 3).comp continuous_fst)).add continuous_snd
    · simp only [Φ,h,ite_false]
      exact continuous_const.mul ((continuous_apply i).comp continuous_fst)
  have hS_eq : S = Φ '' (K' ×ˢ Set.Icc (-(β * h)) (β * h)):=by
    ext z
    simp only [S,Set.mem_setOf_eq,Set.mem_image,Set.mem_prod,Set.mem_Icc,Prod.exists]
    constructor
    · rintro ⟨_,⟨x,hxK,rfl⟩,t,ht,hcast,h3⟩
      refine ⟨x,t,⟨hxK,abs_le.1 ht⟩,?_⟩
      ext i
      fin_cases i
      · change Φ (x,t) (0 : Fin 3).castSucc= z (0 : Fin 3).castSucc
        rw [hcast 0];simp [Φ]
      · change Φ (x,t) (1 : Fin 3).castSucc= z (1 : Fin 3).castSucc
        rw [hcast 1];simp [Φ]
      · change Φ (x,t) (2 : Fin 3).castSucc= z (2 : Fin 3).castSucc
        rw [hcast 2];simp [Φ]
      · change Φ (x,t) 3= z 3
        rw [h3];simp [Φ]
    · rintro ⟨x,t,⟨hxK,ht⟩,rfl⟩
      refine ⟨R•x,⟨x,hxK,rfl⟩,t,abs_le.2 ht,fun i => ?_,?_⟩
      · fin_cases i <;> simp [Φ]
      · simp [Φ]
  have hS_comp : IsCompact S:=by
    rw [hS_eq];exact (hK.prod isCompact_Icc).image hΦ_cont
  have hvol_S : volume S = ∫⁻ u : Space 3,volume {t : ℝ|e.symm (t,u)∈S} ∂volume:=by
    have h1 : volume S=(volume.prod volume) (e '' S):=by
      rw [← hmp.measure_preimage (e.measurableSet_image.2 hS_comp.isClosed.measurableSet).nullMeasurableSet]
      congr 1;ext x;simp
    rw [h1,Measure.prod_apply_symm (e.measurableSet_image.2 hS_comp.isClosed.measurableSet)]
    refine lintegral_congr fun u => ?_
    congr 1;ext t
    simp only [Set.mem_preimage,Set.mem_image,Set.mem_setOf_eq]
    constructor
    · rintro ⟨x,hx,hxe⟩
      have : x= e.symm (t,u):=by rw [← hxe,e.symm_apply_apply]
      rwa [← this]
    · intro ht;exact ⟨e.symm (t,u),ht,e.apply_symm_apply _⟩
  have hfib_S : ∀ u : Space 3,
      volume {t : ℝ|e.symm (t,u)∈S} ≤
        ENNReal.ofReal R*volume (F (R⁻¹•u))+(R•P).indicator (fun _=>ENNReal.ofReal (2 * β * h)) u:=by
    intro u
    by_cases hu : u∈R•P
    · rw [Set.indicator_of_mem hu]
      rcases hu with ⟨u₀,⟨x₀,hx₀K,rfl⟩,rfl⟩
      have hRu : R⁻¹•(R•proj x₀)= proj x₀ := inv_smul_smul₀ (ne_of_gt hR_pos) _
      rw [hRu]
      have hF_ne : (F (proj x₀)).Nonempty:=by
        refine ⟨x₀ 3,?_⟩
        change e.symm (x₀ 3,proj x₀)∈K'
        have heq : e.symm (x₀ 3,proj x₀)= x₀ := by
          ext i;fin_cases i
          · exact he_symm_cast _ _ 0
          · exact he_symm_cast _ _ 1
          · exact he_symm_cast _ _ 2
          · exact he_symm_3 _ _
        rwa [heq]
      have hF_bdd_above : BddAbove (F (proj x₀)):=⟨h,fun t ht=>(abs_le.1 (by simpa [he_symm_3] using hheight _ ht)).2⟩
      have hF_bdd_below : BddBelow (F (proj x₀)):=⟨-h,fun t ht=>(abs_le.1 (by simpa [he_symm_3] using hheight _ ht)).1⟩
      let a : ℝ:=sInf (F (proj x₀))
      let b : ℝ:=sSup (F (proj x₀))
      have hab : a≤ b:=by
        rcases hF_ne with ⟨t₀,ht₀⟩
        exact le_trans (csInf_le hF_bdd_below ht₀) (le_csSup hF_bdd_above ht₀)
      have hF_conv : Convex ℝ (F (proj x₀)):=by
        intro t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hc12
        change e.symm (c₁•t₁ + c₂•t₂,proj x₀)∈K'
        have heq : e.symm (c₁•t₁ + c₂•t₂,proj x₀) =
            c₁•e.symm (t₁,proj x₀)+c₂•e.symm (t₂,proj x₀):=by
          ext i;fin_cases i
          · change (e.symm _ (0 : Fin 3).castSucc)=(c₁•e.symm (t₁,proj x₀)+c₂•e.symm (t₂,proj x₀)) (0 : Fin 3).castSucc
            rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,he_symm_cast,he_symm_cast,he_symm_cast,
              smul_eq_mul,smul_eq_mul,← add_mul,hc12,one_mul]
          · change (e.symm _ (1 : Fin 3).castSucc)=(c₁•e.symm (t₁,proj x₀)+c₂•e.symm (t₂,proj x₀)) (1 : Fin 3).castSucc
            rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,he_symm_cast,he_symm_cast,he_symm_cast,
              smul_eq_mul,smul_eq_mul,← add_mul,hc12,one_mul]
          · change (e.symm _ (2 : Fin 3).castSucc)=(c₁•e.symm (t₁,proj x₀)+c₂•e.symm (t₂,proj x₀)) (2 : Fin 3).castSucc
            rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,he_symm_cast,he_symm_cast,he_symm_cast,
              smul_eq_mul,smul_eq_mul,← add_mul,hc12,one_mul]
          · change (e.symm _ 3)=(c₁•e.symm (t₁,proj x₀)+c₂•e.symm (t₂,proj x₀)) 3
            rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,he_symm_3,he_symm_3,he_symm_3]
        rw [heq]
        exact hconv ht₁ ht₂ hc₁ hc₂ hc12
      have hIoo_sub : Set.Ioo a b⊆F (proj x₀):=by
        intro t ht
        rcases exists_lt_of_csInf_lt hF_ne ht.1 with ⟨t₁,ht₁F,ht₁⟩
        rcases exists_lt_of_lt_csSup hF_ne ht.2 with ⟨t₂,ht₂F,ht₂⟩
        exact hF_conv.ordConnected.out ht₁F ht₂F ⟨ht₁.le,ht₂.le⟩
      have hvolF_ge : ENNReal.ofReal (b - a)≤ volume (F (proj x₀)):=by
        rw [← Real.volume_Ioo];exact measure_mono hIoo_sub
      have hsub_S : {t : ℝ|e.symm (t,R•proj x₀)∈S}⊆Set.Icc (R*a - β * h) (R*b + β * h):=by
        intro t ht
        rcases ht with ⟨_,⟨x,hxK,rfl⟩,s,hs,hcast,h3⟩
        have hproj_eq : proj x= proj x₀ := by
          ext i
          have hci:=hcast i
          rw [he_symm_cast] at hci
          simp only [Pi.smul_apply,smul_eq_mul] at hci
          exact mul_left_cancel₀ (ne_of_gt hR_pos) hci.symm
        have hx3_mem : x 3∈F (proj x₀):=by
          change e.symm (x 3,proj x₀)∈K'
          rw [← hproj_eq]
          have heq : e.symm (x 3,proj x)= x:=by
            ext i;fin_cases i
            · exact he_symm_cast _ _ 0
            · exact he_symm_cast _ _ 1
            · exact he_symm_cast _ _ 2
            · exact he_symm_3 _ _
          rwa [heq]
        have hax : a≤ x 3:=csInf_le hF_bdd_below hx3_mem
        have hxb : x 3≤ b:=le_csSup hF_bdd_above hx3_mem
        rw [he_symm_3] at h3
        simp only [Pi.smul_apply,smul_eq_mul] at h3
        have hs':=abs_le.1 hs
        exact ⟨by nlinarith,by nlinarith⟩
      calc volume {t : ℝ|e.symm (t,R•proj x₀)∈S}
          ≤ volume (Set.Icc (R*a - β * h) (R*b + β * h)):=measure_mono hsub_S
        _= ENNReal.ofReal (R*(b - a)+2 * β * h):=by rw [Real.volume_Icc];congr 1;ring
        _= ENNReal.ofReal R*ENNReal.ofReal (b - a)+ENNReal.ofReal (2 * β * h):=by
            rw [ENNReal.ofReal_add (mul_nonneg hR_pos.le (sub_nonneg.2 hab)) (by positivity),
              ENNReal.ofReal_mul hR_pos.le]
        _≤ ENNReal.ofReal R*volume (F (proj x₀))+ENNReal.ofReal (2 * β * h):=by
            gcongr
    · rw [Set.indicator_of_notMem hu,add_zero]
      have hempty : {t : ℝ|e.symm (t,u)∈S} = ∅ := by
        ext t;simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
        rintro ⟨_,⟨x,hxK,rfl⟩,s,_,hcast,_⟩
        apply hu
        refine ⟨proj x,⟨x,hxK,rfl⟩,?_⟩
        ext i
        have hci:=hcast i
        rw [he_symm_cast] at hci
        exact hci.symm
      rw [hempty,measure_empty]
      exact bot_le
  have hRP_meas : MeasurableSet (R•P):=(hP_comp.image (continuous_const_smul R)).isClosed.measurableSet
  rw [hvol_S]
  calc ∫⁻ u : Space 3,volume {t : ℝ|e.symm (t,u)∈S} ∂volume
      ≤ ∫⁻ u : Space 3,(ENNReal.ofReal R*volume (F (R⁻¹•u)) +
          (R•P).indicator (fun _=>ENNReal.ofReal (2 * β * h)) u) ∂volume:=
        lintegral_mono hfib_S
    _ = ∫⁻ u : Space 3,ENNReal.ofReal R*volume (F (R⁻¹•u)) ∂volume +
          ∫⁻ u : Space 3,(R•P).indicator (fun _=>ENNReal.ofReal (2 * β * h)) u ∂volume:=by
        rw [lintegral_add_right _ (measurable_const.indicator hRP_meas)]
    _= ENNReal.ofReal (R^4)*volume K'+ENNReal.ofReal (2 * β * h)*(ENNReal.ofReal (R^3)*volume P):=by
        congr 1
        ·
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hcov : ∫⁻ u : Space 3,volume (F (R⁻¹•u)) ∂volume =
              ENNReal.ofReal (R^3) * ∫⁻ v : Space 3,volume (F v) ∂volume:=by
            have hmap : Measure.map (fun v : Space 3=>R•v) volume =
                ENNReal.ofReal ((R⁻¹)^3)•(volume : Measure (Space 3)):=by
              ext s hs
              rw [Measure.map_apply (continuous_const_smul R).measurable hs,Measure.smul_apply,
                smul_eq_mul]
              have hpre : (fun v : Space 3=>R•v) ⁻¹' s= R⁻¹•s:=by
                ext v;simp only [Set.mem_preimage]
                constructor
                · intro h;exact ⟨R•v,h,inv_smul_smul₀ (ne_of_gt hR_pos) v⟩
                · rintro ⟨w,hw,rfl⟩;rwa [smul_inv_smul₀ (ne_of_gt hR_pos)]
              rw [hpre,Measure.addHaar_smul,Module.finrank_fin_fun,abs_pow,
                abs_of_pos (inv_pos.2 hR_pos)]
            have hF_meas : Measurable (fun v : Space 3=>volume (F v)):=by
              have hK_meas : MeasurableSet (e '' K'):=e.measurableSet_image.2 hK.isClosed.measurableSet
              convert measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hK_meas using 1
              ext v;congr 1;ext t
              simp only [Set.mem_preimage,Set.mem_image,F,Set.mem_setOf_eq]
              exact ⟨fun ht=>⟨e.symm (t,v),ht,e.apply_symm_apply _⟩,
                fun ⟨x,hx,hxe⟩=>by rwa [show e.symm (t,v)= x by rw [← hxe,e.symm_apply_apply]]⟩
            have hcomp:=lintegral_map (μ := (volume : Measure (Space 3)))
              (f:=fun u : Space 3=>volume (F (R⁻¹•u)))
              (g:=fun v : Space 3=>R•v)
              (hF_meas.comp (continuous_const_smul R⁻¹).measurable)
              (continuous_const_smul R).measurable
            rw [hmap,lintegral_smul_measure,smul_eq_mul] at hcomp
            have hsimp : ∫⁻ v : Space 3,volume (F (R⁻¹•(R•v))) ∂volume =
                ∫⁻ v : Space 3,volume (F v) ∂volume:=
              lintegral_congr fun v=>by rw [inv_smul_smul₀ (ne_of_gt hR_pos)]
            rw [hsimp] at hcomp
            have hmulR3 : ENNReal.ofReal (R^3)*(ENNReal.ofReal ((R⁻¹)^3) * ∫⁻ u : Space 3,volume (F (R⁻¹•u)) ∂volume) =
                ENNReal.ofReal (R^3) * ∫⁻ v : Space 3,volume (F v) ∂volume:=
              congrArg (fun x=>ENNReal.ofReal (R^3)*x) hcomp
            rw [← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hR_pos.le 3),
              ← mul_pow,mul_inv_cancel₀ (ne_of_gt hR_pos),one_pow,ENNReal.ofReal_one,one_mul] at hmulR3
            exact hmulR3
          rw [hcov,← hvol_K',← mul_assoc,← ENNReal.ofReal_mul hR_pos.le]
          congr 2;ring
        · rw [lintegral_indicator hRP_meas,setLIntegral_const,Measure.addHaar_smul,
            Module.finrank_fin_fun,abs_pow,abs_of_pos hR_pos]
    _≤ ENNReal.ofReal (R^4)*volume K'+ENNReal.ofReal (R^3*(4 * β))*volume K':=by
        refine add_le_add le_rfl ?_
        calc ENNReal.ofReal (2 * β * h)*(ENNReal.ofReal (R^3)*volume P)
            = ENNReal.ofReal (R^3 * β)*(ENNReal.ofReal (2*h)*volume P):=by
              rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2;ring
          _≤ ENNReal.ofReal (R^3 * β)*(4*volume K'):=by gcongr
          _= ENNReal.ofReal (R^3*(4 * β))*volume K':=by
              rw [← mul_assoc,← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by positivity)]
              congr 2;ring
    _= ENNReal.ofReal (R^3*(R+4 * β))*volume K':=by
        rw [← add_mul,← ENNReal.ofReal_add (pow_nonneg hR_pos.le 4) (by positivity)]
        congr 2;ring
theorem toin_aniso4 {K : Set (Space 4)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hflag : ∀ i : Fin 4,∀ z : Fin 4→ ℤ,
      (fun r=>(z r : ℝ))∈interior (successiveMin K (lattice (LinearEquiv.refl ℝ (Space 4))) i•K) →
      ∀ j : Fin 4,i≤ j→ z j=0)
    (μ : Fin 4→ ℝ) (hμ_pos : ∀ i,0 < μ i) (hμ_mono : Monotone μ)
    (hμ_le : ∀ i,μ i≤ successiveMin K (lattice (LinearEquiv.refl ℝ (Space 4))) i) :
    ((K∩lattice (LinearEquiv.refl ℝ (Space 4))).ncard : ℝ) ≤
      16*(1 + μ 2/2)^3*(1+2 * μ 3 - 3/2 * μ 2)/(μ 0 * μ 1 * μ 2 * μ 3):=by
  let L₀ := lattice (LinearEquiv.refl ℝ (Space 4))
  have h0int : (0 : Space 4)∈interior K:=zero_mem_interior_of_symm hconv hne hsym
  have h0K : (0 : Space 4)∈K:=interior_subset h0int
  have hK_ne : K.Nonempty:=⟨0,h0K⟩
  obtain ⟨q,hqK,hq_max⟩:=hK.exists_isMaxOn hK_ne (continuous_apply (3 : Fin 4)).continuousOn
  let h : ℝ:=q 3
  have hh_pos : 0< h:=by
    rcases Metric.isOpen_iff.1 isOpen_interior 0 h0int with ⟨ε,hε,hball⟩
    have hpt : (Pi.single (3 : Fin 4) (ε / 2) : Space 4)∈K:=by
      apply interior_subset;apply hball
      rw [Metric.mem_ball,dist_pi_lt_iff hε]
      intro i;by_cases hi : i=3
      · subst hi
        simp only [Pi.single_eq_same,Pi.zero_apply,Real.dist_eq,sub_zero,
          abs_of_pos (show 0 < ε / 2 by linarith)]
        linarith
      · simp [hi,hε]
    have hle : (Pi.single (3 : Fin 4) (ε / 2) : Space 4) 3≤ q 3:=hq_max hpt
    rw [Pi.single_eq_same] at hle
    dsimp [h];linarith
  have hheight : ∀ x∈K,|x 3| ≤ h:=by
    intro x hxK
    exact abs_le.2 ⟨by have := hq_max (hsym x hxK);simp at this;linarith,hq_max hxK⟩
  let Sh : Space 4 ≃ₗ[ℝ] Space 4:=
    { toFun:=fun y i=>if i=3 then y 3 else y i+(y 3/h)*q i
      invFun:=fun x i=>if i=3 then x 3 else x i - (x 3/h)*q i
      map_add':=fun y₁ y₂ => by
        ext i;by_cases hi : i=3 <;> simp [hi];ring
      map_smul':=fun c y=>by
        ext i;by_cases hi : i=3 <;> simp [hi];ring
      left_inv:=fun y=>by
        ext i;by_cases hi : i=3 <;> simp [hi]
      right_inv:=fun x=>by
        ext i;by_cases hi : i=3 <;> simp [hi] }
  have hSh_det : LinearMap.det Sh.toLinearMap=1:=by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
    have htri : (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) Sh.toLinearMap).BlockTriangular id:=by
      intro i j hij
      simp only [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,Sh,
        LinearEquiv.coe_toLinearMap,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
      have hne : i≠j:=ne_of_gt hij
      have hj3 : j≠3:=by fin_cases j <;> fin_cases i <;> simp_all
      by_cases hi : i=3
      · subst hi;simp [Pi.single_eq_of_ne (Ne.symm hj3)]
      · simp [hi,Pi.single_eq_of_ne hne,Pi.single_eq_of_ne (Ne.symm hj3)]
    rw [Matrix.det_of_upperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,Sh,
      LinearEquiv.coe_toLinearMap,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases hi : i=3
    · subst hi;simp
    · simp [hi]
  have hSh_symm_det : LinearMap.det Sh.symm.toLinearMap=1:=by
    have hmul : LinearMap.det (Sh.symm.toLinearMap.comp Sh.toLinearMap)=1:=by
      have : Sh.symm.toLinearMap.comp Sh.toLinearMap= LinearMap.id:=by
        ext x i;simp
      rw [this,LinearMap.det_id]
    rw [LinearMap.det_comp,hSh_det,mul_one] at hmul
    exact hmul
  let K' : Set (Space 4):=Sh ⁻¹' K
  have hK'_comp : IsCompact K':=isCompact_preimage_equiv Sh hK
  have hK'_conv : Convex ℝ K':=hconv.linear_preimage Sh.toLinearMap
  have hK'_ne : (interior K').Nonempty:=interior_preimage_equiv_nonempty Sh hne
  have hK'_sym : ∀ y∈K',-y∈K':=fun y hy=>by
    change Sh (-y)∈K;rw [map_neg];exact hsym _ hy
  have hK'_eh : (Pi.single (3 : Fin 4) h : Space 4)∈K':=by
    change Sh (Pi.single 3 h)∈K
    have heq : Sh (Pi.single 3 h)= q:=by
      ext i;by_cases hi : i=3
      · subst hi;simp [Sh,h]
      · simp [Sh,hi,Pi.single_eq_of_ne hi,div_self (ne_of_gt hh_pos)]
    rwa [heq]
  have hK'_height : ∀ y∈K',|y 3| ≤ h:=fun y hy=>by
    have := hheight (Sh y) hy
    simpa [Sh] using this
  have hvol_K' : volume K'= volume K:=by
    have h1 : K'= Sh.symm.toLinearMap '' K:=by
      ext y;simp [K',Sh.symm_apply_eq]
    rw [h1,Measure.addHaar_image_linearMap,hSh_symm_det,abs_one,ENNReal.ofReal_one,one_mul]
  let α : ℝ := μ 2 / μ 3
  have hα_pos : 0 < α := div_pos (hμ_pos 2) (hμ_pos 3)
  have hα_le : α ≤ 1:=(div_le_one (hμ_pos 3)).2 (hμ_mono (by decide : (2 : Fin 4)≤3))
  let C' : Set (Space 4):=diagSqueeze 3 α '' ((μ 3/2)•interior K')
  let C : Set (Space 4):=Sh '' C'
  have hLα_det : LinearMap.det (diagSqueeze (d:=4) 3 α)≠0:=by
    rw [det_diagSqueeze (by omega : 3≤4)];exact pow_ne_zero 3 (ne_of_gt hα_pos)
  let eLα : Space 4 ≃L[ℝ] Space 4:=((diagSqueeze (d:=4) 3 α).equivOfDetNeZero hLα_det).toContinuousLinearEquiv
  have hC'_open : IsOpen C':=
    eLα.toHomeomorph.isOpenMap _ ((Homeomorph.smulOfNeZero (μ 3/2) (ne_of_gt (div_pos (hμ_pos 3) (by norm_num)))).isOpenMap _ isOpen_interior)
  have hC'_conv : Convex ℝ C':=(hK'_conv.interior.smul _).linear_image _
  have hC_open : IsOpen C:=Sh.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ hC'_open
  have hC_conv : Convex ℝ C:=hC'_conv.linear_image Sh.toLinearMap
  have hC'_sub_K0' : C'⊆(μ 3/2)•interior K':=by
    rintro _ ⟨_,⟨y,hy_int,rfl⟩,rfl⟩
    refine ⟨α•y+(1 - α)•((y 3/h)•Pi.single (3 : Fin 4) h),?_,?_⟩
    · have hyK' : y∈K':=interior_subset hy_int
      have hseg : (y 3/h)•(Pi.single (3 : Fin 4) h : Space 4)∈K':=by
        have hle1 : |y 3/h| ≤ 1:=by
          rw [abs_div,abs_of_pos hh_pos,div_le_one hh_pos];exact hK'_height y hyK'
        have h1 : (y 3/h)•(Pi.single (3 : Fin 4) h : Space 4) =
            ((1+y 3/h)/2)•(Pi.single (3 : Fin 4) h) +
            ((1 - y 3/h)/2)•(-(Pi.single (3 : Fin 4) h)):=by
          ext i;simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul];ring
        rw [h1]
        have hab:=abs_le.1 hle1
        exact hK'_conv hK'_eh (hK'_sym _ hK'_eh) (by linarith) (by linarith) (by ring)
      have hmem:=hK'_conv.add_smul_sub_mem_interior hseg hy_int ⟨hα_pos,hα_le⟩
      have heq : (y 3/h)•(Pi.single (3 : Fin 4) h : Space 4) +
          α•(y - (y 3/h)•Pi.single (3 : Fin 4) h) =
          α•y+(1 - α)•((y 3/h)•Pi.single (3 : Fin 4) h):=by
        rw [smul_sub,sub_smul,one_smul];abel
      rwa [heq] at hmem
    · dsimp only
      ext i;by_cases hi : i.val<3
      · have hi3 : i≠3:=by intro heq;subst heq;simp at hi
        simp only [diagSqueeze,LinearMap.coe_mk,AddHom.coe_mk,hi,↓reduceIte,
          Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.single_eq_of_ne hi3,mul_zero,add_zero]
        ring
      · have hi3 : i=3:=by fin_cases i <;> simp_all
        subst hi3
        simp only [diagSqueeze,LinearMap.coe_mk,AddHom.coe_mk,show ¬((3 : Fin 4).val<3) by decide,
          ↓reduceIte,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.single_eq_same,
          div_mul_cancel₀ _ (ne_of_gt hh_pos)]
        ring
  obtain ⟨A,hA_meas,hA_sub,hA_vol,hA_diff⟩:=
    iter_sqz (show 0<4 by omega) hC_open hC_conv μ hμ_pos hμ_mono 3 (by omega) (by omega)
  have hA_disj : ∀ a∈A,∀ b∈A,a - b∈L₀ → a= b:=by
    intro a ha b hb hlat
    rcases hlat with ⟨z,hz⟩
    by_contra hne_ab
    have hz_ne0 : z≠0:=by
      intro h0;apply hne_ab
      exact sub_eq_zero.1 (by rw [← hz,h0];ext i;simp)
    let Snz : Finset (Fin 4):=Finset.univ.filter (fun i=>z i≠0)
    have hSnz_ne : Snz.Nonempty:=by
      by_contra hempty;rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hz_ne0;ext i;by_contra hi
      have : i∈Snz:=Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩
      rw [hempty] at this;exact Finset.notMem_empty i this
    let k : Fin 4:=Snz.max' hSnz_ne
    have hzk_ne : z k≠0:=(Finset.mem_filter.1 (Finset.max'_mem Snz hSnz_ne)).2
    have htail : ∀ i : Fin 4,k.val< i.val→ a i= b i:=by
      intro i hi
      have hzi0 : z i=0:=by
        by_contra hne
        exact not_le_of_gt hi (Finset.le_max' Snz i (Finset.mem_filter.2 ⟨Finset.mem_univ _,hne⟩))
      have hsub : (a - b) i=0:=by rw [← hz];simp [hzi0]
      exact sub_eq_zero.1 hsub
    have hSh_int : Sh '' interior K'= interior K:=by
      have h1:=Sh.toContinuousLinearEquiv.toHomeomorph.image_interior K'
      have h2 : Sh '' K'= K:=by
        ext x;simp only [Set.mem_image,K',Set.mem_preimage]
        exact ⟨fun ⟨y,hy,hyx⟩=>hyx ▸ hy,fun hx=>⟨Sh.symm x,by simpa using hx,Sh.apply_symm_apply x⟩⟩
      change Sh.toContinuousLinearEquiv.toHomeomorph '' interior K'= interior K
      rw [h1]
      exact congrArg interior h2
    have hneg_int : ∀ x∈interior K,-x∈interior K:=fun x hx=>by
      have hneg_eq : (- · : Space 4→ Space 4) ⁻¹' K= K:=by
        ext y;exact ⟨fun hy=>by simpa using hsym (-y) hy,fun hy=>by simpa using hsym y hy⟩
      have h1 : x∈interior ((- · : Space 4→ Space 4) ⁻¹' K):=by rwa [hneg_eq]
      have h2:=preimage_interior_subset_interior_preimage continuous_neg
        (show -x∈(- · : Space 4→ Space 4) ⁻¹' interior ((- · : Space 4→ Space 4) ⁻¹' K) by simpa using h1)
      simpa [Set.preimage_preimage] using h2
    by_cases hk3 : k=3
    · have hzk3 : z 3≠0:=hk3 ▸ hzk_ne
      have ha_K0 : a∈(μ 3/2)•interior K:=by
        rcases hA_sub ha with ⟨u,huC',rfl⟩
        rcases hC'_sub_K0' huC' with ⟨y,hy_int,rfl⟩
        exact ⟨Sh y,hSh_int ▸ ⟨y,hy_int,rfl⟩,by simp⟩
      have hb_K0 : b∈(μ 3/2)•interior K:=by
        rcases hA_sub hb with ⟨u,huC',rfl⟩
        rcases hC'_sub_K0' huC' with ⟨y,hy_int,rfl⟩
        exact ⟨Sh y,hSh_int ▸ ⟨y,hy_int,rfl⟩,by simp⟩
      rcases ha_K0 with ⟨xa,hxa,rfl⟩
      rcases hb_K0 with ⟨xb,hxb,rfl⟩
      have hmid : (1/2 : ℝ)•xa+(1/2 : ℝ)•(-xb)∈interior K:=
        hconv.interior hxa (hneg_int xb hxb) (by norm_num) (by norm_num) (by norm_num)
      have hsc_int : interior (successiveMin K L₀ 3•K)= successiveMin K L₀ 3•interior K:=
        interior_smul₀ (ne_of_gt (successiveMin_pos hK hconv hne hsym 3)) K
      have hmem : (fun r=>(z r : ℝ))∈interior (successiveMin K L₀ 3•K):=by
        have hz' : (fun r=>(z r : ℝ))=(μ 3/2)•xa - (μ 3/2)•xb:=hz
        rw [hz',hsc_int]
        have hl3:=successiveMin_pos hK hconv hne hsym 3
        refine ⟨(μ 3/successiveMin K L₀ 3)•((1/2 : ℝ)•xa+(1/2 : ℝ)•(-xb)),?_,?_⟩
        · simpa using hconv.interior hmid h0int (div_nonneg (hμ_pos 3).le hl3.le)
            (sub_nonneg.2 ((div_le_one hl3).2 (hμ_le 3))) (add_sub_cancel _ _)
        · dsimp only
          rw [smul_smul,mul_div_cancel₀ _ (ne_of_gt hl3)]
          ext i;simp;ring
      exact hzk3 (hflag 3 z hmem 3 le_rfl)
    · have hklt : k.val<3:=by omega
      obtain ⟨c,hcC,e,heC,hce⟩:=hA_diff k hklt a ha b hb htail
      have hc3e3 : c 3= e 3:=by
        have h0 : (a - b) 3=0:=sub_eq_zero.2 (htail 3 hklt)
        rw [hce,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at h0
        exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (ne_of_gt (div_pos (hμ_pos k) (hμ_pos 2))))
      rcases hcC with ⟨_,⟨_,⟨yc,hyc,rfl⟩,rfl⟩,rfl⟩
      rcases heC with ⟨_,⟨_,⟨ye,hye,rfl⟩,rfl⟩,rfl⟩
      have hy3_eq : yc 3= ye 3:=by
        simp only [Sh,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,ite_true,
          diagSqueeze,show ¬((3 : Fin 4).val<3) by decide,ite_false,
          Pi.smul_apply,smul_eq_mul] at hc3e3
        exact mul_left_cancel₀ (ne_of_gt (div_pos (hμ_pos 3) (by norm_num))) hc3e3
      have hdiff_eq : Sh (diagSqueeze 3 α ((μ 3/2)•yc)) - Sh (diagSqueeze 3 α ((μ 3/2)•ye)) =
          (μ 2/2)•(Sh yc - Sh ye):=by
        rw [← map_sub,← map_sub,← smul_sub,map_smul,map_smul]
        have hds : diagSqueeze 3 α (yc - ye) = α•(yc - ye):=by
          ext i;by_cases hi : i.val<3
          · simp [diagSqueeze,hi]
          · have hi3 : i=3:=by fin_cases i <;> simp_all
            subst hi3;simp [diagSqueeze,hy3_eq]
        rw [hds,map_smul,smul_smul,map_sub]
        congr 1;dsimp [α];field_simp [ne_of_gt (hμ_pos 3)]
      have hxc : Sh yc∈interior K:=hSh_int ▸ ⟨yc,hyc,rfl⟩
      have hxe : Sh ye∈interior K:=hSh_int ▸ ⟨ye,hye,rfl⟩
      have hmid : (1/2 : ℝ)•Sh yc+(1/2 : ℝ)•(-Sh ye)∈interior K:=
        hconv.interior hxc (hneg_int _ hxe) (by norm_num) (by norm_num) (by norm_num)
      have hsc_int : interior (successiveMin K L₀ k•K)= successiveMin K L₀ k•interior K:=
        interior_smul₀ (ne_of_gt (successiveMin_pos hK hconv hne hsym k)) K
      have hmem : (fun r=>(z r : ℝ))∈interior (successiveMin K L₀ k•K):=by
        have hz' : (fun r=>(z r : ℝ))= a - b:=hz
        rw [hz',hce,hdiff_eq,hsc_int]
        have hlk:=successiveMin_pos hK hconv hne hsym k
        refine ⟨(μ k/successiveMin K L₀ k)•((1/2 : ℝ)•Sh yc+(1/2 : ℝ)•(-Sh ye)),?_,?_⟩
        · simpa using hconv.interior hmid h0int (div_nonneg (hμ_pos k).le hlk.le)
            (sub_nonneg.2 ((div_le_one hlk).2 (hμ_le k))) (add_sub_cancel _ _)
        · dsimp only
          rw [smul_smul,mul_div_cancel₀ _ (ne_of_gt hlk)]
          ext i;simp;field_simp [ne_of_gt (hμ_pos 2)];ring
      exact hzk_ne (hflag k z hmem k le_rfl)
  let R : ℝ:=1 + μ 2/2
  let β : ℝ:=(μ 3 - μ 2)/2
  have hR_pos : 0< R:=by dsimp [R];linarith [hμ_pos 2]
  have hβ_nn : 0 ≤ β := by dsimp [β];linarith [hμ_mono (by decide : (2 : Fin 4)≤3)]
  let Sset : Set (Space 4):={z | ∃ y∈R•K',∃ t : ℝ,|t| ≤ β * h ∧
    (∀ i : Fin 3,z i.castSucc= y i.castSucc)∧z 3= y 3+t}
  have hfin : (K∩L₀).Finite:=bounded_inter_stdLattice_finite hK.isBounded
  let X : Finset (Space 4):=hfin.toFinset
  have hsub_S : Sh.symm.toLinearMap '' (⋃ x∈X,(fun a=>x+a) '' A)⊆Sset:=by
    rintro _ ⟨_,⟨_,⟨x,rfl⟩,_,⟨hxX,rfl⟩,a,haA,rfl⟩,rfl⟩
    have hxK' : Sh.symm x∈K':=by
      change Sh (Sh.symm x)∈K;rw [Sh.apply_symm_apply];exact (hfin.mem_toFinset.1 hxX).1
    rcases hA_sub haA with ⟨_,⟨_,⟨y,hy_int,rfl⟩,rfl⟩,rfl⟩
    have hyK' : y∈K':=interior_subset hy_int
    have hpt_eq : Sh.symm (x+Sh (diagSqueeze 3 α ((μ 3/2)•y))) =
        (Sh.symm x+(μ 2/2)•y)+((μ 3 - μ 2)/2*y 3)•(Pi.single (3 : Fin 4) 1 : Space 4):=by
      rw [map_add,Sh.symm_apply_apply]
      ext i
      by_cases hi : i.val<3
      · have hi3 : i≠3:=by intro heq;subst heq;simp at hi
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diagSqueeze,LinearMap.coe_mk,
          AddHom.coe_mk,hi,↓reduceIte,Pi.single_eq_of_ne hi3,mul_zero,add_zero]
        dsimp [α];field_simp [ne_of_gt (hμ_pos 3)]
      · have hi3 : i=3:=Fin.ext (by omega)
        subst hi3
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diagSqueeze,LinearMap.coe_mk,
          AddHom.coe_mk,show ¬((3 : Fin 4).val<3) by decide,↓reduceIte,Pi.single_eq_same,mul_one]
        ring
    have hmem_RK' : Sh.symm x+(μ 2/2)•y∈R•K':=by
      refine ⟨(1/R)•Sh.symm x+((μ 2/2)/R)•y,?_,?_⟩
      · exact hK'_conv hxK' hyK' (div_nonneg (by norm_num) hR_pos.le)
          (div_nonneg (by linarith [hμ_pos 2]) hR_pos.le) (by
            have hR0 : R≠0:=ne_of_gt hR_pos
            field_simp [hR0];dsimp [R];ring)
      · dsimp only
        rw [smul_add,smul_smul,smul_smul,mul_one_div_cancel (ne_of_gt hR_pos),
          mul_div_cancel₀ _ (ne_of_gt hR_pos),one_smul]
    refine ⟨Sh.symm x+(μ 2/2)•y,hmem_RK',β * y 3,?_,fun i => ?_,?_⟩
    · rw [abs_mul,abs_of_nonneg hβ_nn]
      exact mul_le_mul_of_nonneg_left (hK'_height y hyK') hβ_nn
    · change (Sh.symm (x+Sh (diagSqueeze 3 α ((μ 3/2)•y)))) i.castSucc= _
      rw [hpt_eq]
      have hne3 : i.castSucc≠(3 : Fin 4):=by fin_cases i <;> decide
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne hne3,mul_zero,add_zero]
    · change (Sh.symm (x+Sh (diagSqueeze 3 α ((μ 3/2)•y)))) 3= _
      rw [hpt_eq]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one,β]
  have hpack:=card_mul_volume_eq_volume_biUnion_add hA_meas hA_disj X
    (fun x hx=>(hfin.mem_toFinset.1 hx).2)
  have hvol_pack_le : (X.card : ENNReal)*volume A≤ ENNReal.ofReal (R^3*(R+4 * β))*volume K:=by
    calc (X.card : ENNReal)*volume A
        = volume (⋃ x∈X,(fun a=>x+a) '' A):=hpack
      _= volume (Sh.symm.toLinearMap '' (⋃ x∈X,(fun a=>x+a) '' A)):=by
          rw [Measure.addHaar_image_linearMap,hSh_symm_det,abs_one,ENNReal.ofReal_one,one_mul]
      _≤ volume Sset:=measure_mono hsub_S
      _≤ ENNReal.ofReal (R^3*(R+4 * β))*volume K':=
          vol_vseg4 hK'_comp hK'_conv hK'_ne hK'_sym hh_pos hK'_eh hK'_height hR_pos hβ_nn
      _= ENNReal.ofReal (R^3*(R+4 * β))*volume K:=by rw [hvol_K']
  have hvolC : volume C= ENNReal.ofReal (α ^ 3*(μ 3/2)^4)*volume K:=by
    have h1 : C= Sh.toLinearMap '' C':=rfl
    rw [h1,Measure.addHaar_image_linearMap,hSh_det,abs_one,ENNReal.ofReal_one,one_mul]
    dsimp [C']
    rw [Measure.addHaar_image_linearMap,det_diagSqueeze (by omega : 3≤4),
      abs_of_pos (pow_pos hα_pos 3),Measure.addHaar_smul,Module.finrank_fin_fun,abs_pow,
      abs_of_pos (div_pos (hμ_pos 3) (by norm_num)),
      volume_interior_eq_volume_of_convex hK'_comp hK'_conv hK'_ne hK'_sym,hvol_K',
      ← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hα_pos.le 3)]
  have hvolA_eq : volume A= ENNReal.ofReal (μ 0 * μ 1 * μ 2 * μ 3/16)*volume K:=by
    rw [hA_vol,hvolC,← mul_assoc,← ENNReal.ofReal_mul (div_nonneg
      (Finset.prod_nonneg fun i _=>(hμ_pos i).le) (pow_nonneg (hμ_pos _).le 3))]
    congr 2
    have hflt : Finset.univ.filter (fun i : Fin 4=>i.val<3)={0,1,2}:=by
      ext i;fin_cases i <;> decide
    rw [hflt]
    simp only [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton,Finset.prod_singleton,
      Fin.reduceEq,or_self,not_false_eq_true]
    dsimp [α]
    field_simp [ne_of_gt (hμ_pos 2),ne_of_gt (hμ_pos 3)]
    ring
  rw [hvolA_eq] at hvol_pack_le
  have ⟨hvK_pos,hvK_fin⟩:=volume_pos_and_ne_top_of_compact_nonempty_interior hK hne
  have hle_coeff : (X.card : ENNReal)*ENNReal.ofReal (μ 0 * μ 1 * μ 2 * μ 3/16) ≤
      ENNReal.ofReal (R^3*(R+4 * β)):=by
    have h1 : ((X.card : ENNReal)*ENNReal.ofReal (μ 0 * μ 1 * μ 2 * μ 3/16))*volume K ≤
        ENNReal.ofReal (R^3*(R+4 * β))*volume K:=by rwa [mul_assoc]
    exact (ENNReal.mul_le_mul_iff_left hvK_pos.ne' hvK_fin).1 h1
  have hprod_pos : 0 < μ 0 * μ 1 * μ 2 * μ 3:=by
    have := hμ_pos 0;have := hμ_pos 1;have := hμ_pos 2;have := hμ_pos 3;positivity
  have hreal : (X.card : ℝ)*(μ 0 * μ 1 * μ 2 * μ 3/16)≤ R^3*(R+4 * β):=by
    have hto:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_coeff
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  rw [Set.ncard_eq_toFinset_card _ hfin,le_div_iff₀ hprod_pos]
  have hR4 : R+4 * β = 1+2 * μ 3 - 3/2 * μ 2:=by dsimp [R,β];ring
  rw [hR4] at hreal
  dsimp only [X,R] at hreal
  linarith
end OMA.P
namespace OMA.P
open scoped BigOperators Pointwise
open Set OMA.S_arxiv_2603_00007
lemma dvd_zmod (q : ℕ) (a b : ℤ) :
    (q : ℤ)∣a - b↔(a : ZMod q)=(b : ZMod q):=by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
def LatConv {d : ℕ} (A : Finset (Fin d→ ℤ)) : Prop:=
  ∀ z : Fin d→ ℤ,
    (fun i=>(z i : ℝ))∈convexHull ℝ ((fun w : Fin d→ ℤ=>(fun i=>(w i : ℝ))) '' (A : Set (Fin d→ ℤ))) →
    z∈A
lemma LatConv.mem_of_avg {d : ℕ} {A : Finset (Fin d→ ℤ)} (hA : LatConv A)
    {m : ℕ} (hm : 0< m) (f : Fin m→ Fin d→ ℤ) (hf : ∀ j,f j∈A)
    (z : Fin d→ ℤ) (hz : ∀ i : Fin d,(m : ℤ)*z i = ∑ j : Fin m,f j i) :
    z∈A:=by
  apply hA
  rw [convexHull_eq]
  have hmR : (0 : ℝ)<(m : ℝ):=by exact_mod_cast hm
  have hsum1 : ∑ _j : Fin m,((1 : ℝ)/(m : ℝ))=1:=by
    rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one_div_cancel (ne_of_gt hmR)]
  refine ⟨Fin m,Finset.univ,fun _=>(1 : ℝ)/(m : ℝ),
    fun j=>(fun i=>(f j i : ℝ)),fun _ _=>by positivity,hsum1,
    fun j _=>⟨f j,hf j,rfl⟩,?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,one_div]
  rw [← Finset.mul_sum]
  have hR : (m : ℝ)*(z i : ℝ) = ∑ j : Fin m,(f j i : ℝ):=by
    have h1:=congrArg (Int.cast : ℤ→ ℝ) (hz i)
    simpa [Int.cast_sum] using h1
  rw [← hR,inv_mul_cancel_left₀ (ne_of_gt hmR)]
lemma LatConv.mem_segment {d : ℕ} {A : Finset (Fin d→ ℤ)} (hA : LatConv A)
    {x y : Fin d→ ℤ} (hx : x∈A) (hy : y∈A)
    {a b : ℕ} (hab : 0< a+b) (z : Fin d→ ℤ)
    (hz : ∀ i : Fin d,((a+b : ℕ) : ℤ)*z i=(a : ℤ)*x i+(b : ℤ)*y i) :
    z∈A:=by
  apply hA
  rw [convexHull_eq]
  have hpos : (0 : ℝ)<((a+b : ℕ) : ℝ):=by exact_mod_cast hab
  let w0 : ℝ:=(a : ℝ)/((a+b : ℕ) : ℝ)
  let w1 : ℝ:=(b : ℝ)/((a+b : ℕ) : ℝ)
  have h10 : (1 : Fin 2)≠0:=by decide
  have hsum1 : ∑ j : Fin 2,(if j=0 then w0 else w1)=1:=by
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte,h10,w0,w1]
    rw [← add_div,← Nat.cast_add,div_self (ne_of_gt hpos)]
  refine ⟨Fin 2,Finset.univ,fun j=>if j=0 then w0 else w1,
    fun j=>if j=0 then (fun i=>(x i : ℝ)) else (fun i=>(y i : ℝ)),
    fun j _=>by fin_cases j <;> dsimp [w0,w1] <;> positivity,
    hsum1,
    fun j _=>by fin_cases j;exact ⟨x,hx,rfl⟩;exact ⟨y,hy,rfl⟩,?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
  ext i
  rw [Finset.sum_apply,Fin.sum_univ_two]
  simp only [↓reduceIte,h10,Pi.smul_apply,smul_eq_mul,w0,w1]
  have hR : ((a+b : ℕ) : ℝ)*(z i : ℝ)=(a : ℝ)*(x i : ℝ)+(b : ℝ)*(y i : ℝ):=by
    have h1:=congrArg (Int.cast : ℤ→ ℝ) (hz i)
    simpa using h1
  field_simp [ne_of_gt hpos]
  linarith
def resKey {d : ℕ} (k q : ℕ) (z : Fin d→ ℤ) : Fin d→(ZMod q ⊕ ℤ):=
  fun i=>if i.val< k then Sum.inl (z i : ZMod q) else Sum.inr (z i)
def Dcount {d : ℕ} (k q : ℕ) (A : Finset (Fin d→ ℤ)) : ℕ:=
  (A.image (resKey k q)).card
lemma Dcount_zero {d : ℕ} (q : ℕ) (A : Finset (Fin d→ ℤ)) :
    Dcount 0 q A= A.card:=by
  dsimp [Dcount]
  apply Finset.card_image_of_injective
  intro x y h
  ext i
  have hi:=congrFun h i
  simp only [resKey,Nat.not_lt_zero,↓reduceIte,Sum.inr.injEq] at hi
  exact hi
lemma Dcount_img {d : ℕ} (q : ℕ) (A : Finset (Fin d→ ℤ)) :
    Dcount d q A=(A.image (fun z : Fin d→ ℤ=>fun i : Fin d=>(z i : ZMod q))).card:=by
  dsimp [Dcount]
  refine Finset.card_bij
    (fun f _ i=>match f i with|Sum.inl c=>c|Sum.inr _=>0) ?_ ?_ ?_
  · intro f hf
    rcases Finset.mem_image.1 hf with ⟨z,hzA,rfl⟩
    refine Finset.mem_image.2 ⟨z,hzA,?_⟩
    ext i;simp [resKey,i.isLt]
  · intro f₁ hf₁ f₂ hf₂ heq
    rcases Finset.mem_image.1 hf₁ with ⟨z₁,_,rfl⟩
    rcases Finset.mem_image.1 hf₂ with ⟨z₂,_,rfl⟩
    ext i
    have hi:=congrFun heq i
    simp only [resKey,i.isLt,↓reduceIte] at hi ⊢
    exact congrArg Sum.inl hi
  · intro g hg
    rcases Finset.mem_image.1 hg with ⟨z,hzA,rfl⟩
    refine ⟨resKey d q z,Finset.mem_image_of_mem _ hzA,?_⟩
    ext i;simp [resKey,i.isLt]
lemma Dcount_full_le_pow {d : ℕ} {q : ℕ} (hq : 0< q) (A : Finset (Fin d→ ℤ)) :
    Dcount d q A≤ q^d:=by
  have : NeZero q:=⟨Nat.ne_of_gt hq⟩
  rw [Dcount_img]
  calc (A.image (fun z : Fin d→ ℤ=>fun i : Fin d=>(z i : ZMod q))).card
      ≤ Fintype.card (Fin d→ ZMod q):=Finset.card_le_univ _
    _= q^d:=by simp [ZMod.card]
lemma Dcount_full {d : ℕ} {k q : ℕ} (hk : k≤ d)
    {A : Finset (Fin d→ ℤ)}
    (hnc : ∀ x∈A,∀ y∈A,(∀ j : Fin d,(q : ℤ)∣x j - y j) →
      ∀ j : Fin d,k≤ j.val→ x j= y j) :
    Dcount k q A= Dcount d q A:=by
  dsimp [Dcount]
  refine Finset.card_bij
    (fun f _ i=>match f i with|Sum.inl c=>Sum.inl c|Sum.inr n=>Sum.inl (n : ZMod q))
    ?_ ?_ ?_
  · intro f hf
    rcases Finset.mem_image.1 hf with ⟨z,hzA,rfl⟩
    refine Finset.mem_image.2 ⟨z,hzA,?_⟩
    ext i;by_cases hi : i.val< k <;> simp [resKey,hi,i.isLt]
  · intro f₁ hf₁ f₂ hf₂ heq
    rcases Finset.mem_image.1 hf₁ with ⟨x,hxA,rfl⟩
    rcases Finset.mem_image.1 hf₂ with ⟨y,hyA,rfl⟩
    have hdiv : ∀ j : Fin d,(q : ℤ)∣x j - y j:=by
      intro j
      rw [dvd_zmod]
      have hj:=congrFun heq j
      by_cases hjk : j.val< k <;> simpa [resKey,hjk] using hj
    have htail:=hnc x hxA y hyA hdiv
    ext j
    by_cases hjk : j.val< k
    · have hj:=congrFun heq j
      simpa [resKey,hjk] using hj
    · simp only [resKey,hjk,↓reduceIte,Sum.inr.injEq]
      exact htail j (by omega)
  · intro g hg
    rcases Finset.mem_image.1 hg with ⟨z,hzA,rfl⟩
    refine ⟨resKey k q z,Finset.mem_image_of_mem _ hzA,?_⟩
    ext i;by_cases hi : i.val< k <;> simp [resKey,hi,i.isLt]
lemma Dcount_btw {d : ℕ} {k₁ k₂ q : ℕ} (hk : k₁ ≤ k₂)
    {A : Finset (Fin d→ ℤ)}
    (hnc : ∀ x∈A,∀ y∈A,(∀ j : Fin d,(q : ℤ)∣x j - y j) →
      ∀ j : Fin d,k₁ ≤ j.val→ x j= y j) :
    Dcount k₁ q A= Dcount k₂ q A:=by
  dsimp [Dcount]
  refine Finset.card_bij
    (fun f _ i=>if i.val< k₂ then match f i with|Sum.inl c=>Sum.inl c|Sum.inr n=>Sum.inl (n : ZMod q) else f i)
    ?_ ?_ ?_
  · intro f hf
    rcases Finset.mem_image.1 hf with ⟨z,hzA,rfl⟩
    refine Finset.mem_image.2 ⟨z,hzA,?_⟩
    ext i
    by_cases h1 : i.val< k₁
    · simp [resKey,h1,show i.val< k₂ by omega]
    · by_cases h2 : i.val< k₂ <;> simp [resKey,h1,h2]
  · intro f₁ hf₁ f₂ hf₂ heq
    rcases Finset.mem_image.1 hf₁ with ⟨x,hxA,rfl⟩
    rcases Finset.mem_image.1 hf₂ with ⟨y,hyA,rfl⟩
    have hdiv : ∀ j : Fin d,(q : ℤ)∣x j - y j:=by
      intro j
      rw [dvd_zmod]
      have hj:=congrFun heq j
      by_cases h1 : j.val< k₁
      · simpa [resKey,h1,show j.val< k₂ by omega] using hj
      · by_cases h2 : j.val< k₂
        · simpa [resKey,h1,h2] using hj
        · simp only [resKey,h1,h2,↓reduceIte,Sum.inr.injEq] at hj
          rw [hj]
    have htail:=hnc x hxA y hyA hdiv
    ext j
    by_cases h1 : j.val< k₁
    · have hj:=congrFun heq j
      simpa [resKey,h1,show j.val< k₂ by omega] using hj
    · simp only [resKey,h1,↓reduceIte,Sum.inr.injEq]
      exact htail j (by omega)
  · intro g hg
    rcases Finset.mem_image.1 hg with ⟨z,hzA,rfl⟩
    refine ⟨resKey k₁ q z,Finset.mem_image_of_mem _ hzA,?_⟩
    ext i
    by_cases h1 : i.val< k₁
    · simp [resKey,h1,show i.val< k₂ by omega]
    · by_cases h2 : i.val< k₂ <;> simp [resKey,h1,h2]
lemma Dcount_dvd_le {d k r s : ℕ} (hk : k≤ d) (hr : 0< r) (hs : 0< s) (hdvd : r∣s)
    (A : Finset (Fin d→ ℤ)) :
    Dcount k s A≤(s/r)^k*Dcount k r A:=by
  have : NeZero r:=⟨Nat.ne_of_gt hr⟩
  have : NeZero s:=⟨Nat.ne_of_gt hs⟩
  let q : ℕ:=s/r
  have hsq : s= r*q:=(Nat.mul_div_cancel' hdvd).symm
  have hq_pos : 0< q:=Nat.div_pos (Nat.le_of_dvd hs hdvd) hr
  let proj : (Fin d→(ZMod s ⊕ ℤ))→(Fin d→(ZMod r ⊕ ℤ)):=
    fun f i=>match f i with
      | Sum.inl c=>Sum.inl (ZMod.castHom hdvd (ZMod r) c)
      | Sum.inr n=>Sum.inr n
  have hproj_res : ∀ z : Fin d→ ℤ,proj (resKey k s z)= resKey k r z:=by
    intro z;ext i
    by_cases hi : i.val< k
    · simp only [proj,resKey,hi,↓reduceIte,map_intCast]
    · simp [proj,resKey,hi]
  have himg_eq : (A.image (resKey k s)).image proj= A.image (resKey k r):=by
    rw [Finset.image_image]
    exact Finset.image_congr fun z _=>hproj_res z
  dsimp [Dcount]
  rw [← himg_eq,Finset.card_eq_sum_card_image proj (A.image (resKey k s))]
  calc ∑ g∈(A.image (resKey k s)).image proj,
        ((A.image (resKey k s)).filter (fun f=>proj f= g)).card
      ≤ ∑ _g∈(A.image (resKey k s)).image proj,q^k:=by
        refine Finset.sum_le_sum fun g _ => ?_
        let fib:=(A.image (resKey k s)).filter (fun f=>proj f= g)
        let toQuot : (Fin d→(ZMod s ⊕ ℤ))→(Fin k→ Fin q):=
          fun f i=>
            ⟨(match f ⟨i.val,by omega⟩ with|Sum.inl c=>c.val|Sum.inr _=>0)/r,by
              cases hf : f ⟨i.val,by omega⟩ with
              | inl c=>
                have hc : c.val< r*q:=by rw [← hsq];exact c.val_lt
                exact Nat.div_lt_of_lt_mul hc
              | inr _=>simpa using hq_pos⟩
        have hinj : Set.InjOn toQuot (fib : Set (Fin d→(ZMod s ⊕ ℤ))):=by
          intro f₁ hf₁ f₂ hf₂ heq
          have hf₁':=Finset.mem_filter.1 hf₁
          have hf₂':=Finset.mem_filter.1 hf₂
          rcases Finset.mem_image.1 hf₁'.1 with ⟨z₁,_,rfl⟩
          rcases Finset.mem_image.1 hf₂'.1 with ⟨z₂,_,rfl⟩
          have hproj_eq : proj (resKey k s z₁)= proj (resKey k s z₂):=by
            rw [hf₁'.2,hf₂'.2]
          ext j
          by_cases hj : j.val< k
          · simp only [resKey,hj,↓reduceIte,Sum.inl.injEq]
            apply ZMod.val_injective
            have hq_eq : ((z₁ j : ZMod s).val)/r=((z₂ j : ZMod s).val)/r:=by
              have hi:=congrArg Fin.val (congrFun heq ⟨j.val,hj⟩)
              simpa [toQuot,resKey,hj] using hi
            have hr_eq : ((z₁ j : ZMod s).val)%r=((z₂ j : ZMod s).val)%r:=by
              have hcast : ZMod.castHom hdvd (ZMod r) (z₁ j : ZMod s) =
                  ZMod.castHom hdvd (ZMod r) (z₂ j : ZMod s):=by
                have h:=congrFun hproj_eq j
                simp only [proj,resKey,hj,↓reduceIte,Sum.inl.injEq] at h
                exact h
              have hv : ∀ c : ZMod s,(ZMod.castHom hdvd (ZMod r) c).val= c.val%r:=by
                intro c
                have h1 : ZMod.castHom hdvd (ZMod r) c=(c.val : ZMod r):=by
                  rw [← ZMod.natCast_zmod_val c]
                  simp
                rw [h1,ZMod.val_natCast]
              rw [← hv,← hv,hcast]
            have h1:=Nat.div_add_mod ((z₁ j : ZMod s).val) r
            have h2:=Nat.div_add_mod ((z₂ j : ZMod s).val) r
            rw [hq_eq,hr_eq] at h1
            linarith
          · have h:=congrFun hproj_eq j
            simp only [proj,resKey,hj,↓reduceIte,Sum.inr.injEq] at h ⊢
            exact h
        calc fib.card
            = (fib.image toQuot).card:=(Finset.card_image_of_injOn hinj).symm
          _≤ Fintype.card (Fin k→ Fin q):=Finset.card_le_univ _
          _= q^k:=by simp
    _=((A.image (resKey k s)).image proj).card*q^k:=by simp [Finset.sum_const]
    _= q^k*((A.image (resKey k s)).image proj).card:=Nat.mul_comm _ _
lemma card_image_Icc_zmod (a b : ℤ) (hab : a≤ b) {q : ℕ} (hq : 0< q) :
    ((Finset.Icc a b).image (fun x : ℤ=>(x : ZMod q))).card= min ((b - a).toNat+1) q:=by
  have : NeZero q:=⟨Nat.ne_of_gt hq⟩
  have hcard : (Finset.Icc a b).card=(b - a).toNat+1:=by
    rw [Int.card_Icc];omega
  by_cases hle : (b - a).toNat+1≤ q
  · rw [min_eq_left hle,← hcard]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    rw [Finset.mem_coe,Finset.mem_Icc] at hx hy
    have hdvd : (q : ℤ)∣x - y:=(dvd_zmod q x y).2 hxy
    rcases hdvd with ⟨k,hk⟩
    have hlt1 : -(q : ℤ)< x - y:=by omega
    have hlt2 : x - y<(q : ℤ):=by omega
    have hk0 : k=0:=by nlinarith
    rw [hk0,mul_zero] at hk
    omega
  · rw [min_eq_right (by omega : q≤(b - a).toNat+1)]
    have hsub : Finset.univ⊆(Finset.Icc a b).image (fun x : ℤ=>(x : ZMod q)):=by
      intro c _
      let k : ℕ:=(c - (a : ZMod q)).val
      have hk_lt : k< q:=ZMod.val_lt _
      refine Finset.mem_image.2 ⟨a+(k : ℤ),Finset.mem_Icc.2 ⟨by omega,by omega⟩,?_⟩
      simp [k]
    have hle1 : ((Finset.Icc a b).image (fun x : ℤ=>(x : ZMod q))).card≤ q:=by
      calc ((Finset.Icc a b).image (fun x : ℤ=>(x : ZMod q))).card
          ≤ Fintype.card (ZMod q):=Finset.card_le_univ _
        _= q:=ZMod.card q
    have hle2 : q≤((Finset.Icc a b).image (fun x : ℤ=>(x : ZMod q))).card:=by
      calc q=(Finset.univ : Finset (ZMod q)).card:=by simp [ZMod.card]
        _≤((Finset.Icc a b).image (fun x : ℤ=>(x : ZMod q))).card:=Finset.card_le_card hsub
    exact le_antisymm hle1 hle2
lemma rank1_dm {d r s : ℕ} (hd : 0< d) (hr : 0< r) (hrs : r≤ s)
    {A : Finset (Fin d→ ℤ)} (hA : LatConv A) :
    r*Dcount 1 s A≤ s*Dcount 1 r A:=by
  have hs : 0< s:=lt_of_lt_of_le hr hrs
  let tail : (Fin d→ ℤ)→(Fin d→ ℤ):=fun z i=>if i.val=0 then 0 else z i
  let tails : Finset (Fin d→ ℤ):=A.image tail
  let keyTail : ∀ q : ℕ,(Fin d→(ZMod q ⊕ ℤ))→(Fin d→ ℤ):=
    fun _ f i=>if i.val=0 then 0 else match f i with|Sum.inl _=>0|Sum.inr n=>n
  have hkeyTail_res : ∀ (q : ℕ) (z : Fin d→ ℤ),keyTail q (resKey 1 q z)= tail z:=by
    intro q z;ext i
    by_cases hi : i.val=0
    · simp [keyTail,tail,hi]
    · have h1 : ¬(i.val<1):=by omega
      simp [keyTail,tail,resKey,hi,h1]
  have hD_sum : ∀ (q : ℕ),0< q →
      Dcount 1 q A = ∑ t∈tails,
        ((A.filter (fun z=>tail z= t)).image (fun z=>(z ⟨0,hd⟩ : ZMod q))).card:=by
    intro q _
    dsimp [Dcount]
    have himg : (A.image (resKey 1 q)).image (keyTail q)= tails:=by
      rw [Finset.image_image]
      exact Finset.image_congr fun z _=>hkeyTail_res q z
    rw [Finset.card_eq_sum_card_image (keyTail q) (A.image (resKey 1 q)),himg]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.card_bij
      (fun f _=>match f ⟨0,hd⟩ with|Sum.inl c=>c|Sum.inr _=>0) ?_ ?_ ?_
    · intro f hf
      rcases Finset.mem_filter.1 hf with ⟨hfA,hft⟩
      rcases Finset.mem_image.1 hfA with ⟨z,hzA,rfl⟩
      rw [hkeyTail_res] at hft
      refine Finset.mem_image.2 ⟨z,Finset.mem_filter.2 ⟨hzA,hft⟩,?_⟩
      simp [resKey]
    · intro f₁ hf₁ f₂ hf₂ heq
      rcases Finset.mem_filter.1 hf₁ with ⟨hf₁A,hft₁⟩
      rcases Finset.mem_filter.1 hf₂ with ⟨hf₂A,hft₂⟩
      rcases Finset.mem_image.1 hf₁A with ⟨z₁,_,rfl⟩
      rcases Finset.mem_image.1 hf₂A with ⟨z₂,_,rfl⟩
      rw [hkeyTail_res] at hft₁ hft₂
      ext i
      by_cases hi : i.val=0
      · have hi0 : i=⟨0,hd⟩:=Fin.ext hi
        subst hi0
        simp only [resKey,Nat.zero_lt_one,↓reduceIte,Sum.inl.injEq] at heq ⊢
        exact heq
      · have h1 : ¬(i.val<1):=by omega
        have ht : z₁ i= z₂ i:=by
          have := congrFun (hft₁.trans hft₂.symm) i
          simpa [tail,hi] using this
        simp [resKey,h1,ht]
    · intro c hc
      rcases Finset.mem_image.1 hc with ⟨z,hz,rfl⟩
      rcases Finset.mem_filter.1 hz with ⟨hzA,hzt⟩
      refine ⟨resKey 1 q z,Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hzA,by rw [hkeyTail_res];exact hzt⟩,?_⟩
      simp [resKey]
  rw [hD_sum s hs,hD_sum r hr,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  let F:=A.filter (fun z=>tail z= t)
  have hFne : F.Nonempty:=by
    rcases Finset.mem_image.1 ht with ⟨z,hzA,rfl⟩
    exact ⟨z,Finset.mem_filter.2 ⟨hzA,rfl⟩⟩
  let S : Finset ℤ:=F.image (fun z=>z ⟨0,hd⟩)
  have hSne : S.Nonempty:=hFne.image _
  let a : ℤ:=S.min' hSne
  let b : ℤ:=S.max' hSne
  have hab : a≤ b:=Finset.min'_le _ _ (Finset.max'_mem S hSne)
  have hS_eq : S= Finset.Icc a b:=by
    ext x
    constructor
    · intro hx;exact Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
    · intro hx
      rw [Finset.mem_Icc] at hx
      rcases Finset.mem_image.1 (Finset.min'_mem S hSne) with ⟨za,hzaF,hza0⟩
      rcases Finset.mem_image.1 (Finset.max'_mem S hSne) with ⟨zb,hzbF,hzb0⟩
      rcases Finset.mem_filter.1 hzaF with ⟨hzaA,hzat⟩
      rcases Finset.mem_filter.1 hzbF with ⟨hzbA,hzbt⟩
      by_cases hxa : x= a
      · subst hxa;exact Finset.min'_mem S hSne
      · have hlt : a< x:=lt_of_le_of_ne hx.1 (Ne.symm hxa)
        have hba : 0<(b - a).toNat:=by omega
        let zx : Fin d→ ℤ:=fun i=>if i.val=0 then x else t i
        have hzxA : zx∈A:=by
          apply hA.mem_segment hzaA hzbA (a:=(b - x).toNat) (b:=(x - a).toNat) (by omega)
          intro i
          by_cases hi : i.val=0
          · have hi0 : i=⟨0,hd⟩:=Fin.ext hi
            subst hi0
            simp only [zx,↓reduceIte]
            rw [hza0,hzb0]
            have h1 : ((b - x).toNat : ℤ)= b - x:=Int.toNat_of_nonneg (by omega)
            have h2 : ((x - a).toNat : ℤ)= x - a:=Int.toNat_of_nonneg (by omega)
            push_cast;rw [h1,h2];ring
          · have hza_i : za i= t i:=by
              have := congrFun hzat i;simpa [tail,hi] using this
            have hzb_i : zb i= t i:=by
              have := congrFun hzbt i;simpa [tail,hi] using this
            simp only [zx,hi,↓reduceIte,hza_i,hzb_i]
            push_cast;ring
        have hzxF : zx∈F:=Finset.mem_filter.2 ⟨hzxA,by
          ext i;by_cases hi : i.val=0
          · have ht0 : t i=0:=by
              have := congrFun hzat i;simpa [tail,hi] using this.symm
            simp [tail,hi,ht0]
          · simp [tail,zx,hi]⟩
        exact Finset.mem_image.2 ⟨zx,hzxF,by simp [zx]⟩
  have himg_q : ∀ (q : ℕ),0< q →
      (F.image (fun z=>(z ⟨0,hd⟩ : ZMod q))).card= min ((b - a).toNat+1) q:=by
    intro q hq
    have h1 : F.image (fun z=>(z ⟨0,hd⟩ : ZMod q))= S.image (fun x : ℤ=>(x : ZMod q)):=by
      simp [S,Finset.image_image];rfl
    rw [h1,hS_eq,card_image_Icc_zmod a b hab hq]
  rw [himg_q s hs,himg_q r hr]
  set L:=(b - a).toNat+1
  by_cases h1 : L≤ r
  · rw [min_eq_left (le_trans h1 hrs),min_eq_left h1]
    exact Nat.mul_le_mul_right L hrs
  · by_cases h2 : L≤ s
    · rw [min_eq_left h2,min_eq_right (by omega : r≤ L)]
      calc r*L≤ r*s:=Nat.mul_le_mul_left r h2
        _= s*r:=Nat.mul_comm r s
    · rw [min_eq_right (by omega : s≤ L),min_eq_right (by omega : r≤ L)]
      exact le_of_eq (Nat.mul_comm r s)
def N3 (q : ℕ) (B : Finset (Fin 3→ ℤ)) : ℕ:=
  (B.image (fun z : Fin 3→ ℤ=>fun j : Fin 3=>(z j : ZMod q))).card
lemma d3_m3 {B : Finset (Fin 3→ ℤ)} (hB : LatConv B)
    (h7 : ∀ x∈B,∀ y∈B,(∀ j : Fin 3,(7 : ℤ)∣x j - y j)→ x= y)
    (h9 : ∀ x∈B,∀ y∈B,(∀ j : Fin 3,(9 : ℤ)∣x j - y j)→ x= y) :
    B.card≤13*N3 3 B:=by
  let mod3 : (Fin 3→ ℤ)→(Fin 3→ ZMod 3):=fun z j=>(z j : ZMod 3)
  have hN3_def : N3 3 B=(B.image mod3).card:=rfl
  rw [hN3_def]
  by_cases hall : ∀ c∈B.image mod3,(B.filter (fun z=>mod3 z= c)).card≤13
  · rw [Finset.card_eq_sum_card_image mod3 B]
    calc ∑ c∈B.image mod3,(B.filter (fun z=>mod3 z= c)).card
        ≤ ∑ _c∈B.image mod3,13:=Finset.sum_le_sum fun c hc=>hall c hc
      _=(B.image mod3).card*13:=by simp [Finset.sum_const]
      _=13*(B.image mod3).card:=Nat.mul_comm _ _
  · push Not at hall
    rcases hall with ⟨c,_,hc_gt⟩
    let F:=B.filter (fun z=>mod3 z= c)
    have hF_ge : 14≤ F.card:=hc_gt
    rcases Finset.card_pos.1 (by omega : 0< F.card) with ⟨x₀,hx₀F⟩
    have hx₀B : x₀∈B:=(Finset.mem_filter.1 hx₀F).1
    have hx₀c : mod3 x₀ = c:=(Finset.mem_filter.1 hx₀F).2
    let u : (Fin 3→ ℤ)→(Fin 3→ ℤ):=fun x j=>(x j - x₀ j)/3
    have hu_mul : ∀ x∈F,∀ j : Fin 3,3*u x j= x j - x₀ j:=by
      intro x hx j
      have hdvd : ((3 : ℕ) : ℤ)∣x j - x₀ j:=by
        rw [dvd_zmod]
        have hxc:=(Finset.mem_filter.1 hx).2
        exact congrFun (hxc.trans hx₀c.symm) j
      exact Int.mul_ediv_cancel' hdvd
    let S : Finset (Fin 3→ ZMod 3):=F.image (fun x=>mod3 (u x))
    have hS_card : S.card= F.card:=by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      apply h9 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
      intro j
      have hd3 : ((3 : ℕ) : ℤ)∣u x j - u y j:=(dvd_zmod 3 _ _).2 (congrFun hxy j)
      rcases hd3 with ⟨k,hk⟩
      refine ⟨k,?_⟩
      have h1:=hu_mul x hx j
      have h2:=hu_mul y hy j
      push_cast at hk
      linarith
    have hS_ge : 14≤ S.card:=by omega
    have hfull : ∀ g : Fin 3→ ZMod 3,g∈B.image mod3:=by
      intro g
      let g' : Fin 3→ ZMod 3:=g - c
      let S2 : Finset (Fin 3→ ZMod 3):=S.image (fun s=>g' - s)
      have hS2_card : S2.card= S.card:=
        Finset.card_image_of_injective _ (fun a b h=>by
          have := congrArg (fun v=>g' - v) h;simpa using this)
      have hinter_ne : (S∩S2).Nonempty:=by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint S S2:=Finset.disjoint_iff_inter_eq_empty.2 hempty
        have hcard_union : (S∪S2).card= S.card+S2.card:=Finset.card_union_of_disjoint hdisj
        have hle_univ : (S∪S2).card≤ Fintype.card (Fin 3→ ZMod 3):=Finset.card_le_univ _
        have huniv : Fintype.card (Fin 3→ ZMod 3)=27:=by simp [ZMod.card]
        omega
      rcases hinter_ne with ⟨a,ha⟩
      rcases Finset.mem_inter.1 ha with ⟨haS,haS2⟩
      rcases Finset.mem_image.1 haS with ⟨x,hxF,rfl⟩
      rcases Finset.mem_image.1 haS2 with ⟨b,hbS,hba⟩
      rcases Finset.mem_image.1 hbS with ⟨y,hyF,rfl⟩
      let z : Fin 3→ ℤ:=fun j=>x₀ j+u x j+u y j
      have hzB : z∈B:=by
        apply hB.mem_of_avg (m:=3) (by decide)
          (fun i=>match i with|⟨0,_⟩=>x|⟨1,_⟩=>y|⟨2,_⟩=>x₀)
          (fun i=>by fin_cases i;exact (Finset.mem_filter.1 hxF).1;exact (Finset.mem_filter.1 hyF).1;exact hx₀B)
        intro j
        rw [Fin.sum_univ_three]
        have h1:=hu_mul x hxF j
        have h2:=hu_mul y hyF j
        dsimp [z];linarith
      refine Finset.mem_image.2 ⟨z,hzB,?_⟩
      ext j
      have hj : g' j - (u y j : ZMod 3)=(u x j : ZMod 3):=congrFun hba j
      have hxc : (x₀ j : ZMod 3)= c j:=congrFun hx₀c j
      simp only [mod3,z,Int.cast_add]
      have hg' : g' j= g j - c j:=rfl
      rw [hxc]
      linear_combination -hj+hg'
    have hN3_eq : (B.image mod3).card=27:=by
      have heq : B.image mod3= Finset.univ:=Finset.eq_univ_iff_forall.2 hfull
      rw [heq];simp [ZMod.card]
    have hB_le : B.card≤343:=by
      let mod7 : (Fin 3→ ℤ)→(Fin 3→ ZMod 7):=fun z j=>(z j : ZMod 7)
      have hinj7 : Set.InjOn mod7 (B : Set (Fin 3→ ℤ)):=by
        intro x hx y hy hxy
        apply h7 x hx y hy
        intro j
        exact (dvd_zmod 7 (x j) (y j)).2 (congrFun hxy j)
      calc B.card
          = (B.image mod7).card:=(Finset.card_image_of_injOn hinj7).symm
        _≤ Fintype.card (Fin 3→ ZMod 7):=Finset.card_le_univ _
        _=343:=by simp [ZMod.card]
    omega
def dot2 (φ v : Fin 3→ ZMod 2) : ZMod 2:=
  φ 0*v 0 + φ 1*v 1 + φ 2*v 2
lemma dot2_add (φ u v : Fin 3→ ZMod 2) : dot2 φ (u+v)= dot2 φ u+dot2 φ v:=by
  simp only [dot2,Pi.add_apply];ring
lemma dot2_sub (φ u v : Fin 3→ ZMod 2) : dot2 φ (u - v)= dot2 φ u - dot2 φ v:=by
  simp only [dot2,Pi.sub_apply];ring
def red42 (g : Fin 3→ ZMod 4) : Fin 3→ ZMod 2:=
  fun j=>ZMod.castHom (by decide : 2∣4) (ZMod 2) (g j)
lemma red42_add (a b : Fin 3→ ZMod 4) : red42 (a+b)= red42 a+red42 b:=by
  ext j;simp [red42,map_add]
lemma red42_sub (a b : Fin 3→ ZMod 4) : red42 (a - b)= red42 a - red42 b:=by
  ext j;simp [red42,map_sub]
def lift24 (v : Fin 3→ ZMod 2) : Fin 3→ ZMod 4:=
  fun j=>(2 : ZMod 4)*((v j).val : ZMod 4)
lemma red42_lift24 (v : Fin 3→ ZMod 2) : red42 (lift24 v)=0:=by
  have h1 : ∀ a : ZMod 2,ZMod.castHom (by decide : 2∣4) (ZMod 2) ((2 : ZMod 4)*(a.val : ZMod 4))=0:=by
    decide
  ext j;exact h1 (v j)
lemma lift24_red42 (g : Fin 3→ ZMod 4) : lift24 (red42 g)= g+g:=by
  have h1 : ∀ a : ZMod 4,(2 : ZMod 4)*((ZMod.castHom (by decide : 2∣4) (ZMod 2) a).val : ZMod 4)= a+a:=by
    decide
  ext j;exact h1 (g j)
lemma lift24_add (u v : Fin 3→ ZMod 2) : lift24 (u+v)= lift24 u+lift24 v:=by
  have h1 : ∀ a b : ZMod 2,
      (2 : ZMod 4)*(((a+b).val) : ZMod 4)=(2 : ZMod 4)*(a.val : ZMod 4)+(2 : ZMod 4)*(b.val : ZMod 4):=by
    decide
  ext j;exact h1 (u j) (v j)
lemma lift24_injective : Function.Injective lift24:=by
  have h1 : ∀ a b : ZMod 2,(2 : ZMod 4)*(a.val : ZMod 4)=(2 : ZMod 4)*(b.val : ZMod 4)→ a= b:=by
    decide
  intro u v h;ext j;exact h1 (u j) (v j) (congrFun h j)
lemma exists_lift24_of_red42_eq_zero {g : Fin 3→ ZMod 4} (hg : red42 g=0) :
    ∃ v : Fin 3→ ZMod 2,lift24 v= g:=by
  have h1 : ∀ a : ZMod 4,ZMod.castHom (by decide : 2∣4) (ZMod 2) a=0 →
      (2 : ZMod 4)*((if a=0 then (0 : ZMod 2) else 1).val : ZMod 4)= a:=by
    decide
  refine ⟨fun j=>if g j=0 then 0 else 1,?_⟩
  ext j;exact h1 (g j) (congrFun hg j)
lemma zmod2_self_add (v : Fin 3→ ZMod 2) : v+v=0:=by
  have h1 : ∀ a : ZMod 2,a+a=0:=by decide
  ext j;exact h1 (v j)
lemma zmod4_four_add (g : Fin 3→ ZMod 4) : g+g+g+g=0:=by
  have h1 : ∀ a : ZMod 4,a+a+a+a=0:=by decide
  ext j;exact h1 (g j)
lemma exists_ortho_dot2 (v₁ v₂ : Fin 3→ ZMod 2) :
    ∃ φ : Fin 3→ ZMod 2,φ≠0∧dot2 φ v₁ = 0∧dot2 φ v₂ = 0:=by
  revert v₁ v₂
  decide
lemma card_red42_fiber (v : Fin 3→ ZMod 2) :
    (Finset.univ.filter (fun g : Fin 3→ ZMod 4=>red42 g= v)).card=8:=by
  set fib:=Finset.univ.filter (fun g : Fin 3→ ZMod 4=>red42 g= v)
  let base : Fin 3→ ZMod 4:=fun j=>((v j).val : ZMod 4)
  have hbase : red42 base= v:=by
    have h1 : ∀ a : ZMod 2,ZMod.castHom (by decide : 2∣4) (ZMod 2) (a.val : ZMod 4)= a:=by decide
    ext j;exact h1 (v j)
  have heq : fib=(Finset.univ : Finset (Fin 3→ ZMod 2)).image (fun w=>base+lift24 w):=by
    ext g
    simp only [fib,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hg
      have h0 : red42 (g - base)=0:=by rw [red42_sub,hg,hbase,sub_self]
      rcases exists_lift24_of_red42_eq_zero h0 with ⟨w,hw⟩
      exact ⟨w,by rw [hw,add_sub_cancel]⟩
    · rintro ⟨w,rfl⟩
      rw [red42_add,hbase,red42_lift24,add_zero]
  rw [heq,Finset.card_image_of_injective _ (fun a b h=>lift24_injective (add_left_cancel h))]
  simp [ZMod.card]
lemma card_hyperplane_zmod4 (φ : Fin 3→ ZMod 2) (c₀ : Fin 3→ ZMod 4) (hφ0 : φ≠0) :
    (Finset.univ.filter (fun g : Fin 3→ ZMod 4=>dot2 φ (red42 (g - c₀))=0)).card=32:=by
  let H:=Finset.univ.filter (fun g : Fin 3→ ZMod 4=>dot2 φ (red42 (g - c₀))=0)
  have hpart:=Finset.card_eq_sum_card_fiberwise (f:=red42) (s:=H)
    (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
  rw [hpart]
  have hfib : ∀ v : Fin 3→ ZMod 2,
      (H.filter (fun g=>red42 g= v)).card= if dot2 φ (v - red42 c₀)=0 then 8 else 0:=by
    intro v
    by_cases hv : dot2 φ (v - red42 c₀)=0
    · rw [if_pos hv,← card_red42_fiber v]
      congr 1;ext g
      simp only [H,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact fun h=>h.2
      · intro h;exact ⟨by rw [red42_sub,h,hv],h⟩
    · rw [if_neg hv,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro g hg hgv
      have h0:=(Finset.mem_filter.1 hg).2
      rw [red42_sub,hgv] at h0
      exact hv h0
  simp_rw [hfib]
  have hsum : ∀ (ψ v₀ : Fin 3→ ZMod 2),ψ≠0 →
      (∑ v : Fin 3→ ZMod 2,if dot2 ψ (v - v₀)=0 then (8 : ℕ) else 0)=32:=by
    decide
  exact hsum φ (red42 c₀) hφ0
lemma card_fiber_linear_zmod4 (φ : Fin 3→ ZMod 2) (c₀ : Fin 3→ ZMod 4) (v₀ : Fin 3→ ZMod 2)
    (val : ZMod 4) (hφ0 : φ≠0) :
    (Finset.univ.filter (fun g : Fin 3→ ZMod 4=>
      red42 g= v₀ ∧
      ((φ 0).val : ZMod 4)*(g 0 - c₀ 0)+((φ 1).val : ZMod 4)*(g 1 - c₀ 1) +
        ((φ 2).val : ZMod 4)*(g 2 - c₀ 2)= val)).card≤4:=by
  set S:=Finset.univ.filter (fun g : Fin 3→ ZMod 4=>
    red42 g= v₀ ∧
    ((φ 0).val : ZMod 4)*(g 0 - c₀ 0)+((φ 1).val : ZMod 4)*(g 1 - c₀ 1) +
      ((φ 2).val : ZMod 4)*(g 2 - c₀ 2)= val)
  have hj_ex : ∃ j₀ : Fin 3,φ j₀ = 1:=by
    by_contra hall;push Not at hall
    apply hφ0;ext j
    have hj:=hall j
    generalize hx : φ j= x at hj ⊢
    fin_cases x
    · rfl
    · exact absurd rfl hj
  rcases hj_ex with ⟨j₀,hj₀⟩
  let shift : (Fin 3→ ZMod 4)→(Fin 3→ ZMod 4):=fun g j=>if j= j₀ then g j+2 else g j
  have hshift_inj : Function.Injective shift:=by
    intro a b hab;ext j
    have hj:=congrFun hab j
    by_cases h : j= j₀
    · simpa [shift,h] using hj
    · simpa [shift,h] using hj
  let Fv:=Finset.univ.filter (fun g : Fin 3→ ZMod 4=>red42 g= v₀)
  have hS_sub : S⊆Fv:=fun g hg=>Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 hg).2.1⟩
  have hS_img_sub : S.image shift⊆Fv:=by
    intro g hg
    rcases Finset.mem_image.1 hg with ⟨x,hx,rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
    have hxv:=(Finset.mem_filter.1 hx).2.1
    ext j
    by_cases h : j= j₀
    · have h2 : ZMod.castHom (by decide : 2∣4) (ZMod 2) (2 : ZMod 4)=0:=by decide
      simp only [red42,shift,h,↓reduceIte,map_add,h2,add_zero]
      exact congrFun hxv j₀
    · simp only [red42,shift,h,↓reduceIte]
      exact congrFun hxv j
  have hdisj : Disjoint S (S.image shift):=by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_image.1 hg2 with ⟨x,hx,rfl⟩
    have h1:=(Finset.mem_filter.1 hg1).2.2
    have h2:=(Finset.mem_filter.1 hx).2.2
    have hdiff : ((φ 0).val : ZMod 4)*(shift x 0 - c₀ 0)+((φ 1).val : ZMod 4)*(shift x 1 - c₀ 1) +
        ((φ 2).val : ZMod 4)*(shift x 2 - c₀ 2) =
        ((φ 0).val : ZMod 4)*(x 0 - c₀ 0)+((φ 1).val : ZMod 4)*(x 1 - c₀ 1) +
        ((φ 2).val : ZMod 4)*(x 2 - c₀ 2)+2:=by
      have hj01 : j₀ = 0∨j₀ = 1∨j₀ = 2:=by fin_cases j₀ <;> simp
      rcases hj01 with rfl|rfl|rfl <;>
        (simp only [shift,↓reduceIte,show (0 : Fin 3)≠1 by decide,show (0 : Fin 3)≠2 by decide,
          show (1 : Fin 3)≠0 by decide,show (1 : Fin 3)≠2 by decide,
          show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide,hj₀,ZMod.val_one,Nat.cast_one]
         ring)
    rw [h1,h2] at hdiff
    have h20 : (0 : ZMod 4)=2:=by
      have := congrArg (fun z=>z - val) hdiff
      simpa using this
    exact absurd h20 (by decide)
  have hle : (S∪S.image shift).card≤ Fv.card:=Finset.card_le_card (Finset.union_subset hS_sub hS_img_sub)
  rw [Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective _ hshift_inj,card_red42_fiber v₀] at hle
  omega
lemma zmod2_cube_not_in_hyperplane_four_pts {T : Finset (Fin 3→ ZMod 2)} (hne : T.Nonempty)
    (hnot : ∀ φ : Fin 3→ ZMod 2,φ≠0 → ∀ a₀ : ZMod 2,¬(∀ t∈T,dot2 φ t= a₀)) :
    7≤(T+T).card:=by
  rcases hne with ⟨t₀,ht₀⟩
  have h1 : ∃ t₁∈T,t₁≠t₀ := by
    by_contra hall;push Not at hall
    exact hnot (fun j=>if j=0 then 1 else 0) (by decide) (dot2 (fun j=>if j=0 then 1 else 0) t₀)
      (fun t ht=>by rw [hall t ht])
  rcases h1 with ⟨t₁,ht₁,h10⟩
  have h2 : ∃ t₂∈T,t₂≠t₀∧t₂≠t₁ := by
    by_contra hall;push Not at hall
    rcases exists_ortho_dot2 (t₁ - t₀) 0 with ⟨φ,hφ0,hφ1,_⟩
    refine hnot φ hφ0 (dot2 φ t₀) fun t ht => ?_
    by_cases h : t= t₀
    · rw [h]
    · rw [hall t ht h]
      have h2eq : dot2 φ t₁ - dot2 φ t₀ = 0:=by rw [← dot2_sub,hφ1]
      exact sub_eq_zero.1 h2eq
  rcases h2 with ⟨t₂,ht₂,h20,h21⟩
  rcases exists_ortho_dot2 (t₁ - t₀) (t₂ - t₀) with ⟨φ,hφ0,hφ1,hφ2⟩
  have h3 : ∃ t₃∈T,dot2 φ (t₃ - t₀)≠0:=by
    by_contra hall;push Not at hall
    refine hnot φ hφ0 (dot2 φ t₀) fun t ht => ?_
    have h0:=hall t ht
    rw [dot2_sub] at h0
    exact sub_eq_zero.1 h0
  rcases h3 with ⟨t₃,ht₃,hφ3⟩
  set e₁ := t₁ - t₀
  set e₂ := t₂ - t₀
  set e₃ := t₃ - t₀
  have hli : ∀ a b c : ZMod 2,a•e₁ + b•e₂ + c•e₃ = 0→ a=0∧b=0∧c=0:=by
    intro a b c hsum
    have hc : c=0:=by
      have hdot : dot2 φ (a•e₁ + b•e₂ + c•e₃)=0:=by rw [hsum];simp [dot2]
      have hlin : dot2 φ (a•e₁ + b•e₂ + c•e₃)= a*dot2 φ e₁ + b*dot2 φ e₂ + c*dot2 φ e₃ := by
        simp only [dot2,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
      rw [hlin,hφ1,hφ2,mul_zero,mul_zero,zero_add,zero_add] at hdot
      rcases mul_eq_zero.1 hdot with hc0|h30
      · exact hc0
      · exact absurd h30 hφ3
    subst hc
    simp only [zero_smul,add_zero] at hsum
    have h01 : ∀ x : ZMod 2,x=0∨x=1:=by decide
    have ha : a=0∨a=1:=h01 a
    have hb : b=0∨b=1:=h01 b
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact ⟨rfl,rfl,rfl⟩
    · simp only [zero_smul,zero_add,one_smul] at hsum
      exact absurd (sub_eq_zero.1 hsum) h20
    · simp only [one_smul,zero_smul,add_zero] at hsum
      exact absurd (sub_eq_zero.1 hsum) h10
    · simp only [one_smul] at hsum
      have heq : e₁ = e₂ := by
        have hsum0 : e₁ = -e₂ := eq_neg_of_add_eq_zero_left hsum
        have hneg : -e₂ = e₂ := by
          have : ∀ x : ZMod 2,-x= x:=by decide
          ext j;exact this (e₂ j)
        exact hsum0.trans hneg
      exact absurd (sub_left_inj.1 heq) h21.symm
  let pts : Fin 7→ Fin 3→ ZMod 2:=
    ![t₀ + t₀,t₀ + t₁,t₀ + t₂,t₀ + t₃,t₁ + t₂,t₁ + t₃,t₂ + t₃]
  have hmem : ∀ i : Fin 7,pts i∈T+T:=by
    intro i;fin_cases i
    · exact Finset.add_mem_add ht₀ ht₀
    · exact Finset.add_mem_add ht₀ ht₁
    · exact Finset.add_mem_add ht₀ ht₂
    · exact Finset.add_mem_add ht₀ ht₃
    · exact Finset.add_mem_add ht₁ ht₂
    · exact Finset.add_mem_add ht₁ ht₃
    · exact Finset.add_mem_add ht₂ ht₃
  have hinj : Function.Injective pts:=by
    have hcoeff : ∀ (x y : Fin 3→ ZMod 2),x+y=(x - t₀)+(y - t₀):=by
      have h1 : ∀ a b c : ZMod 2,a+b=(a - c)+(b - c):=by decide
      intro x y;ext j;exact h1 (x j) (y j) (t₀ j)
    intro i j hij
    have hdiff : pts i+pts j=0:=by rw [hij];exact zmod2_self_add (pts j)
    let cvec : Fin 7→ Fin 3→ ZMod 2:=
      ![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1]]
    have hpts_c : ∀ k : Fin 7,pts k= cvec k 0•e₁ + cvec k 1•e₂ + cvec k 2•e₃ := by
      intro k
      fin_cases k <;>
        (dsimp [pts,cvec]
         rw [hcoeff]
         simp [e₁,e₂,e₃])
    have hcomb : (cvec i 0+cvec j 0)•e₁ + (cvec i 1+cvec j 1)•e₂ +
        (cvec i 2+cvec j 2)•e₃ = 0:=by
      rw [← hdiff,hpts_c i,hpts_c j]
      ext m;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    have ⟨h0,h1,h2⟩:=hli _ _ _ hcomb
    fin_cases i <;> fin_cases j <;> simp [cvec] at h0 h1 h2 ⊢
  calc 7=(Finset.univ.image pts).card:=by rw [Finset.card_image_of_injective _ hinj];simp
    _≤(T+T).card:=Finset.card_le_card (Finset.image_subset_iff.2 fun i _=>hmem i)
lemma sum4_z4 {S : Finset (Fin 3→ ZMod 4)} (hS : 17≤ S.card) :
    33≤(S+S+S+S).card ∨
    ∃ (φ : Fin 3→ ZMod 2) (a₀ : ZMod 2),φ≠0 ∧
      (∀ s∈S,dot2 φ (red42 s)= a₀) ∧
      (∀ g : Fin 3→ ZMod 4,dot2 φ (red42 g)=0→ g∈S+S+S+S):=by
  set S4 : Finset (Fin 3→ ZMod 4):=S+S+S+S
  have hmem4 : ∀ a∈S,∀ b∈S,∀ c∈S,∀ d∈S,a+b+c+d∈S4:=fun a ha b hb c hc d hd=>
    Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add ha hb) hc) hd
  let T : Finset (Fin 3→ ZMod 2):=S.image red42
  have hSne : S.Nonempty:=Finset.card_pos.1 (by omega)
  have hTne : T.Nonempty:=hSne.image _
  by_cases hhyp : ∃ (φ : Fin 3→ ZMod 2) (a₀ : ZMod 2),φ≠0∧∀ t∈T,dot2 φ t= a₀
  · rcases hhyp with ⟨φ,a₀,hφ0,hTsub⟩
    right
    refine ⟨φ,a₀,hφ0,fun s hs=>hTsub (red42 s) (Finset.mem_image_of_mem _ hs),?_⟩
    rcases hSne with ⟨s₀,hs₀⟩
    let H : Finset (Fin 3→ ZMod 4):=Finset.univ.filter (fun g=>dot2 φ (red42 g)=0)
    have hH_card : H.card=32:=by
      simpa [H] using card_hyperplane_zmod4 φ 0 hφ0
    let S' : Finset (Fin 3→ ZMod 4):=S.image (fun s=>s - s₀)
    have hS'_card : S'.card= S.card:=
      Finset.card_image_of_injective _ (fun a b h=>sub_left_inj.1 h)
    have hS'_sub : S'⊆H:=by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨s,hs,rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
      rw [red42_sub,dot2_sub,hTsub _ (Finset.mem_image_of_mem _ hs),
        hTsub _ (Finset.mem_image_of_mem _ hs₀),sub_self]
    intro g hg
    let S2 : Finset (Fin 3→ ZMod 4):=S'.image (fun u=>g - u)
    have hS2_card : S2.card= S.card:=by
      rw [Finset.card_image_of_injective _ (fun a b h=>by
        have := congrArg (fun v=>g - v) h;simpa using this),hS'_card]
    have hS2_sub : S2⊆H:=by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨u,hu,rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
      have hu0 : dot2 φ (red42 u)=0:=(Finset.mem_filter.1 (hS'_sub hu)).2
      rw [red42_sub,dot2_sub,hg,hu0,sub_self]
    have hinter : (S'∩S2).Nonempty:=by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint S' S2:=Finset.disjoint_iff_inter_eq_empty.2 hempty
      have hle : (S'∪S2).card≤ H.card:=Finset.card_le_card (Finset.union_subset hS'_sub hS2_sub)
      rw [Finset.card_union_of_disjoint hdisj,hS'_card,hS2_card,hH_card] at hle
      omega
    rcases hinter with ⟨u,hu⟩
    rcases Finset.mem_inter.1 hu with ⟨hu1,hu2⟩
    rcases Finset.mem_image.1 hu1 with ⟨s₁,hs₁,rfl⟩
    rcases Finset.mem_image.1 hu2 with ⟨v,hv,hvu⟩
    rcases Finset.mem_image.1 hv with ⟨s₂,hs₂,rfl⟩
    have hg_eq : g= s₁ + s₂ + s₀ + s₀ := by
      have h1 : g=(s₁ - s₀)+(s₂ - s₀):=by rw [← hvu];abel
      calc g=(s₁ - s₀)+(s₂ - s₀):=h1
        _=(s₁ - s₀)+(s₂ - s₀)+(s₀ + s₀ + s₀ + s₀):=by rw [zmod4_four_add,add_zero]
        _= s₁ + s₂ + s₀ + s₀ := by abel
    rw [hg_eq]
    exact hmem4 s₁ hs₁ s₂ hs₂ s₀ hs₀ s₀ hs₀
  · push Not at hhyp
    left
    by_cases hfib5 : ∃ t∈T,5≤(S.filter (fun s=>red42 s= t)).card
    · rcases hfib5 with ⟨tStar,_,hF5⟩
      set F:=S.filter (fun s=>red42 s= tStar)
      rcases Finset.card_pos.1 (by omega : 0< F.card) with ⟨s₀,hs₀F⟩
      have hs₀t : red42 s₀ = tStar:=(Finset.mem_filter.1 hs₀F).2
      let D : Finset (Fin 3→ ZMod 4):=F.image (fun s=>s - s₀)
      let G2 : Finset (Fin 3→ ZMod 4):=Finset.univ.filter (fun g=>red42 g=0)
      have hG2_card : G2.card=8:=card_red42_fiber 0
      have hD_card : D.card= F.card:=
        Finset.card_image_of_injective _ (fun a b h=>sub_left_inj.1 h)
      have hD_sub : D⊆G2:=by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨s,hsF,rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
        rw [red42_sub,(Finset.mem_filter.1 hsF).2,hs₀t,sub_self]
      have hD2 : ∀ w∈G2,∃ a∈F,∃ b∈F,w=(a - s₀)+(b - s₀):=by
        intro w hw
        let D':=D.image (fun u=>w - u)
        have hD'_card : D'.card= D.card:=
          Finset.card_image_of_injective _ (fun a b h=>by
            have := congrArg (fun v=>w - v) h;simpa using this)
        have hD'_sub : D'⊆G2:=by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨u,hu,rfl⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
          rw [red42_sub,(Finset.mem_filter.1 hw).2,(Finset.mem_filter.1 (hD_sub hu)).2,sub_self]
        have hinter : (D∩D').Nonempty:=by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hdisj:=Finset.disjoint_iff_inter_eq_empty.2 hempty
          have hle : (D∪D').card≤ G2.card:=Finset.card_le_card (Finset.union_subset hD_sub hD'_sub)
          rw [Finset.card_union_of_disjoint hdisj,hD'_card,hD_card,hG2_card] at hle
          omega
        rcases hinter with ⟨u,hu⟩
        rcases Finset.mem_inter.1 hu with ⟨hu1,hu2⟩
        rcases Finset.mem_image.1 hu1 with ⟨a,haF,rfl⟩
        rcases Finset.mem_image.1 hu2 with ⟨v,hvD,hvu⟩
        rcases Finset.mem_image.1 hvD with ⟨b,hbF,rfl⟩
        exact ⟨a,haF,b,hbF,by rw [← hvu];abel⟩
      have hcov : ∀ g : Fin 3→ ZMod 4,red42 g∈T+T→ g∈S4:=by
        intro g hg
        rcases Finset.mem_add.1 hg with ⟨t₁,ht₁,t₂,ht₂,ht12⟩
        rcases Finset.mem_image.1 ht₁ with ⟨x,hxS,rfl⟩
        rcases Finset.mem_image.1 ht₂ with ⟨y,hyS,rfl⟩
        have h2s0 : red42 (s₀ + s₀)=0:=by rw [red42_add,zmod2_self_add]
        have hwG2 : g - (x+y+(s₀ + s₀))∈G2:=by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
          rw [red42_sub,red42_add,red42_add,h2s0,add_zero,ht12,sub_self]
        rcases hD2 _ hwG2 with ⟨a,haF,b,hbF,hw⟩
        have hg_eq : g= x+y+a+b:=by
          have h1 : g= x+y+(s₀ + s₀)+((a - s₀)+(b - s₀)):=by
            rw [← hw];abel
          rw [h1];abel
        rw [hg_eq]
        exact hmem4 x hxS y hyS a (Finset.mem_filter.1 haF).1 b (Finset.mem_filter.1 hbF).1
      have hTT_ge : 7≤(T+T).card:=by
        apply zmod2_cube_not_in_hyperplane_four_pts hTne
        intro φ hφ0 a₀ hall
        rcases hhyp φ a₀ hφ0 with ⟨t,ht,hne⟩
        exact hne (hall t ht)
      let big:=Finset.univ.filter (fun g : Fin 3→ ZMod 4=>red42 g∈T+T)
      have hbig_sub : big⊆S4:=fun g hg=>hcov g (Finset.mem_filter.1 hg).2
      have hbig_card : big.card=8*(T+T).card:=by
        have h1 : big.card = ∑ v∈T+T,
            (Finset.univ.filter (fun g : Fin 3→ ZMod 4=>red42 g= v)).card:=by
          rw [Finset.card_eq_sum_card_image red42 big]
          have himg : big.image red42= T+T:=by
            ext v
            constructor
            · intro hv;rcases Finset.mem_image.1 hv with ⟨g,hg,rfl⟩;exact (Finset.mem_filter.1 hg).2
            · intro hv
              let g : Fin 3→ ZMod 4:=fun j=>((v j).val : ZMod 4)
              have hgv : red42 g= v:=by
                have h1 : ∀ a : ZMod 2,ZMod.castHom (by decide : 2∣4) (ZMod 2) (a.val : ZMod 4)= a:=by decide
                ext j;exact h1 (v j)
              exact Finset.mem_image.2 ⟨g,Finset.mem_filter.2 ⟨Finset.mem_univ _,by rw [hgv];exact hv⟩,hgv⟩
          rw [himg]
          refine Finset.sum_congr rfl fun v hv => ?_
          congr 1;ext g
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,big]
          constructor
          · exact fun h=>h.2
          · intro h;exact ⟨by rw [h];exact hv,h⟩
        rw [h1]
        simp_rw [card_red42_fiber,Finset.sum_const,smul_eq_mul,mul_comm]
      have hle:=Finset.card_le_card hbig_sub
      omega
    · push Not at hfib5
      have hT5 : 5≤ T.card:=by
        have hsum : S.card = ∑ t∈T,(S.filter (fun s=>red42 s= t)).card:=
          Finset.card_eq_sum_card_image red42 S
        have hle : S.card≤ T.card*4:=by
          rw [hsum]
          calc ∑ t∈T,(S.filter (fun s=>red42 s= t)).card
              ≤ ∑ _t∈T,4:=Finset.sum_le_sum fun t ht=>Nat.lt_succ_iff.1 (hfib5 t ht)
            _= T.card*4:=by simp [Finset.sum_const]
        omega
      have hTT_univ : ∀ v : Fin 3→ ZMod 2,v∈T+T:=by
        intro v
        let T':=T.image (fun t=>v - t)
        have hT'_card : T'.card= T.card:=
          Finset.card_image_of_injective _ (fun a b h=>by
            have := congrArg (fun w=>v - w) h;simpa using this)
        have hinter : (T∩T').Nonempty:=by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hdisj:=Finset.disjoint_iff_inter_eq_empty.2 hempty
          have hle : (T∪T').card≤ Fintype.card (Fin 3→ ZMod 2):=Finset.card_le_univ _
          have huniv : Fintype.card (Fin 3→ ZMod 2)=8:=by simp [ZMod.card]
          rw [Finset.card_union_of_disjoint hdisj,hT'_card] at hle
          omega
        rcases hinter with ⟨t₁,ht₁⟩
        rcases Finset.mem_inter.1 ht₁ with ⟨ht₁T,ht₁T'⟩
        rcases Finset.mem_image.1 ht₁T' with ⟨t₂,ht₂T,ht21⟩
        exact Finset.mem_add.2 ⟨t₁,ht₁T,t₂,ht₂T,by rw [← ht21];abel⟩
      have hfib3 : ∃ tStar∈T,3≤(S.filter (fun s=>red42 s= tStar)).card:=by
        by_contra hall;push Not at hall
        have hsum : S.card = ∑ t∈T,(S.filter (fun s=>red42 s= t)).card:=
          Finset.card_eq_sum_card_image red42 S
        have hle : S.card≤ T.card*2:=by
          rw [hsum]
          calc ∑ t∈T,(S.filter (fun s=>red42 s= t)).card
              ≤ ∑ _t∈T,2:=Finset.sum_le_sum fun t ht=>Nat.lt_succ_iff.1 (hall t ht)
            _= T.card*2:=by simp [Finset.sum_const]
        have hT8 : T.card≤8:=by
          calc T.card≤ Fintype.card (Fin 3→ ZMod 2):=Finset.card_le_univ _
            _=8:=by simp [ZMod.card]
        omega
      rcases hfib3 with ⟨tStar,_,hF3⟩
      set F:=S.filter (fun s=>red42 s= tStar)
      have h3pts : ∃ s₀∈F,∃ s₁∈F,∃ s₂∈F,s₀≠s₁∧s₀≠s₂∧s₁≠s₂ := by
        rcases Finset.card_pos.1 (by omega : 0< F.card) with ⟨s₀,hs₀⟩
        have hF1 : 2≤(F.erase s₀).card:=by rw [Finset.card_erase_of_mem hs₀];omega
        rcases Finset.card_pos.1 (by omega : 0<(F.erase s₀).card) with ⟨s₁,hs₁⟩
        have hF2 : 1≤((F.erase s₀).erase s₁).card:=by rw [Finset.card_erase_of_mem hs₁];omega
        rcases Finset.card_pos.1 (by omega : 0<((F.erase s₀).erase s₁).card) with ⟨s₂,hs₂⟩
        rcases Finset.mem_erase.1 hs₁ with ⟨h10,hs₁F⟩
        rcases Finset.mem_erase.1 hs₂ with ⟨h21,hs₂'⟩
        rcases Finset.mem_erase.1 hs₂' with ⟨h20,hs₂F⟩
        exact ⟨s₀,hs₀,s₁,hs₁F,s₂,hs₂F,h10.symm,h20.symm,h21.symm⟩
      rcases h3pts with ⟨s₀,hs₀F,s₁,hs₁F,s₂,hs₂F,h01,h02,h12⟩
      have hs₀S : s₀∈S:=(Finset.mem_filter.1 hs₀F).1
      have hs₁S : s₁∈S:=(Finset.mem_filter.1 hs₁F).1
      have hs₂S : s₂∈S:=(Finset.mem_filter.1 hs₂F).1
      have ht0 : red42 s₀ = tStar:=(Finset.mem_filter.1 hs₀F).2
      have ht1 : red42 s₁ = tStar:=(Finset.mem_filter.1 hs₁F).2
      have ht2 : red42 s₂ = tStar:=(Finset.mem_filter.1 hs₂F).2
      have hd1_r : red42 (s₁ - s₀)=0:=by rw [red42_sub,ht1,ht0,sub_self]
      have hd2_r : red42 (s₂ - s₀)=0:=by rw [red42_sub,ht2,ht0,sub_self]
      rcases exists_lift24_of_red42_eq_zero hd1_r with ⟨v₁,hv₁⟩
      rcases exists_lift24_of_red42_eq_zero hd2_r with ⟨v₂,hv₂⟩
      have hv12 : v₁≠v₂ := by
        intro h;rw [h] at hv₁
        exact h12 (sub_left_inj.1 (hv₁.symm.trans hv₂))
      let d₁ := s₁ - s₀
      let d₂ := s₂ - s₀
      let K₄ : Finset (Fin 3→ ZMod 4):={0,d₁,d₂,d₁ + d₂}
      have hK4_card : K₄.card=4:=by
        have h0d1 : (0 : Fin 3→ ZMod 4)≠d₁ := fun h=>h01 (sub_eq_zero.1 h.symm).symm
        have h0d2 : (0 : Fin 3→ ZMod 4)≠d₂ := fun h=>h02 (sub_eq_zero.1 h.symm).symm
        have hd1d2 : d₁≠d₂ := fun h=>h12 (sub_left_inj.1 h)
        have hd12_0 : d₁ + d₂≠0:=by
          intro h
          have : lift24 (v₁ + v₂)= lift24 0:=by
            rw [lift24_add,hv₁,hv₂,h];ext j;simp [lift24]
          have hv0:=lift24_injective this
          have : v₁ = v₂ := by
            have hneg : ∀ a : ZMod 2,-a= a:=by decide
            ext j;have hj:=congrFun hv0 j
            have h1:=eq_neg_of_add_eq_zero_left hj
            rw [hneg] at h1;exact h1
          exact hv12 this
        have hd12_1 : d₁ + d₂≠d₁ := fun h=>h0d2 (add_eq_left.1 h).symm
        have hd12_2 : d₁ + d₂≠d₂ := fun h=>h0d1 (add_eq_right.1 h).symm
        dsimp [K₄]
        rw [Finset.card_insert_of_notMem (by simp [h0d1,h0d2,hd12_0.symm]),
            Finset.card_insert_of_notMem (by simp [hd1d2,hd12_1.symm]),
            Finset.card_insert_of_notMem (by simp [hd12_2.symm]),
            Finset.card_singleton]
      have hK4_shift : ∀ x∈S,∀ y∈S,∀ k∈K₄,x+y+s₀ + s₀ + k∈S4:=by
        intro x hx y hy k hk
        simp only [K₄,Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl|rfl|rfl
        · simpa using hmem4 x hx y hy s₀ hs₀S s₀ hs₀S
        · have heq : x+y+s₀ + s₀ + d₁ = x+y+s₁ + s₀ := by dsimp [d₁];abel
          rw [heq];exact hmem4 x hx y hy s₁ hs₁S s₀ hs₀S
        · have heq : x+y+s₀ + s₀ + d₂ = x+y+s₂ + s₀ := by dsimp [d₂];abel
          rw [heq];exact hmem4 x hx y hy s₂ hs₂S s₀ hs₀S
        · have heq : x+y+s₀ + s₀ + (d₁ + d₂)= x+y+s₁ + s₂ := by dsimp [d₁,d₂];abel
          rw [heq];exact hmem4 x hx y hy s₁ hs₁S s₂ hs₂S
      rcases exists_ortho_dot2 v₁ v₂ with ⟨ψ,hψ0,hψ1,hψ2⟩
      rcases hhyp ψ (dot2 ψ tStar) hψ0 with ⟨t₃,ht₃T,hψ3⟩
      rcases Finset.mem_image.1 ht₃T with ⟨s₃,hs₃S,hs₃t⟩
      have hfib_ge4 : ∀ v : Fin 3→ ZMod 2,4≤(S4.filter (fun g=>red42 g= v)).card:=by
        intro v
        rcases Finset.mem_add.1 (hTT_univ v) with ⟨t₁,ht₁,t₂,ht₂,ht12⟩
        rcases Finset.mem_image.1 ht₁ with ⟨x,hxS,rfl⟩
        rcases Finset.mem_image.1 ht₂ with ⟨y,hyS,rfl⟩
        let img:=K₄.image (fun k=>x+y+s₀ + s₀ + k)
        have himg_card : img.card=4:=by
          rw [Finset.card_image_of_injective _ (fun a b h=>add_left_cancel h),hK4_card]
        have himg_sub : img⊆S4.filter (fun g=>red42 g= v):=by
          intro g hg
          rcases Finset.mem_image.1 hg with ⟨k,hk,rfl⟩
          refine Finset.mem_filter.2 ⟨hK4_shift x hxS y hyS k hk,?_⟩
          have hk0 : red42 k=0:=by
            simp only [K₄,Finset.mem_insert,Finset.mem_singleton] at hk
            rcases hk with rfl|rfl|rfl|rfl
            · ext j;simp [red42]
            · exact hd1_r
            · exact hd2_r
            · rw [red42_add,hd1_r,hd2_r,add_zero]
          rw [red42_add,red42_add,red42_add,red42_add,hk0,add_zero,add_assoc (red42 x+red42 y),
            zmod2_self_add,add_zero,ht12]
        exact le_trans (le_of_eq himg_card.symm) (Finset.card_le_card himg_sub)
      have hfib0_ge8 : 8≤(S4.filter (fun g=>red42 g=0)).card:=by
        let A0:=K₄.image (fun k=>s₀ + s₀ + s₀ + s₀ + k)
        let A1:=K₄.image (fun k=>s₃ + s₃ + s₀ + s₀ + k)
        have hA0_card : A0.card=4:=by
          rw [Finset.card_image_of_injective _ (fun a b h=>add_left_cancel h),hK4_card]
        have hA1_card : A1.card=4:=by
          rw [Finset.card_image_of_injective _ (fun a b h=>add_left_cancel h),hK4_card]
        have hA0_sub : A0⊆S4.filter (fun g=>red42 g=0):=by
          intro g hg
          rcases Finset.mem_image.1 hg with ⟨k,hk,rfl⟩
          refine Finset.mem_filter.2 ⟨hK4_shift s₀ hs₀S s₀ hs₀S k hk,?_⟩
          have hk0 : red42 k=0:=by
            simp only [K₄,Finset.mem_insert,Finset.mem_singleton] at hk
            rcases hk with rfl|rfl|rfl|rfl
            · ext j;simp [red42]
            · exact hd1_r
            · exact hd2_r
            · rw [red42_add,hd1_r,hd2_r,add_zero]
          rw [red42_add,red42_add,red42_add,red42_add,hk0,add_zero,zmod2_self_add,zero_add,zmod2_self_add]
        have hA1_sub : A1⊆S4.filter (fun g=>red42 g=0):=by
          intro g hg
          rcases Finset.mem_image.1 hg with ⟨k,hk,rfl⟩
          refine Finset.mem_filter.2 ⟨hK4_shift s₃ hs₃S s₃ hs₃S k hk,?_⟩
          have hk0 : red42 k=0:=by
            simp only [K₄,Finset.mem_insert,Finset.mem_singleton] at hk
            rcases hk with rfl|rfl|rfl|rfl
            · ext j;simp [red42]
            · exact hd1_r
            · exact hd2_r
            · rw [red42_add,hd1_r,hd2_r,add_zero]
          rw [red42_add,red42_add,red42_add,red42_add,hk0,add_zero,zmod2_self_add,zero_add,zmod2_self_add]
        have hdisj : Disjoint A0 A1:=by
          rw [Finset.disjoint_left]
          intro g hg0 hg1
          rcases Finset.mem_image.1 hg0 with ⟨k₀,hk₀,rfl⟩
          rcases Finset.mem_image.1 hg1 with ⟨k₁,hk₁,heq⟩
          have hK4_ortho : ∀ k∈K₄,∃ w : Fin 3→ ZMod 2,lift24 w= k∧dot2 ψ w=0:=by
            intro k hk
            simp only [K₄,Finset.mem_insert,Finset.mem_singleton] at hk
            rcases hk with rfl|rfl|rfl|rfl
            · exact ⟨0,by ext j;simp [lift24],by simp [dot2]⟩
            · exact ⟨v₁,hv₁,hψ1⟩
            · exact ⟨v₂,hv₂,hψ2⟩
            · exact ⟨v₁ + v₂,by rw [lift24_add,hv₁,hv₂],by rw [dot2_add,hψ1,hψ2,add_zero]⟩
          rcases hK4_ortho k₀ hk₀ with ⟨w₀,hw₀,hψw0⟩
          rcases hK4_ortho k₁ hk₁ with ⟨w₁,hw₁,hψw1⟩
          have hdiff : (s₃ - s₀)+(s₃ - s₀)= k₀ - k₁ := by
            have hsub : (s₃ - s₀)+(s₃ - s₀)=(s₃ + s₃ + s₀ + s₀) - (s₀ + s₀ + s₀ + s₀):=by
              rw [zmod4_four_add,sub_zero]
              have h1 : ∀ a b : ZMod 4,(a - b)+(a - b)= a+a+b+b:=by decide
              ext j;exact h1 (s₃ j) (s₀ j)
            rw [hsub]
            calc (s₃ + s₃ + s₀ + s₀) - (s₀ + s₀ + s₀ + s₀)
                = (s₃ + s₃ + s₀ + s₀ + k₁) - (s₀ + s₀ + s₀ + s₀) - k₁ := by abel
              _=(s₀ + s₀ + s₀ + s₀ + k₀) - (s₀ + s₀ + s₀ + s₀) - k₁ := by rw [heq]
              _= k₀ - k₁ := by abel
          have h2w : lift24 (red42 (s₃ - s₀))= lift24 (w₀ + w₁):=by
            rw [lift24_red42,hdiff,lift24_add,hw₀,hw₁]
            have hneg : -k₁ = k₁ := by
              rw [← hw₁]
              have h1 : ∀ a : ZMod 2,-((2 : ZMod 4)*(a.val : ZMod 4))=(2 : ZMod 4)*(a.val : ZMod 4):=by
                decide
              ext j;exact h1 (w₁ j)
            rw [sub_eq_add_neg,hneg]
          have hred_eq:=lift24_injective h2w
          have hdot:=congrArg (dot2 ψ) hred_eq
          rw [red42_sub,dot2_sub,hs₃t,ht0,dot2_add,hψw0,hψw1,add_zero] at hdot
          exact hψ3 (sub_eq_zero.1 hdot)
        calc 8= A0.card+A1.card:=by omega
          _=(A0∪A1).card:=(Finset.card_union_of_disjoint hdisj).symm
          _≤(S4.filter (fun g=>red42 g=0)).card:=
              Finset.card_le_card (Finset.union_subset hA0_sub hA1_sub)
      have hpart:=Finset.card_eq_sum_card_fiberwise (f:=red42) (s:=S4)
        (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
      rw [hpart,← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3→ ZMod 2))]
      have hrest : 28 ≤ ∑ v∈Finset.univ.erase (0 : Fin 3→ ZMod 2),
          (S4.filter (fun g=>red42 g= v)).card:=by
        have hcard7 : (Finset.univ.erase (0 : Fin 3→ ZMod 2)).card=7:=by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _)];simp [ZMod.card]
        calc 28=(Finset.univ.erase (0 : Fin 3→ ZMod 2)).card*4:=by rw [hcard7]
          _ = ∑ _v∈Finset.univ.erase (0 : Fin 3→ ZMod 2),4:=by simp [Finset.sum_const]
          _ ≤ ∑ v∈Finset.univ.erase (0 : Fin 3→ ZMod 2),(S4.filter (fun g=>red42 g= v)).card:=
              Finset.sum_le_sum fun v _=>hfib_ge4 v
      omega
lemma d3_m4 {B : Finset (Fin 3→ ℤ)} (hB : LatConv B)
    (h16 : ∀ x∈B,∀ y∈B,(∀ j : Fin 3,(16 : ℤ)∣x j - y j)→ x= y) :
    B.card≤16*N3 4 B∨33≤ N3 4 B:=by
  let mod4 : (Fin 3→ ℤ)→(Fin 3→ ZMod 4):=fun z j=>(z j : ZMod 4)
  have hN3_def : N3 4 B=(B.image mod4).card:=rfl
  rw [hN3_def]
  by_cases hall : ∀ c∈B.image mod4,(B.filter (fun z=>mod4 z= c)).card≤16
  · left
    rw [Finset.card_eq_sum_card_image mod4 B]
    calc ∑ c∈B.image mod4,(B.filter (fun z=>mod4 z= c)).card
        ≤ ∑ _c∈B.image mod4,16:=Finset.sum_le_sum fun c hc=>hall c hc
      _=(B.image mod4).card*16:=by simp [Finset.sum_const]
      _=16*(B.image mod4).card:=Nat.mul_comm _ _
  · right
    push Not at hall
    rcases hall with ⟨c,_,hc_gt⟩
    let F:=B.filter (fun z=>mod4 z= c)
    have hF_ge : 17≤ F.card:=hc_gt
    rcases Finset.card_pos.1 (by omega : 0< F.card) with ⟨x₀,hx₀F⟩
    have hx₀B : x₀∈B:=(Finset.mem_filter.1 hx₀F).1
    have hx₀c : mod4 x₀ = c:=(Finset.mem_filter.1 hx₀F).2
    let u : (Fin 3→ ℤ)→(Fin 3→ ℤ):=fun x j=>(x j - x₀ j)/4
    have hu_mul : ∀ x∈F,∀ j : Fin 3,4*u x j= x j - x₀ j:=by
      intro x hx j
      have hdvd : ((4 : ℕ) : ℤ)∣x j - x₀ j:=by
        rw [dvd_zmod]
        exact congrFun ((Finset.mem_filter.1 hx).2.trans hx₀c.symm) j
      exact Int.mul_ediv_cancel' hdvd
    let S : Finset (Fin 3→ ZMod 4):=F.image (fun x=>mod4 (u x))
    have hS_card : S.card= F.card:=by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      apply h16 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
      intro j
      have hd4 : ((4 : ℕ) : ℤ)∣u x j - u y j:=(dvd_zmod 4 _ _).2 (congrFun hxy j)
      rcases hd4 with ⟨k,hk⟩
      refine ⟨k,?_⟩
      have h1:=hu_mul x hx j
      have h2:=hu_mul y hy j
      push_cast at hk
      linarith
    have hS_ge : 17≤ S.card:=by omega
    have hS4_sub : (S+S+S+S).image (fun g=>c+g)⊆B.image mod4:=by
      intro g hg
      rcases Finset.mem_image.1 hg with ⟨s,hs,rfl⟩
      rcases Finset.mem_add.1 hs with ⟨s123,hs123,s4,hs4,rfl⟩
      rcases Finset.mem_add.1 hs123 with ⟨s12,hs12,s3,hs3,rfl⟩
      rcases Finset.mem_add.1 hs12 with ⟨s1,hs1,s2,hs2,rfl⟩
      rcases Finset.mem_image.1 hs1 with ⟨x₁,hx₁,rfl⟩
      rcases Finset.mem_image.1 hs2 with ⟨x₂,hx₂,rfl⟩
      rcases Finset.mem_image.1 hs3 with ⟨x₃,hx₃,rfl⟩
      rcases Finset.mem_image.1 hs4 with ⟨x₄,hx₄,rfl⟩
      let z : Fin 3→ ℤ:=fun j=>x₀ j+u x₁ j+u x₂ j+u x₃ j+u x₄ j
      have hzB : z∈B:=by
        apply hB.mem_of_avg (m:=4) (by decide)
          (fun i=>match i with|⟨0,_⟩=>x₁ | ⟨1,_⟩=>x₂ | ⟨2,_⟩=>x₃ | ⟨3,_⟩=>x₄)
          (fun i=>by
            fin_cases i
            · exact (Finset.mem_filter.1 hx₁).1
            · exact (Finset.mem_filter.1 hx₂).1
            · exact (Finset.mem_filter.1 hx₃).1
            · exact (Finset.mem_filter.1 hx₄).1)
        intro j
        rw [Fin.sum_univ_four]
        have h1:=hu_mul x₁ hx₁ j
        have h2:=hu_mul x₂ hx₂ j
        have h3:=hu_mul x₃ hx₃ j
        have h4:=hu_mul x₄ hx₄ j
        dsimp [z];linarith
      refine Finset.mem_image.2 ⟨z,hzB,?_⟩
      ext j
      have hxc : (x₀ j : ZMod 4)= c j:=congrFun hx₀c j
      simp only [mod4,z,Pi.add_apply,Int.cast_add,hxc]
      ring
    rcases sum4_z4 hS_ge with h33|⟨φ,_,hφ0,_,hH_sub⟩
    · calc 33≤(S+S+S+S).card:=h33
        _=((S+S+S+S).image (fun g=>c+g)).card:=
            (Finset.card_image_of_injective _ (fun a b h=>add_left_cancel h)).symm
        _≤(B.image mod4).card:=Finset.card_le_card hS4_sub
    · let Hc : Finset (Fin 3→ ZMod 4):=Finset.univ.filter (fun g=>dot2 φ (red42 (g - c))=0)
      have hHc_card : Hc.card=32:=card_hyperplane_zmod4 φ c hφ0
      have hHc_sub : Hc⊆B.image mod4:=by
        intro g hg
        have h0 : dot2 φ (red42 (g - c))=0:=(Finset.mem_filter.1 hg).2
        have hmem:=hH_sub (g - c) h0
        exact hS4_sub (Finset.mem_image.2 ⟨g - c,hmem,add_sub_cancel c g⟩)
      by_cases hex : ∃ g∈B.image mod4,g∉Hc
      · rcases hex with ⟨g,hgB,hgHc⟩
        have hsub : insert g Hc⊆B.image mod4:=Finset.insert_subset_iff.2 ⟨hgB,hHc_sub⟩
        have hle:=Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hgHc,hHc_card] at hle
        exact hle
      · push Not at hex
        let L : (Fin 3→ ℤ)→ ℤ:=fun z=>
          ((φ 0).val : ℤ)*(z 0 - x₀ 0)+((φ 1).val : ℤ)*(z 1 - x₀ 1)+((φ 2).val : ℤ)*(z 2 - x₀ 2)
        have hL_even : ∀ z∈B,((2 : ℕ) : ℤ)∣L z:=by
          intro z hz
          have hzHc : mod4 z∈Hc:=hex (mod4 z) (Finset.mem_image_of_mem _ hz)
          have h0 : dot2 φ (red42 (mod4 z - c))=0:=(Finset.mem_filter.1 hzHc).2
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hcast_eq : (L z : ZMod 2)= dot2 φ (red42 (mod4 z - c)):=by
            have hred : ∀ j : Fin 3,red42 (mod4 z - c) j=((z j - x₀ j : ℤ) : ZMod 2):=by
              intro j
              have hxc : (x₀ j : ZMod 4)= c j:=congrFun hx₀c j
              simp only [red42,Pi.sub_apply,mod4,← hxc,map_sub,map_intCast,Int.cast_sub]
            simp only [L,dot2,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,hred]
          rw [hcast_eq,h0]
        have hL_const : ∀ x∈B,∀ y∈B,red42 (mod4 x)= red42 (mod4 y) →
            (L x : ZMod 4)=(L y : ZMod 4):=by
          intro x hx y hy hxy
          let m : Fin 3→ ℤ:=fun j=>(x j+y j)/2
          have hm_mul : ∀ j : Fin 3,2*m j= x j+y j:=by
            intro j
            have hd2 : ((2 : ℕ) : ℤ)∣x j+y j:=by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add]
              have hj:=congrFun hxy j
              simp only [red42,mod4,map_intCast] at hj
              rw [hj]
              have h1 : ∀ a : ZMod 2,a+a=0:=by decide
              exact h1 (y j : ZMod 2)
            exact Int.mul_ediv_cancel' hd2
          have hmB : m∈B:=by
            apply hB.mem_of_avg (m:=2) (by decide)
              (fun i=>match i with|⟨0,_⟩=>x|⟨1,_⟩=>y)
              (fun i=>by fin_cases i;exact hx;exact hy)
            intro j;rw [Fin.sum_univ_two];exact hm_mul j
          have hLm_even : ((2 : ℕ) : ℤ)∣L m:=hL_even m hmB
          have h2Lm : 2*L m= L x+L y:=by
            have h0:=hm_mul 0;have h1:=hm_mul 1;have h2:=hm_mul 2
            dsimp [L]
            linear_combination ((φ 0).val : ℤ)*h0+((φ 1).val : ℤ)*h1+((φ 2).val : ℤ)*h2
          have h4_add : ((4 : ℕ) : ℤ)∣L x+L y:=by
            rcases hLm_even with ⟨k,hk⟩;exact ⟨k,by norm_num at hk ⊢;linarith⟩
          have h4_sub : ((4 : ℕ) : ℤ)∣L x - L y:=by
            rcases hL_even y hy with ⟨ky,hky⟩
            rcases h4_add with ⟨k,hk⟩
            exact ⟨k - ky,by norm_num at hky hk ⊢;linarith⟩
          exact (dvd_zmod 4 (L x) (L y)).1 h4_sub
        let Lmod4 : (Fin 3→ ZMod 4)→ ZMod 4:=fun g=>
          ((φ 0).val : ZMod 4)*(g 0 - c 0)+((φ 1).val : ZMod 4)*(g 1 - c 1) +
            ((φ 2).val : ZMod 4)*(g 2 - c 2)
        have hL_eq_Lmod4 : ∀ z : Fin 3→ ℤ,(L z : ZMod 4)= Lmod4 (mod4 z):=by
          intro z
          have h0 : (x₀ 0 : ZMod 4)= c 0:=congrFun hx₀c 0
          have h1 : (x₀ 1 : ZMod 4)= c 1:=congrFun hx₀c 1
          have h2 : (x₀ 2 : ZMod 4)= c 2:=congrFun hx₀c 2
          simp only [L,Lmod4,mod4,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
            ← h0,← h1,← h2]
        have hfib_le4 : ∀ v : Fin 3→ ZMod 2,
            ((B.image mod4).filter (fun g=>red42 g= v)).card ≤
              if dot2 φ (v - red42 c)=0 then 4 else 0:=by
          intro v
          by_cases hv : dot2 φ (v - red42 c)=0
          · rw [if_pos hv]
            by_cases hne : ((B.image mod4).filter (fun g=>red42 g= v)).Nonempty
            · rcases hne with ⟨g₀,hg₀⟩
              rcases Finset.mem_filter.1 hg₀ with ⟨hg₀B,hg₀v⟩
              rcases Finset.mem_image.1 hg₀B with ⟨z₀,hz₀B,rfl⟩
              have hsub : (B.image mod4).filter (fun g=>red42 g= v) ⊆
                  Finset.univ.filter (fun g : Fin 3→ ZMod 4=>red42 g= v∧Lmod4 g= Lmod4 (mod4 z₀)):=by
                intro g hg
                rcases Finset.mem_filter.1 hg with ⟨hgB,hgv⟩
                rcases Finset.mem_image.1 hgB with ⟨z,hzB,rfl⟩
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _,hgv,?_⟩
                rw [← hL_eq_Lmod4,← hL_eq_Lmod4]
                exact hL_const z hzB z₀ hz₀B (hgv.trans hg₀v.symm)
              exact le_trans (Finset.card_le_card hsub)
                (card_fiber_linear_zmod4 φ c v (Lmod4 (mod4 z₀)) hφ0)
            · rw [Finset.not_nonempty_iff_eq_empty] at hne;rw [hne];simp
          · rw [if_neg hv,Nat.le_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
            intro g hgB hgv
            have hgHc : dot2 φ (red42 (g - c))=0:=(Finset.mem_filter.1 (hex g hgB)).2
            rw [red42_sub,hgv] at hgHc
            exact hv hgHc
        have hcard_le16 : (B.image mod4).card≤16:=by
          have hpart:=Finset.card_eq_sum_card_fiberwise (f:=red42) (s:=B.image mod4)
            (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
          rw [hpart]
          calc ∑ v : Fin 3→ ZMod 2,((B.image mod4).filter (fun g=>red42 g= v)).card
              ≤ ∑ v : Fin 3→ ZMod 2,(if dot2 φ (v - red42 c)=0 then 4 else 0):=
                Finset.sum_le_sum fun v _=>hfib_le4 v
            _=16:=by
                have hsum16 : ∀ (ψ v₀ : Fin 3→ ZMod 2),ψ≠0 →
                    (∑ v : Fin 3→ ZMod 2,if dot2 ψ (v - v₀)=0 then (4 : ℕ) else 0)=16:=by
                  decide
                exact hsum16 φ (red42 c) hφ0
        have hge32 : 32≤(B.image mod4).card:=by rw [← hHc_card];exact Finset.card_le_card hHc_sub
        omega
lemma slice_dec {A : Finset (Fin 4→ ℤ)} (hA : LatConv A) (q : ℕ) :
    let slice : ℤ→ Finset (Fin 3→ ℤ):=
      fun t=>(A.filter (fun z=>z 3= t)).image (fun z (i : Fin 3)=>z i.castSucc)
    let ts : Finset ℤ:=A.image (fun z=>z 3)
    (∀ t∈ts,LatConv (slice t)) ∧
    A.card = ∑ t∈ts,(slice t).card ∧
    Dcount 3 q A = ∑ t∈ts,N3 q (slice t):=by
  intro slice ts
  refine ⟨?_,?_,?_⟩
  · intro t _ w hw
    let emb : (Fin 3→ ℤ)→(Fin 4→ ℤ):=fun u=>Fin.snoc u t
    let embR : Space 3→ Space 4:=fun u=>Fin.snoc u (t : ℝ)
    have hsub_emb : (fun u : Fin 3→ ℤ=>(fun i : Fin 3=>(u i : ℝ))) '' (slice t : Set (Fin 3→ ℤ)) ⊆
        embR ⁻¹' ((fun z : Fin 4→ ℤ=>(fun i : Fin 4=>(z i : ℝ))) '' (A : Set (Fin 4→ ℤ))):=by
      rintro _ ⟨u,hu,rfl⟩
      rcases Finset.mem_image.1 hu with ⟨z,hzF,rfl⟩
      rcases Finset.mem_filter.1 hzF with ⟨hzA,hzt⟩
      refine ⟨z,hzA,?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · dsimp only [embR]
        rw [show z (Fin.last 3)= t from hzt,Fin.snoc_last]
      · intro j;simp [embR]
    rw [convexHull_eq] at hw
    rcases hw with ⟨ι,s,f,zf,hf0,hf1,hzf,hcm⟩
    have hsnoc_mem : emb w∈A:=by
      apply hA
      rw [convexHull_eq]
      refine ⟨ι,s,f,fun a=>embR (zf a),hf0,hf1,fun a ha => ?_,?_⟩
      · exact hsub_emb (hzf a ha)
      · rw [Finset.centerMass_eq_of_sum_1 _ _ hf1] at hcm ⊢
        ext i
        rw [Finset.sum_apply]
        refine Fin.lastCases ?_ ?_ i
        · simp only [Pi.smul_apply,smul_eq_mul,embR,Fin.snoc_last,← Finset.sum_mul,hf1,one_mul,emb]
        · intro j
          have hj:=congrFun hcm j
          rw [Finset.sum_apply] at hj
          simpa [embR,emb] using hj
    refine Finset.mem_image.2 ⟨emb w,Finset.mem_filter.2 ⟨hsnoc_mem,?_⟩,?_⟩
    · simp [emb,Fin.snoc]
    · ext j;simp [emb]
  · rw [Finset.card_eq_sum_card_image (fun z : Fin 4→ ℤ=>z 3) A]
    refine Finset.sum_congr rfl fun t _ => ?_
    symm
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx3 : x (Fin.last 3)= t:=(Finset.mem_filter.1 hx).2
    have hy3 : y (Fin.last 3)= t:=(Finset.mem_filter.1 hy).2
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact hx3.trans hy3.symm
    · intro j;exact congrFun hxy j
  · dsimp [Dcount,N3]
    let lastCoord : (Fin 4→(ZMod q ⊕ ℤ))→ ℤ:=
      fun f=>match f 3 with|Sum.inl _=>0|Sum.inr n=>n
    have hlast_res : ∀ z : Fin 4→ ℤ,lastCoord (resKey 3 q z)= z 3:=by
      intro z;simp [lastCoord,resKey]
    have himg : (A.image (resKey 3 q)).image lastCoord= ts:=by
      rw [Finset.image_image]
      exact Finset.image_congr fun z _=>hlast_res z
    rw [Finset.card_eq_sum_card_image lastCoord (A.image (resKey 3 q)),himg]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.card_bij
      (fun f _ j=>match f j.castSucc with|Sum.inl c=>c|Sum.inr _=>0) ?_ ?_ ?_
    · intro f hf
      rcases Finset.mem_filter.1 hf with ⟨hfA,hft⟩
      rcases Finset.mem_image.1 hfA with ⟨z,hzA,rfl⟩
      rw [hlast_res] at hft
      refine Finset.mem_image.2 ⟨fun j=>z j.castSucc,
        Finset.mem_image.2 ⟨z,Finset.mem_filter.2 ⟨hzA,hft⟩,rfl⟩,?_⟩
      ext j;simp [resKey,j.isLt]
    · intro f₁ hf₁ f₂ hf₂ heq
      rcases Finset.mem_filter.1 hf₁ with ⟨hf₁A,hft₁⟩
      rcases Finset.mem_filter.1 hf₂ with ⟨hf₂A,hft₂⟩
      rcases Finset.mem_image.1 hf₁A with ⟨z₁,_,rfl⟩
      rcases Finset.mem_image.1 hf₂A with ⟨z₂,_,rfl⟩
      rw [hlast_res] at hft₁ hft₂
      ext i
      refine Fin.lastCases ?_ ?_ i
      · change resKey 3 q z₁ 3= resKey 3 q z₂ 3
        simp [resKey,hft₁,hft₂]
      · intro j
        have hj:=congrFun heq j
        simp only [resKey,j.isLt,↓reduceIte,Fin.val_castSucc] at hj ⊢
        exact congrArg Sum.inl hj
    · intro g hg
      rcases Finset.mem_image.1 hg with ⟨u,hu,rfl⟩
      rcases Finset.mem_image.1 hu with ⟨z,hzF,rfl⟩
      rcases Finset.mem_filter.1 hzF with ⟨hzA,hzt⟩
      refine ⟨resKey 3 q z,Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hzA,by rw [hlast_res];exact hzt⟩,?_⟩
      ext j;simp [resKey,j.isLt]
lemma d4_m3 {A : Finset (Fin 4→ ℤ)} (hA : LatConv A)
    (h7 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(7 : ℤ)∣x j - y j)→ x= y)
    (h9 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(9 : ℤ)∣x j - y j)→ x= y) :
    A.card≤13*Dcount 3 3 A:=by
  have ⟨hconv,hcard,hD⟩:=slice_dec hA 3
  rw [hcard,hD,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  apply d3_m3 (hconv t ht)
  · intro u hu v hv hdvd
    rcases Finset.mem_image.1 hu with ⟨x,hxF,rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y,hyF,rfl⟩
    rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
    rcases Finset.mem_filter.1 hyF with ⟨hyA,hyt⟩
    have hxy:=h7 x hxA y hyA fun j=>by
      refine Fin.lastCases ?_ ?_ j
      · have h1 : x (Fin.last 3)= t:=hxt
        have h2 : y (Fin.last 3)= t:=hyt
        rw [h1,h2,sub_self];exact dvd_zero _
      · intro i;exact hdvd i
    subst hxy;rfl
  · intro u hu v hv hdvd
    rcases Finset.mem_image.1 hu with ⟨x,hxF,rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y,hyF,rfl⟩
    rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
    rcases Finset.mem_filter.1 hyF with ⟨hyA,hyt⟩
    have hxy:=h9 x hxA y hyA fun j=>by
      refine Fin.lastCases ?_ ?_ j
      · have h1 : x (Fin.last 3)= t:=hxt
        have h2 : y (Fin.last 3)= t:=hyt
        rw [h1,h2,sub_self];exact dvd_zero _
      · intro i;exact hdvd i
    subst hxy;rfl
lemma d4_9994 {A : Finset (Fin 4→ ℤ)} (hA : LatConv A)
    (h9 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(9 : ℤ)∣x j - y j)→ x= y)
    (h16 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(16 : ℤ)∣x j - y j)→ x= y) :
    33*A.card≤729*Dcount 3 4 A:=by
  have ⟨hconv,hcard,hD⟩:=slice_dec hA 4
  rw [hcard,hD,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  set B:=(A.filter (fun z=>z 3= t)).image (fun z (i : Fin 3)=>z i.castSucc)
  have hB16 : ∀ u∈B,∀ v∈B,(∀ j : Fin 3,(16 : ℤ)∣u j - v j)→ u= v:=by
    intro u hu v hv hdvd
    rcases Finset.mem_image.1 hu with ⟨x,hxF,rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y,hyF,rfl⟩
    rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
    rcases Finset.mem_filter.1 hyF with ⟨hyA,hyt⟩
    have hxy:=h16 x hxA y hyA fun j=>by
      refine Fin.lastCases ?_ ?_ j
      · have h1 : x (Fin.last 3)= t:=hxt
        have h2 : y (Fin.last 3)= t:=hyt
        rw [h1,h2,sub_self];exact dvd_zero _
      · intro i;exact hdvd i
    subst hxy;rfl
  have hB_le : B.card≤729:=by
    let mod9 : (Fin 3→ ℤ)→(Fin 3→ ZMod 9):=fun z j=>(z j : ZMod 9)
    have hinj9 : Set.InjOn mod9 (B : Set (Fin 3→ ℤ)):=by
      intro u hu v hv huv
      rcases Finset.mem_image.1 hu with ⟨x,hxF,rfl⟩
      rcases Finset.mem_image.1 hv with ⟨y,hyF,rfl⟩
      rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
      rcases Finset.mem_filter.1 hyF with ⟨hyA,hyt⟩
      have hxy:=h9 x hxA y hyA fun j=>by
        refine Fin.lastCases ?_ ?_ j
        · have h1 : x (Fin.last 3)= t:=hxt
          have h2 : y (Fin.last 3)= t:=hyt
          rw [h1,h2,sub_self];exact dvd_zero _
        · intro i
          exact (dvd_zmod 9 _ _).2 (congrFun huv i)
      subst hxy;rfl
    calc B.card=(B.image mod9).card:=(Finset.card_image_of_injOn hinj9).symm
      _≤ Fintype.card (Fin 3→ ZMod 9):=Finset.card_le_univ _
      _=729:=by simp [ZMod.card]
  rcases d3_m4 (hconv t ht) hB16 with h1|h2
  · omega
  · rw [mul_comm 729];exact Nat.mul_le_mul h2 hB_le
lemma d4_10994 {A : Finset (Fin 4→ ℤ)} (hA : LatConv A)
    (h10 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(10 : ℤ)∣x j - y j)→ x= y)
    (h16 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(16 : ℤ)∣x j - y j)→ x= y)
    (h9_1 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(9 : ℤ)∣x j - y j) → ∀ j : Fin 4,1≤ j.val→ x j= y j) :
    33*A.card≤810*Dcount 3 4 A:=by
  have ⟨hconv,hcard,hD⟩:=slice_dec hA 4
  rw [hcard,hD,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  set B:=(A.filter (fun z=>z 3= t)).image (fun z (i : Fin 3)=>z i.castSucc)
  have hB16 : ∀ u∈B,∀ v∈B,(∀ j : Fin 3,(16 : ℤ)∣u j - v j)→ u= v:=by
    intro u hu v hv hdvd
    rcases Finset.mem_image.1 hu with ⟨x,hxF,rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y,hyF,rfl⟩
    rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
    rcases Finset.mem_filter.1 hyF with ⟨hyA,hyt⟩
    have hxy:=h16 x hxA y hyA fun j=>by
      refine Fin.lastCases ?_ ?_ j
      · have h1 : x (Fin.last 3)= t:=hxt
        have h2 : y (Fin.last 3)= t:=hyt
        rw [h1,h2,sub_self];exact dvd_zero _
      · intro i;exact hdvd i
    subst hxy;rfl
  have hB_le : B.card≤810:=by
    have hB_eq10 : B.card= Dcount 1 10 B:=by
      rw [← Dcount_zero 10 B]
      apply Dcount_btw (by omega : 0≤1)
      intro u hu v hv hdvd j _
      rcases Finset.mem_image.1 hu with ⟨x,hxF,rfl⟩
      rcases Finset.mem_image.1 hv with ⟨y,hyF,rfl⟩
      rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
      rcases Finset.mem_filter.1 hyF with ⟨hyA,hyt⟩
      have hxy:=h10 x hxA y hyA fun k=>by
        refine Fin.lastCases ?_ ?_ k
        · have h1 : x (Fin.last 3)= t:=hxt
          have h2 : y (Fin.last 3)= t:=hyt
          rw [h1,h2,sub_self];exact dvd_zero _
        · intro i;exact hdvd i
      subst hxy;rfl
    have hB_eq9 : Dcount 1 9 B= Dcount 3 9 B:=by
      apply Dcount_full (by omega : 1≤3)
      intro u hu v hv hdvd j hj
      rcases Finset.mem_image.1 hu with ⟨x,hxF,rfl⟩
      rcases Finset.mem_image.1 hv with ⟨y,hyF,rfl⟩
      rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
      rcases Finset.mem_filter.1 hyF with ⟨hyA,hyt⟩
      exact h9_1 x hxA y hyA (fun k=>by
        refine Fin.lastCases ?_ ?_ k
        · have h1 : x (Fin.last 3)= t:=hxt
          have h2 : y (Fin.last 3)= t:=hyt
          rw [h1,h2,sub_self];exact dvd_zero _
        · intro i;exact hdvd i) j.castSucc hj
    have hdm:=rank1_dm (by decide : 0<3) (by decide : 0<9) (by decide : 9≤10) (hconv t ht)
    have h9le : Dcount 3 9 B≤729:=by
      simpa using Dcount_full_le_pow (d:=3) (q:=9) (by decide) B
    rw [← hB_eq10,hB_eq9] at hdm
    omega
  rcases d3_m4 (hconv t ht) hB16 with h1|h2
  · omega
  · rw [mul_comm 810];exact Nat.mul_le_mul h2 hB_le
end OMA.P
namespace OMA.P.Planar
open scoped BigOperators Pointwise
open Set OMA.S_arxiv_2603_00007
lemma fin2_cases (j : Fin 2) : j=0∨j=1:=by fin_cases j <;> simp
lemma dvd_zmod (q : ℕ) (a b : ℤ) :
    (q : ℤ)∣a - b↔(a : ZMod q)=(b : ZMod q):=by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
lemma neg_sub_zmod (r : ℕ) (y : Fin r) : ((-(r - y.val : ℕ) : ℤ) : ZMod r)=(y.val : ZMod r):=by
  have : ((y.val : ℤ) : ZMod r)=(y.val : ZMod r):=by simp
  rw [← this,← dvd_zmod r]
  refine ⟨-1,?_⟩;omega
def castZ2 (z : Fin 2→ ℤ) : Space 2:=fun i=>(z i : ℝ)
lemma castZ2_injective : Function.Injective castZ2:=by
  intro x y h;ext i
  exact Int.cast_injective (congrFun h i)
def LatConv2 (B : Finset (Fin 2→ ℤ)) : Prop:=
  ∀ z : Fin 2→ ℤ,castZ2 z∈convexHull ℝ (castZ2 '' (B : Set (Fin 2→ ℤ)))→ z∈B
lemma LatConv2.mem_of_convex3 {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    {p q r : Fin 2→ ℤ} (hp : p∈B) (hq : q∈B) (hr : r∈B)
    {a b c : ℝ} (ha : 0≤ a) (hb : 0≤ b) (hc : 0≤ c) (hsum : a+b+c=1)
    (z : Fin 2→ ℤ) (hz : ∀ i : Fin 2,(z i : ℝ)= a*(p i : ℝ)+b*(q i : ℝ)+c*(r i : ℝ)) :
    z∈B:=by
  apply hB
  rw [convexHull_eq]
  let w : Fin 3→ ℝ := ![a,b,c]
  let pts : Fin 3→ Space 2 := ![castZ2 p,castZ2 q,castZ2 r]
  have hw1 : ∑ j : Fin 3,w j=1:=by simp [w,Fin.sum_univ_three,hsum]
  refine ⟨Fin 3,Finset.univ,w,pts,
    fun j _=>by fin_cases j <;> simp [w,ha,hb,hc],
    hw1,
    fun j _=>by fin_cases j;exact ⟨p,hp,rfl⟩;exact ⟨q,hq,rfl⟩;exact ⟨r,hr,rfl⟩,?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
  ext i
  rw [Finset.sum_apply,Fin.sum_univ_three]
  simpa [w,pts,castZ2,Pi.smul_apply,smul_eq_mul] using (hz i).symm
lemma LatConv2.mem_of_convex4 {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    {p0 p1 p2 p3 : Fin 2→ ℤ} (h0 : p0∈B) (h1 : p1∈B) (h2 : p2∈B) (h3 : p3∈B)
    {w0 w1 w2 w3 : ℝ} (hw0 : 0≤ w0) (hw1 : 0≤ w1) (hw2 : 0≤ w2) (hw3 : 0≤ w3)
    (hsum : w0+w1+w2+w3=1)
    (z : Fin 2→ ℤ)
    (hz : ∀ i : Fin 2,(z i : ℝ)= w0*(p0 i : ℝ)+w1*(p1 i : ℝ)+w2*(p2 i : ℝ)+w3*(p3 i : ℝ)) :
    z∈B:=by
  apply hB
  rw [convexHull_eq]
  let w : Fin 4→ ℝ := ![w0,w1,w2,w3]
  let pts : Fin 4→ Space 2 := ![castZ2 p0,castZ2 p1,castZ2 p2,castZ2 p3]
  have hws : ∑ j : Fin 4,w j=1:=by simp [w,Fin.sum_univ_four,hsum]
  refine ⟨Fin 4,Finset.univ,w,pts,
    fun j _=>by fin_cases j <;> simp [w,hw0,hw1,hw2,hw3],
    hws,
    fun j _=>by fin_cases j;exact ⟨p0,h0,rfl⟩;exact ⟨p1,h1,rfl⟩;exact ⟨p2,h2,rfl⟩;exact ⟨p3,h3,rfl⟩,?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hws]
  ext i
  rw [Finset.sum_apply,Fin.sum_univ_four]
  simpa [w,pts,castZ2,Pi.smul_apply,smul_eq_mul] using (hz i).symm
lemma LatConv2.mem_segment {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    {p q : Fin 2→ ℤ} (hp : p∈B) (hq : q∈B)
    {t : ℝ} (ht0 : 0≤ t) (ht1 : t≤1)
    (z : Fin 2→ ℤ) (hz : ∀ i : Fin 2,(z i : ℝ)=(1 - t)*(p i : ℝ)+t*(q i : ℝ)) :
    z∈B:=
  hB.mem_of_convex3 hp hq hp (sub_nonneg.2 ht1) ht0 le_rfl (by ring) z
    (fun i=>by rw [hz i];ring)
def N2 (q : ℕ) (B : Finset (Fin 2→ ℤ)) : ℕ:=
  (B.image (fun z (j : Fin 2)=>(z j : ZMod q))).card
lemma N2_mono {q : ℕ} {B₁ B₂ : Finset (Fin 2→ ℤ)} (h : B₁⊆B₂) : N2 q B₁ ≤ N2 q B₂ :=
  Finset.card_le_card (Finset.image_subset_image h)
lemma N2_le_sq {q : ℕ} (hq : 0< q) (B : Finset (Fin 2→ ℤ)) : N2 q B≤ q^2:=by
  have : NeZero q:=⟨Nat.ne_of_gt hq⟩
  dsimp [N2]
  calc (B.image (fun z (j : Fin 2)=>(z j : ZMod q))).card
      ≤ Fintype.card (Fin 2→ ZMod q):=Finset.card_le_univ _
    _= q^2:=by simp [ZMod.card]
lemma N2_dvd_le {r s : ℕ} (hr : 0< r) (hs : 0< s) (hdvd : r∣s) (B : Finset (Fin 2→ ℤ)) :
    N2 s B≤(s/r)^2*N2 r B:=by
  have : NeZero r:=⟨Nat.ne_of_gt hr⟩
  have : NeZero s:=⟨Nat.ne_of_gt hs⟩
  let q:=s/r
  have hsq : s= r*q:=(Nat.mul_div_cancel' hdvd).symm
  let proj : (Fin 2→ ZMod s)→(Fin 2→ ZMod r):=fun f j=>ZMod.castHom hdvd (ZMod r) (f j)
  let modS : (Fin 2→ ℤ)→(Fin 2→ ZMod s):=fun z j=>(z j : ZMod s)
  let modR : (Fin 2→ ℤ)→(Fin 2→ ZMod r):=fun z j=>(z j : ZMod r)
  have himg : (B.image modS).image proj= B.image modR:=by
    rw [Finset.image_image]
    exact Finset.image_congr fun z _=>by ext j;simp only [Function.comp_apply,proj,modS,modR,map_intCast]
  dsimp [N2]
  change (B.image modS).card≤ q^2*(B.image modR).card
  rw [← himg,Finset.card_eq_sum_card_image proj (B.image modS)]
  calc ∑ g∈(B.image modS).image proj,((B.image modS).filter (fun f=>proj f= g)).card
      ≤ ∑ _g∈(B.image modS).image proj,q^2:=by
        refine Finset.sum_le_sum fun g _ => ?_
        let fib:=(B.image modS).filter (fun f=>proj f= g)
        let toQ : (Fin 2→ ZMod s)→(Fin 2→ Fin q):=
          fun f j=>⟨(f j).val/r,Nat.div_lt_of_lt_mul (by rw [← hsq];exact (f j).val_lt)⟩
        have hinj : Set.InjOn toQ (fib : Set (Fin 2→ ZMod s)):=by
          intro f₁ hf₁ f₂ hf₂ heq
          have hp1:=(Finset.mem_filter.1 hf₁).2
          have hp2:=(Finset.mem_filter.1 hf₂).2
          ext j
          apply ZMod.val_injective
          have hq_eq : (f₁ j).val/r=(f₂ j).val/r:=
            congrArg Fin.val (congrFun heq j)
          have hr_eq : (f₁ j).val%r=(f₂ j).val%r:=by
            have hv : ∀ c : ZMod s,(ZMod.castHom hdvd (ZMod r) c).val= c.val%r:=fun c=>by
              have h1 : ZMod.castHom hdvd (ZMod r) c=(c.val : ZMod r):=by
                rw [← ZMod.natCast_zmod_val c];simp
              rw [h1,ZMod.val_natCast]
            rw [← hv,← hv]
            exact congrArg ZMod.val (congrFun (hp1.trans hp2.symm) j)
          have h1:=Nat.div_add_mod (f₁ j).val r
          have h2:=Nat.div_add_mod (f₂ j).val r
          rw [hq_eq,hr_eq] at h1
          linarith
        calc fib.card=(fib.image toQ).card:=(Finset.card_image_of_injOn hinj).symm
          _≤ Fintype.card (Fin 2→ Fin q):=Finset.card_le_univ _
          _= q^2:=by simp
    _=((B.image modS).image proj).card*q^2:=by simp [Finset.sum_const]
    _= q^2*((B.image modS).image proj).card:=Nat.mul_comm _ _
def det2 (u v : Fin 2→ ℤ) : ℤ:=u 0*v 1 - u 1*v 0
lemma det2_antisymm (u v : Fin 2→ ℤ) : det2 u v = -det2 v u:=by dsimp [det2];ring
lemma det2_self (u : Fin 2→ ℤ) : det2 u u=0:=by dsimp [det2];ring
lemma unimodular_transform {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    (e₁ e₂ c : Fin 2→ ℤ) (hdet : det2 e₁ e₂ = 1∨det2 e₁ e₂ = -1) :
    let d : ℤ:=det2 e₁ e₂
    let φ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
      fun z => ![d*(e₂ 1*(z 0 - c 0) - e₂ 0*(z 1 - c 1)),
                 d*(-e₁ 1*(z 0 - c 0)+e₁ 0*(z 1 - c 1))]
    let ψ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
      fun w => ![c 0+w 0*e₁ 0+w 1*e₂ 0,
                 c 1+w 0*e₁ 1+w 1*e₂ 1]
    (∀ z,ψ (φ z)= z)∧(∀ w,φ (ψ w)= w) ∧
    LatConv2 (B.image φ) ∧
    (B.image φ).card= B.card ∧
    (∀ q,N2 q (B.image φ)= N2 q B) ∧
    (∀ s : ℕ,(∀ x∈B,∀ y∈B,(∀ j : Fin 2,(s : ℤ)∣x j - y j)→ x= y) →
      (∀ x∈B.image φ,∀ y∈B.image φ,(∀ j : Fin 2,(s : ℤ)∣x j - y j)→ x= y)):=by
  intro d φ ψ
  have hd2 : d*d=1:=by rcases hdet with h|h <;> simp [d,h]
  have hψφ : ∀ z,ψ (φ z)= z:=by
    intro z;ext i;rcases fin2_cases i with rfl|rfl
    · dsimp [ψ,φ,d,det2] at hd2 ⊢
      linear_combination (z 0 - c 0)*hd2
    · dsimp [ψ,φ,d,det2] at hd2 ⊢
      linear_combination (z 1 - c 1)*hd2
  have hφψ : ∀ w,φ (ψ w)= w:=by
    intro w;ext i;rcases fin2_cases i with rfl|rfl
    · dsimp [ψ,φ,d,det2] at hd2 ⊢
      linear_combination w 0*hd2
    · dsimp [ψ,φ,d,det2] at hd2 ⊢
      linear_combination w 1*hd2
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ
  refine ⟨hψφ,hφψ,?_,Finset.card_image_of_injective B hφ_inj,?_,?_⟩
  ·
    intro w hw
    rw [convexHull_eq] at hw
    rcases hw with ⟨ι,s,f,zf,hf0,hf1,hzf,hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hf1] at hcm
    have hψwB : ψ w∈B:=by
      apply hB
      rw [convexHull_eq]
      let ψR : Space 2→ Space 2:=fun u=>
        ![(c 0 : ℝ)+u 0*(e₁ 0 : ℝ)+u 1*(e₂ 0 : ℝ),
          (c 1 : ℝ)+u 0*(e₁ 1 : ℝ)+u 1*(e₂ 1 : ℝ)]
      refine ⟨ι,s,f,fun a => ψR (zf a),hf0,hf1,fun a ha => ?_,?_⟩
      · rcases hzf a ha with ⟨u,hu,hua⟩
        rcases Finset.mem_image.1 hu with ⟨z,hzB,rfl⟩
        refine ⟨z,hzB,?_⟩
        dsimp only;rw [← hua]
        ext i;rcases fin2_cases i with rfl|rfl
        · have h1:=congrArg (Int.cast : ℤ→ ℝ) (congrFun (hψφ z) 0)
          simpa [ψR,ψ,castZ2] using h1.symm
        · have h1:=congrArg (Int.cast : ℤ→ ℝ) (congrFun (hψφ z) 1)
          simpa [ψR,ψ,castZ2] using h1.symm
      · rw [Finset.centerMass_eq_of_sum_1 _ _ hf1]
        have h0:=congrFun hcm 0
        have h1:=congrFun hcm 1
        rw [Finset.sum_apply] at h0 h1
        ext i;rw [Finset.sum_apply];rcases fin2_cases i with rfl|rfl
        · simp only [ψR,castZ2,ψ,Matrix.cons_val_zero,Pi.smul_apply,smul_eq_mul,
            Int.cast_add,Int.cast_mul] at h0 h1 ⊢
          have hsum_split : ∑ a∈s,f a*((c 0 : ℝ)+zf a 0*(e₁ 0 : ℝ)+zf a 1*(e₂ 0 : ℝ)) =
              (∑ a∈s,f a)*(c 0 : ℝ)+(∑ a∈s,f a*zf a 0)*(e₁ 0 : ℝ) +
              (∑ a∈s,f a*zf a 1)*(e₂ 0 : ℝ):=by
            simp_rw [Finset.sum_mul,← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _=>by ring
          rw [hsum_split,hf1,one_mul,h0,h1]
        · simp only [ψR,castZ2,ψ,Matrix.cons_val_one,Matrix.cons_val_zero,Pi.smul_apply,smul_eq_mul,
            Int.cast_add,Int.cast_mul] at h0 h1 ⊢
          have hsum_split : ∑ a∈s,f a*((c 1 : ℝ)+zf a 0*(e₁ 1 : ℝ)+zf a 1*(e₂ 1 : ℝ)) =
              (∑ a∈s,f a)*(c 1 : ℝ)+(∑ a∈s,f a*zf a 0)*(e₁ 1 : ℝ) +
              (∑ a∈s,f a*zf a 1)*(e₂ 1 : ℝ):=by
            simp_rw [Finset.sum_mul,← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _=>by ring
          rw [hsum_split,hf1,one_mul,h0,h1]
    exact Finset.mem_image.2 ⟨ψ w,hψwB,hφψ w⟩
  ·
    intro q
    dsimp [N2]
    let φQ : (Fin 2→ ZMod q)→(Fin 2→ ZMod q):=
      fun z => ![(d : ZMod q)*((e₂ 1 : ZMod q)*(z 0 - (c 0 : ZMod q)) - (e₂ 0 : ZMod q)*(z 1 - (c 1 : ZMod q))),
                 (d : ZMod q)*(-(e₁ 1 : ZMod q)*(z 0 - (c 0 : ZMod q))+(e₁ 0 : ZMod q)*(z 1 - (c 1 : ZMod q)))]
    let ψQ : (Fin 2→ ZMod q)→(Fin 2→ ZMod q):=
      fun w => ![(c 0 : ZMod q)+w 0*(e₁ 0 : ZMod q)+w 1*(e₂ 0 : ZMod q),
                 (c 1 : ZMod q)+w 0*(e₁ 1 : ZMod q)+w 1*(e₂ 1 : ZMod q)]
    have hd2Q : (d : ZMod q)*(d : ZMod q)=1:=by
      have := congrArg (Int.cast : ℤ→ ZMod q) hd2;simpa using this
    have hdetQ : (e₁ 0 : ZMod q)*(e₂ 1 : ZMod q) - (e₁ 1 : ZMod q)*(e₂ 0 : ZMod q)=(d : ZMod q):=by
      dsimp [d,det2];push_cast;rfl
    have hψφQ : ∀ z,ψQ (φQ z)= z:=by
      intro z;ext i;rcases fin2_cases i with rfl|rfl
      · dsimp [ψQ,φQ]
        linear_combination (z 0 - (c 0 : ZMod q))*hd2Q+(d : ZMod q)*(z 0 - (c 0 : ZMod q))*hdetQ
      · dsimp [ψQ,φQ]
        linear_combination (z 1 - (c 1 : ZMod q))*hd2Q+(d : ZMod q)*(z 1 - (c 1 : ZMod q))*hdetQ
    have hφQ_inj : Function.Injective φQ:=Function.LeftInverse.injective hψφQ
    have himg : (B.image φ).image (fun z (j : Fin 2)=>(z j : ZMod q)) =
        (B.image (fun z (j : Fin 2)=>(z j : ZMod q))).image φQ:=by
      rw [Finset.image_image,Finset.image_image]
      refine Finset.image_congr fun z _ => ?_
      ext i;rcases fin2_cases i with rfl|rfl <;> simp [φ,φQ]
    rw [himg,Finset.card_image_of_injective _ hφQ_inj]
  ·
    intro s hs x hx y hy hdvd
    rcases Finset.mem_image.1 hx with ⟨a,haB,rfl⟩
    rcases Finset.mem_image.1 hy with ⟨b,hbB,rfl⟩
    have hab : a= b:=hs a haB b hbB fun j=>by
      have h0:=hdvd 0;have h1:=hdvd 1
      rcases h0 with ⟨k0,hk0⟩;rcases h1 with ⟨k1,hk1⟩
      have hdiff0 : a 0 - b 0=(φ a 0 - φ b 0)*e₁ 0+(φ a 1 - φ b 1)*e₂ 0:=by
        have hpa:=congrFun (hψφ a) 0;have hpb:=congrFun (hψφ b) 0
        dsimp [ψ] at hpa hpb;linarith
      have hdiff1 : a 1 - b 1=(φ a 0 - φ b 0)*e₁ 1+(φ a 1 - φ b 1)*e₂ 1:=by
        have hpa:=congrFun (hψφ a) 1;have hpb:=congrFun (hψφ b) 1
        dsimp [ψ] at hpa hpb;linarith
      rcases fin2_cases j with rfl|rfl
      · exact ⟨k0*e₁ 0+k1*e₂ 0,by rw [hdiff0,hk0,hk1];ring⟩
      · exact ⟨k0*e₁ 1+k1*e₂ 1,by rw [hdiff1,hk0,hk1];ring⟩
    rw [hab]
lemma exists_unimodular_partner (e₁ : Fin 2→ ℤ)
    (hprim : Nat.gcd (e₁ 0).natAbs (e₁ 1).natAbs=1) :
    ∃ e₂ : Fin 2→ ℤ,det2 e₁ e₂ = 1:=by
  have hbez:=Int.gcd_eq_gcd_ab (e₁ 0) (e₁ 1)
  have hgcd1 : (Int.gcd (e₁ 0) (e₁ 1) : ℤ)=1:=by exact_mod_cast hprim
  rw [hgcd1] at hbez
  refine ⟨![-Int.gcdB (e₁ 0) (e₁ 1),Int.gcdA (e₁ 0) (e₁ 1)],?_⟩
  dsimp [det2]
  linarith
lemma LatConv2.erase_extreme {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    {e : Fin 2→ ℤ} (he : castZ2 e∈(convexHull ℝ (castZ2 '' (B : Set (Fin 2→ ℤ)))).extremePoints ℝ) :
    LatConv2 (B.erase e):=by
  intro z hz
  have hsub : castZ2 '' ((B.erase e : Finset (Fin 2→ ℤ)) : Set (Fin 2→ ℤ)) ⊆
      castZ2 '' (B : Set (Fin 2→ ℤ)):=
    Set.image_mono (Finset.coe_subset.2 (Finset.erase_subset e B))
  have hzB : z∈B:=hB z (convexHull_mono hsub hz)
  refine Finset.mem_erase.2 ⟨?_,hzB⟩
  intro hze
  subst hze
  rw [convexHull_eq] at hz
  rcases hz with ⟨ι,s,f,p,hf0,hf1,hp,hcm⟩
  classical
  let s':=s.filter (fun i=>0< f i)
  have hs'_sum : ∑ i∈s',f i=1:=by
    rw [← hf1]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni=>by
      have := hf0 i hi;simp [s',hi] at hni;linarith
  have hs'_ne : s'.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h,Finset.sum_empty] at hs'_sum
    norm_num at hs'_sum
  rcases hs'_ne with ⟨i₀,hi₀⟩
  have hi₀s : i₀∈s:=(Finset.mem_filter.1 hi₀).1
  have hfi0_pos : 0< f i₀ := (Finset.mem_filter.1 hi₀).2
  have hpi0_ne : p i₀≠castZ2 z:=by
    rcases hp i₀ hi₀s with ⟨u,hu,hpu⟩
    rw [← hpu]
    intro heq
    exact (Finset.mem_erase.1 hu).1 (castZ2_injective heq)
  have hfi0_lt1 : f i₀ < 1:=by
    have hle1 : f i₀ ≤ 1:=by
      rw [← hs'_sum]
      exact Finset.single_le_sum (fun i hi=>le_of_lt (Finset.mem_filter.1 hi).2) hi₀
    rcases lt_or_eq_of_le hle1 with hlt|heq1
    · exact hlt
    ·
      exfalso
      have hrest0 : ∀ i∈s,i≠i₀ → f i=0:=by
        intro i hi hne
        have h1 : f i₀ + f i ≤ ∑ j∈s,f j:=by
          have hsub2 : ({i₀,i} : Finset ι)⊆s:=Finset.insert_subset_iff.2 ⟨hi₀s,Finset.singleton_subset_iff.2 hi⟩
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun j hj _=>hf0 j hj)
          rwa [Finset.sum_pair hne.symm] at this
        linarith [hf0 i hi]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hf1] at hcm
      have hsum_single : ∑ i∈s,f i•p i= f i₀•p i₀ := by
        rw [Finset.sum_eq_single i₀]
        · intro i hi hne;rw [hrest0 i hi hne,zero_smul]
        · intro h;exact absurd hi₀s h
      rw [hsum_single,heq1,one_smul] at hcm
      exact hpi0_ne hcm
  set K:=convexHull ℝ (castZ2 '' (B : Set (Fin 2→ ℤ)))
  have hpi0K : p i₀∈K:=subset_convexHull ℝ _ (hsub (hp i₀ hi₀s))
  let q : Space 2:=(1 - f i₀)⁻¹•∑ i∈s.erase i₀,f i•p i
  have hq_sum : ∑ i∈s.erase i₀,((1 - f i₀)⁻¹ * f i)=1:=by
    rw [← Finset.mul_sum,Finset.sum_erase_eq_sub hi₀s,hf1,inv_mul_cancel₀ (by linarith)]
  have hqK : q∈K:=by
    dsimp [K];rw [convexHull_eq]
    refine ⟨ι,s.erase i₀,fun i=>(1 - f i₀)⁻¹ * f i,p,
      fun i hi=>mul_nonneg (inv_nonneg.2 (by linarith)) (hf0 i (Finset.mem_of_mem_erase hi)),
      hq_sum,
      fun i hi=>hsub (hp i (Finset.mem_of_mem_erase hi)),?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hq_sum]
    simp_rw [mul_smul,← Finset.smul_sum];rfl
  have hcomb : castZ2 z= f i₀•p i₀ + (1 - f i₀)•q:=by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hf1] at hcm
    rw [← hcm,← Finset.add_sum_erase _ _ hi₀s]
    dsimp [q]
    rw [smul_smul,mul_inv_cancel₀ (by linarith),one_smul]
  have hopen : castZ2 z∈openSegment ℝ (p i₀) q:=
    ⟨f i₀,1 - f i₀,hfi0_pos,by linarith,by ring,hcomb.symm⟩
  exact hpi0_ne (he.2 hpi0K hqK hopen)
lemma planar_peeling {s : ℕ} (hs : 0< s) :
    ∀ n : ℕ,∀ B : Finset (Fin 2→ ℤ),B.card= n→ LatConv2 B →
      ∃ B'⊆B,LatConv2 B' ∧
        (∀ x∈B',∀ y∈B',(∀ j : Fin 2,(s : ℤ)∣x j - y j)→ x= y) ∧
        B'.card= N2 s B:=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih=>
    intro B hcard hB
    by_cases hinj : ∀ x∈B,∀ y∈B,(∀ j : Fin 2,(s : ℤ)∣x j - y j)→ x= y
    · refine ⟨B,Finset.Subset.refl _,hB,hinj,?_⟩
      dsimp [N2]
      symm
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      exact hinj x hx y hy fun j=>(dvd_zmod s (x j) (y j)).2 (congrFun hxy j)
    · push Not at hinj
      rcases hinj with ⟨x₀,hx₀B,y₀,hy₀B,hdiv0,hne0⟩
      let vZ : Fin 2→ ℤ:=fun j=>x₀ j - y₀ j
      let v : Space 2:=castZ2 vZ
      have hv_ne : v≠0:=by
        intro h;apply hne0;ext j
        have hj:=congrFun h j
        simp only [v,castZ2,vZ,Pi.zero_apply,Int.cast_sub,sub_eq_zero,Int.cast_inj] at hj
        exact hj
      set K : Set (Space 2):=convexHull ℝ (castZ2 '' (B : Set (Fin 2→ ℤ)))
      have hK_comp : IsCompact K:=Set.Finite.isCompact_convexHull (𝕜 := ℝ) (B.finite_toSet.image castZ2)
      have hK_conv : Convex ℝ K:=convex_convexHull ℝ _
      have hK_closed : IsClosed K:=hK_comp.isClosed
      let S : Set (ℝ×Space 2):={tp|1≤ tp.1∧tp.2∈K∧tp.2 - tp.1•v∈K}
      have hS_ne : S.Nonempty:=by
        refine ⟨(1,castZ2 x₀),le_rfl,subset_convexHull ℝ _ ⟨x₀,hx₀B,rfl⟩,?_⟩
        have hsub : castZ2 x₀ - (1 : ℝ)•v= castZ2 y₀ := by
          ext j;simp [v,castZ2,vZ]
        rw [hsub]
        exact subset_convexHull ℝ _ ⟨y₀,hy₀B,rfl⟩
      have hS_closed : IsClosed S:=by
        have h1 : IsClosed {tp : ℝ×Space 2|1≤ tp.1}:=isClosed_le continuous_const continuous_fst
        have h2 : IsClosed {tp : ℝ×Space 2|tp.2∈K}:=hK_closed.preimage continuous_snd
        have h3 : IsClosed {tp : ℝ×Space 2|tp.2 - tp.1•v∈K}:=
          hK_closed.preimage (continuous_snd.sub (continuous_fst.smul continuous_const))
        exact h1.inter (h2.inter h3)
      have hS_bdd : Bornology.IsBounded S:=by
        rcases hK_comp.isBounded.subset_closedBall (0 : Space 2) with ⟨R,hR⟩
        have hR0 : 0≤ R:=by
          have := mem_closedBall_zero_iff.1 (hR (subset_convexHull ℝ _ ⟨x₀,hx₀B,rfl⟩))
          exact le_trans (norm_nonneg _) this
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
        let M : ℝ:=max R ((2*R) / ‖v‖)
        refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ×Space 2)).2 ⟨M,?_⟩
        rintro ⟨t,p⟩ ⟨ht1,hpK,hqK⟩
        rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
        have hpR : ‖p‖ ≤ R:=mem_closedBall_zero_iff.1 (hR hpK)
        have hqR : ‖p - t•v‖ ≤ R:=mem_closedBall_zero_iff.1 (hR hqK)
        have htv : ‖t•v‖ ≤ 2*R:=by
          calc ‖t•v‖ = ‖p - (p - t•v)‖ := by congr 1;abel
            _ ≤ ‖p‖ + ‖p - t•v‖ := norm_sub_le _ _
            _≤ R+R:=add_le_add hpR hqR
            _=2*R:=by ring
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)] at htv
        have htM : ‖t‖ ≤ M:=by
          rw [Real.norm_eq_abs,abs_of_pos (by linarith)]
          exact le_trans ((le_div_iff₀ hv_pos).2 htv) (le_max_right _ _)
        exact max_le htM (le_trans hpR (le_max_left _ _))
      have hS_comp : IsCompact S:=Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
      rcases hS_comp.exists_isMaxOn hS_ne continuousOn_fst with ⟨⟨tStar,p₀⟩,htp0,htmax⟩
      let S' : Set (Space 2):={p|p∈K∧p - tStar•v∈K}
      have hS'_ne : S'.Nonempty:=⟨p₀,htp0.2.1,htp0.2.2⟩
      have hS'_comp : IsCompact S':=
        hK_comp.of_isClosed_subset
          (hK_closed.inter (hK_closed.preimage (continuous_id.sub continuous_const)))
          (fun p hp=>hp.1)
      let π : Space 2→ ℝ:=fun p=>v 1*p 0 - v 0*p 1
      have hπ_cont : Continuous π :=
        (continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))
      rcases hS'_comp.exists_isMaxOn hS'_ne hπ_cont.continuousOn with ⟨pStar,hpStar,hπmax⟩
      let qStar : Space 2:=pStar - tStar•v
      have htStar_ge1 : 1≤ tStar:=htp0.1
      have hpStarK : pStar∈K:=hpStar.1
      have hqStarK : qStar∈K:=hpStar.2
      have hext : pStar∈K.extremePoints ℝ∨qStar∈K.extremePoints ℝ:=by
        by_contra hneither
        push Not at hneither
        have hdir : ∀ u∈K,u∉K.extremePoints ℝ →
            ∃ d : Space 2,d≠0∧0 ≤ π d∧u+d∈K∧u - d∈K:=by
          intro u huK hnot
          have hex : ∃ a∈K,∃ b∈K,u∈openSegment ℝ a b∧a≠u:=by
            by_contra hall;push Not at hall
            apply hnot
            refine ⟨huK,fun a ha b hb hu_seg => ?_⟩
            exact hall a ha b hb hu_seg
          rcases hex with ⟨a,haK,b,hbK,⟨α,β,hα,hβ,hαβ,hcomb⟩,hau⟩
          let ε : ℝ:=min α β
          have hε_pos : 0 < ε := lt_min hα hβ
          have hε_le_α : ε ≤ α := min_le_left _ _
          have hε_le_β : ε ≤ β := min_le_right _ _
          let d₀ : Space 2 := ε•(b - a)
          have hba_ne : b - a≠0:=by
            intro h
            have hba : b= a:=sub_eq_zero.1 h
            rw [hba,← add_smul,hαβ,one_smul] at hcomb
            exact hau hcomb
          have hd0_ne : d₀≠0:=smul_ne_zero (ne_of_gt hε_pos) hba_ne
          have hplus : u+d₀∈K:=by
            have heq : u+d₀ = (α - ε)•a+(β + ε)•b:=by
              rw [← hcomb];dsimp [d₀];module
            rw [heq]
            exact hK_conv haK hbK (by linarith) (by linarith) (by linarith)
          have hminus : u - d₀∈K:=by
            have heq : u - d₀ = (α + ε)•a+(β - ε)•b:=by
              rw [← hcomb];dsimp [d₀];module
            rw [heq]
            exact hK_conv haK hbK (by linarith) (by linarith) (by linarith)
          by_cases hπ0 : 0 ≤ π d₀
          · exact ⟨d₀,hd0_ne,hπ0,hplus,hminus⟩
          · refine ⟨-d₀,neg_ne_zero.2 hd0_ne,?_,by simpa [sub_eq_add_neg] using hminus,by simpa using hplus⟩
            dsimp [π];linarith
        rcases hdir pStar hpStarK hneither.1 with ⟨d₁,hd1_ne,hπ1,hp1,hm1⟩
        rcases hdir qStar hqStarK hneither.2 with ⟨d₂,hd2_ne,hπ2,hp2,hm2⟩
        have hpar : ∀ d : Space 2,π d=0 → ∃ c : ℝ,d= c•v:=by
          intro d hπd
          by_cases hv0 : v 0≠0
          · refine ⟨d 0/v 0,?_⟩
            ext i;rcases fin2_cases i with rfl|rfl
            · simp [div_mul_cancel₀ _ hv0]
            · dsimp [π] at hπd
              simp only [Pi.smul_apply,smul_eq_mul]
              field_simp [hv0];linarith
          · push Not at hv0
            have hv1 : v 1≠0:=by
              intro h1;apply hv_ne;ext i;rcases fin2_cases i with rfl|rfl <;> assumption
            refine ⟨d 1/v 1,?_⟩
            ext i;rcases fin2_cases i with rfl|rfl
            · dsimp [π] at hπd
              have hd0 : d 0=0:=by
                rw [hv0,zero_mul,sub_zero] at hπd
                exact (mul_eq_zero.1 hπd).resolve_left hv1
              simp [hv0,hd0]
            · simp [div_mul_cancel₀ _ hv1]
        rcases eq_or_lt_of_le hπ1 with hπ1_0|hπ1_pos
        · rcases hpar d₁ hπ1_0.symm with ⟨c,rfl⟩
          have hc0 : c≠0:=fun h=>hd1_ne (by simp [h])
          by_cases hcp : 0< c
          · have hmem : (tStar+c,pStar+c•v)∈S:=by
              refine ⟨by linarith,hp1,?_⟩
              have : pStar+c•v - (tStar+c)•v= qStar:=by dsimp [qStar];module
              rw [this];exact hqStarK
            have := htmax hmem;dsimp at this;linarith
          · have hcn : c<0:=lt_of_le_of_ne (not_lt.1 hcp) hc0
            have hmem : (tStar - c,pStar - c•v)∈S:=by
              refine ⟨by linarith,hm1,?_⟩
              have : pStar - c•v - (tStar - c)•v= qStar:=by dsimp [qStar];module
              rw [this];exact hqStarK
            have := htmax hmem;dsimp at this;linarith
        · rcases eq_or_lt_of_le hπ2 with hπ2_0|hπ2_pos
          · rcases hpar d₂ hπ2_0.symm with ⟨c,rfl⟩
            have hc0 : c≠0:=fun h=>hd2_ne (by simp [h])
            by_cases hcp : 0< c
            · have hmem : (tStar+c,pStar)∈S:=by
                refine ⟨by linarith,hpStarK,?_⟩
                have : pStar - (tStar+c)•v= qStar - c•v:=by dsimp [qStar];module
                rw [this];exact hm2
              have := htmax hmem;dsimp at this;linarith
            · have hcn : c<0:=lt_of_le_of_ne (not_lt.1 hcp) hc0
              have hmem : (tStar - c,pStar)∈S:=by
                refine ⟨by linarith,hpStarK,?_⟩
                have : pStar - (tStar - c)•v= qStar+c•v:=by dsimp [qStar];module
                rw [this];exact hp2
              have := htmax hmem;dsimp at this;linarith
          ·
            let s0 : ℝ:=min (π d₁) (π d₂)
            have hs0_pos : 0< s0:=lt_min hπ1_pos hπ2_pos
            let α₁ : ℝ:=s0 / π d₁
            let α₂ : ℝ:=s0 / π d₂
            have hα1_0 : 0 < α₁ := div_pos hs0_pos hπ1_pos
            have hα1_1 : α₁ ≤ 1:=(div_le_one hπ1_pos).2 (min_le_left _ _)
            have hα2_0 : 0 < α₂ := div_pos hs0_pos hπ2_pos
            have hα2_1 : α₂ ≤ 1:=(div_le_one hπ2_pos).2 (min_le_right _ _)
            let w₁ : Space 2 := α₁•d₁
            let w₂ : Space 2 := α₂•d₂
            have hpw1 : pStar+w₁∈K:=by
              have : pStar+w₁ = (1 - α₁)•pStar + α₁•(pStar+d₁):=by dsimp [w₁];module
              rw [this];exact hK_conv hpStarK hp1 (by linarith) hα1_0.le (by ring)
            have hmw1 : pStar - w₁∈K:=by
              have : pStar - w₁ = (1 - α₁)•pStar + α₁•(pStar - d₁):=by dsimp [w₁];module
              rw [this];exact hK_conv hpStarK hm1 (by linarith) hα1_0.le (by ring)
            have hpw2 : qStar+w₂∈K:=by
              have : qStar+w₂ = (1 - α₂)•qStar + α₂•(qStar+d₂):=by dsimp [w₂];module
              rw [this];exact hK_conv hqStarK hp2 (by linarith) hα2_0.le (by ring)
            have hmw2 : qStar - w₂∈K:=by
              have : qStar - w₂ = (1 - α₂)•qStar + α₂•(qStar - d₂):=by dsimp [w₂];module
              rw [this];exact hK_conv hqStarK hm2 (by linarith) hα2_0.le (by ring)
            have hπw1 : π w₁ = s0:=by
              dsimp [π,w₁,α₁]
              have : v 1*(s0/(v 1*d₁ 0 - v 0*d₁ 1)*d₁ 0) -
                  v 0*(s0/(v 1*d₁ 0 - v 0*d₁ 1)*d₁ 1) =
                  s0/(v 1*d₁ 0 - v 0*d₁ 1)*(v 1*d₁ 0 - v 0*d₁ 1):=by ring
              rw [this,div_mul_cancel₀ _ (ne_of_gt hπ1_pos)]
            have hπw2 : π w₂ = s0:=by
              dsimp [π,w₂,α₂]
              have : v 1*(s0/(v 1*d₂ 0 - v 0*d₂ 1)*d₂ 0) -
                  v 0*(s0/(v 1*d₂ 0 - v 0*d₂ 1)*d₂ 1) =
                  s0/(v 1*d₂ 0 - v 0*d₂ 1)*(v 1*d₂ 0 - v 0*d₂ 1):=by ring
              rw [this,div_mul_cancel₀ _ (ne_of_gt hπ2_pos)]
            have hπdiff : π (w₁ - w₂)=0:=by
              have : π (w₁ - w₂) = π w₁ - π w₂ := by dsimp [π];ring
              rw [this,hπw1,hπw2,sub_self]
            rcases hpar (w₁ - w₂) hπdiff with ⟨c,hc⟩
            rcases lt_trichotomy c 0 with hcn|rfl|hcp
            · have hmem : (tStar - c,pStar - w₁)∈S:=by
                refine ⟨by linarith,hmw1,?_⟩
                have : pStar - w₁ - (tStar - c)•v= qStar - w₂ := by
                  have h1 : c•v= w₁ - w₂ := hc.symm
                  dsimp [qStar];rw [sub_smul,h1];abel
                rw [this];exact hmw2
              have := htmax hmem;dsimp at this;linarith
            · have hw_eq : w₁ = w₂ := sub_eq_zero.1 (by simpa using hc)
              have hmem : pStar+w₁∈S':=by
                refine ⟨hpw1,?_⟩
                have : pStar+w₁ - tStar•v= qStar+w₂ := by rw [hw_eq];dsimp [qStar];abel
                rw [this];exact hpw2
              have hle : π (pStar+w₁) ≤ π pStar:=hπmax hmem
              have hgt : π (pStar+w₁) = π pStar+s0:=by
                have : π (pStar+w₁) = π pStar + π w₁ := by dsimp [π];ring
                rw [this,hπw1]
              linarith [hs0_pos,hle,hgt]
            · have hmem : (tStar+c,pStar+w₁)∈S:=by
                refine ⟨by linarith,hpw1,?_⟩
                have : pStar+w₁ - (tStar+c)•v= qStar+w₂ := by
                  have h1 : c•v= w₁ - w₂ := hc.symm
                  dsimp [qStar];rw [add_smul,h1];abel
                rw [this];exact hpw2
              have := htmax hmem;dsimp at this;linarith
      have hpeel : ∃ e∈B,castZ2 e∈K.extremePoints ℝ ∧
          ∃ e'∈B.erase e,∀ j : Fin 2,(s : ℤ)∣e j - e' j:=by
        have htStar_pos : 0< tStar:=by linarith
        rcases hext with hp_ext|hq_ext
        · rcases extremePoints_convexHull_subset hp_ext with ⟨e,heB,he_eq⟩
          let e' : Fin 2→ ℤ:=fun j=>e j - vZ j
          have he'K : castZ2 e'∈K:=by
            have he'eq : castZ2 e'=(1 - 1/tStar)•pStar+(1/tStar)•qStar:=by
              dsimp [qStar];rw [← he_eq]
              have hsub : castZ2 e'= castZ2 e - v:=by ext j;simp [castZ2,e',v,vZ]
              rw [hsub]
              have ht0 : tStar≠0:=ne_of_gt htStar_pos
              ext j;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
              field_simp [ht0];ring
            rw [he'eq]
            exact hK_conv hpStarK hqStarK (sub_nonneg.2 ((div_le_one htStar_pos).2 htStar_ge1))
              (div_nonneg zero_le_one htStar_pos.le) (by ring)
          have he'B : e'∈B:=hB e' he'K
          have he'_ne : e'≠e:=by
            intro h;apply hv_ne;ext j
            have hj:=congrFun h j
            simp only [e',vZ,sub_eq_self] at hj
            simp [v,castZ2,vZ,hj]
          refine ⟨e,heB,he_eq.symm ▸ hp_ext,e',Finset.mem_erase.2 ⟨he'_ne,he'B⟩,fun j => ?_⟩
          have : e j - e' j= x₀ j - y₀ j:=by dsimp [e',vZ];ring
          rw [this];exact hdiv0 j
        · rcases extremePoints_convexHull_subset hq_ext with ⟨e,heB,he_eq⟩
          let e' : Fin 2→ ℤ:=fun j=>e j+vZ j
          have he'K : castZ2 e'∈K:=by
            have he'eq : castZ2 e'=(1 - 1/tStar)•qStar+(1/tStar)•pStar:=by
              have hp_eq : pStar= castZ2 e+tStar•v:=by
                have : pStar - tStar•v= castZ2 e:=he_eq.symm
                rw [← this];abel
              rw [← he_eq,hp_eq]
              have hsub : castZ2 e'= castZ2 e+v:=by ext j;simp [castZ2,e',v,vZ]
              rw [hsub]
              have ht0 : tStar≠0:=ne_of_gt htStar_pos
              ext j;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
              field_simp [ht0];ring
            rw [he'eq]
            exact hK_conv hqStarK hpStarK (sub_nonneg.2 ((div_le_one htStar_pos).2 htStar_ge1))
              (div_nonneg zero_le_one htStar_pos.le) (by ring)
          have he'B : e'∈B:=hB e' he'K
          have he'_ne : e'≠e:=by
            intro h;apply hv_ne;ext j
            have hj:=congrFun h j
            simp only [e',vZ,add_eq_left] at hj
            simp [v,castZ2,vZ,hj]
          refine ⟨e,heB,he_eq.symm ▸ hq_ext,e',Finset.mem_erase.2 ⟨he'_ne,he'B⟩,fun j => ?_⟩
          have : e j - e' j = -(x₀ j - y₀ j):=by dsimp [e',vZ];ring
          rw [this];exact dvd_neg.2 (hdiv0 j)
      rcases hpeel with ⟨e,heB,he_ext,e',he'B,hdiv_e⟩
      have hconv' : LatConv2 (B.erase e):=hB.erase_extreme he_ext
      have hBpos : 0< B.card:=Finset.card_pos.2 ⟨e,heB⟩
      have hcard' : (B.erase e).card< n:=by rw [Finset.card_erase_of_mem heB];omega
      have hN2_eq : N2 s (B.erase e)= N2 s B:=by
        dsimp [N2]
        congr 1
        ext c
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨z,hz,rfl⟩;exact ⟨z,Finset.mem_of_mem_erase hz,rfl⟩
        · rintro ⟨z,hz,rfl⟩
          by_cases hze : z= e
          · subst hze
            refine ⟨e',he'B,?_⟩
            ext j
            exact ((dvd_zmod s (z j) (e' j)).1 (hdiv_e j)).symm
          · exact ⟨z,Finset.mem_erase.2 ⟨hze,hz⟩,rfl⟩
      rcases ih (B.erase e).card hcard' (B.erase e) rfl hconv' with ⟨B',hB'sub,hB'conv,hB'inj,hB'card⟩
      exact ⟨B',Finset.Subset.trans hB'sub (Finset.erase_subset e B),hB'conv,hB'inj,by rw [hB'card,hN2_eq]⟩
lemma N2_eq_sq_of_full_rows {r : ℕ} (hr : 0< r) {B : Finset (Fin 2→ ℤ)}
    (hrows : ∀ y₀ : Fin r,∃ y : ℤ,(y : ZMod r)=(y₀.val : ZMod r) ∧
      ∃ x₀ : ℤ,∀ k : Fin r,![x₀ + (k.val : ℤ),y]∈B) :
    N2 r B= r^2:=by
  have : NeZero r:=⟨Nat.ne_of_gt hr⟩
  apply le_antisymm (N2_le_sq hr B)
  dsimp [N2]
  have hsub : Finset.univ⊆B.image (fun z (j : Fin 2)=>(z j : ZMod r)):=by
    intro g _
    rcases hrows ⟨(g 1).val,ZMod.val_lt _⟩ with ⟨y,hy,x₀,hx⟩
    let k : ℕ:=(g 0 - (x₀ : ZMod r)).val
    have hk : k< r:=ZMod.val_lt _
    refine Finset.mem_image.2 ⟨![x₀ + (k : ℤ),y],hx ⟨k,hk⟩,?_⟩
    ext j;rcases fin2_cases j with rfl|rfl
    · simp [k]
    · simpa using hy
  calc r^2=(Finset.univ : Finset (Fin 2→ ZMod r)).card:=by simp [ZMod.card]
    _≤(B.image (fun z (j : Fin 2)=>(z j : ZMod r))).card:=Finset.card_le_card hsub
lemma N2_eq_sq_of_base2r_height_ge2 {r : ℕ} (hr : 0< r) {B₁ : Finset (Fin 2→ ℤ)}
    (hB1_conv : LatConv2 B₁)
    (h0_mem : (![0,0] : Fin 2→ ℤ)∈B₁)
    (h2r_mem : (![2*(r : ℤ),0] : Fin 2→ ℤ)∈B₁)
    (α h : ℤ) (hh2 : 2≤ h.natAbs) (hpt : (![(r : ℤ) * α,(r : ℤ)*h] : Fin 2→ ℤ)∈B₁) :
    N2 r B₁ = r^2:=by
  apply N2_eq_sq_of_full_rows hr
  intro y₀
  have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
  by_cases hpos : 0< h
  · refine ⟨(y₀.val : ℤ),by simp,⌈((y₀.val : ℝ)*(α : ℝ))/(h : ℝ)⌉,fun k => ?_⟩
    have hhR : (0 : ℝ)<(h : ℝ):=by exact_mod_cast hpos
    have hh2R : (2 : ℝ)≤(h : ℝ):=by
      have : (2 : ℤ)≤ h:=by omega
      exact_mod_cast this
    let x₀ : ℤ := ⌈((y₀.val : ℝ)*(α : ℝ))/(h : ℝ)⌉
    let w2 : ℝ:=(y₀.val : ℝ)/((r : ℝ)*(h : ℝ))
    let w1 : ℝ:=((x₀ : ℝ)+(k.val : ℝ) - (y₀.val : ℝ)*(α : ℝ)/(h : ℝ))/(2*(r : ℝ))
    have hw2_0 : 0≤ w2:=by positivity
    have hw1_0 : 0≤ w1:=by
      apply div_nonneg _ (by positivity)
      have hx0_ge:=Int.le_ceil (((y₀.val : ℝ)*(α : ℝ))/(h : ℝ))
      have hk0 : (0 : ℝ)≤(k.val : ℝ):=Nat.cast_nonneg _
      linarith
    have hw0_0 : 0≤1 - w1 - w2:=by
      have hx0_lt:=Int.ceil_lt_add_one (((y₀.val : ℝ)*(α : ℝ))/(h : ℝ))
      have hk_le : (k.val : ℝ)+1≤(r : ℝ):=by exact_mod_cast k.isLt
      have hy_lt : (y₀.val : ℝ)<(r : ℝ):=by exact_mod_cast y₀.isLt
      have hw1_le : w1≤1/2:=by
        dsimp [w1];rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hw2_lt : w2<1/2:=by
        dsimp [w2];rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    apply hB1_conv.mem_of_convex3 h0_mem h2r_mem hpt hw0_0 hw1_0 hw2_0 (by ring)
    intro j;rcases fin2_cases j with rfl|rfl
    · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,Int.cast_zero,
        Int.cast_mul,Int.cast_ofNat,mul_zero,zero_add]
      dsimp [w1,w2,x₀];field_simp [ne_of_gt hrR,ne_of_gt hhR];ring
    · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,
        Int.cast_mul,mul_zero,zero_add]
      dsimp [w2];field_simp [ne_of_gt hrR,ne_of_gt hhR]
  · have hneg : h<0:=by omega
    have hpos' : 0 < -h:=by omega
    let y1 : ℕ:=r - y₀.val
    refine ⟨-(y1 : ℤ),?_,⌈((y1 : ℝ)*(α : ℝ))/((-h : ℤ) : ℝ)⌉,fun k => ?_⟩
    · exact neg_sub_zmod r y₀
    · have hhR : (0 : ℝ)<((-h : ℤ) : ℝ):=by exact_mod_cast hpos'
      have hh2R : (2 : ℝ)≤((-h : ℤ) : ℝ):=by
        have : (2 : ℤ) ≤ -h:=by omega
        exact_mod_cast this
      let x₀ : ℤ := ⌈((y1 : ℝ)*(α : ℝ))/((-h : ℤ) : ℝ)⌉
      let w2 : ℝ:=(y1 : ℝ)/((r : ℝ)*((-h : ℤ) : ℝ))
      let w1 : ℝ:=((x₀ : ℝ)+(k.val : ℝ) - (y1 : ℝ)*(α : ℝ)/((-h : ℤ) : ℝ))/(2*(r : ℝ))
      have hw2_0 : 0≤ w2:=by positivity
      have hw1_0 : 0≤ w1:=by
        apply div_nonneg _ (by positivity)
        have hx0_ge:=Int.le_ceil (((y1 : ℝ)*(α : ℝ))/((-h : ℤ) : ℝ))
        have hk0 : (0 : ℝ)≤(k.val : ℝ):=Nat.cast_nonneg _
        linarith
      have hw0_0 : 0≤1 - w1 - w2:=by
        have hx0_lt:=Int.ceil_lt_add_one (((y1 : ℝ)*(α : ℝ))/((-h : ℤ) : ℝ))
        have hk_le : (k.val : ℝ)+1≤(r : ℝ):=by exact_mod_cast k.isLt
        have hy1_le : (y1 : ℝ)≤(r : ℝ):=by exact_mod_cast Nat.sub_le r y₀.val
        have hw1_le : w1<1/2:=by
          dsimp [w1];rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hw2_le : w2≤1/2:=by
          dsimp [w2];rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      apply hB1_conv.mem_of_convex3 h0_mem h2r_mem hpt hw0_0 hw1_0 hw2_0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,Int.cast_zero,
          Int.cast_mul,Int.cast_ofNat,mul_zero,zero_add]
        dsimp [w1,w2,x₀];field_simp [ne_of_gt hrR,ne_of_gt hhR];ring
      · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_neg,Int.cast_natCast,
          Int.cast_zero,Int.cast_mul,mul_zero,zero_add]
        dsimp [w2]
        have hnegR : ((-h : ℤ) : ℝ) = -(h : ℝ):=by push_cast;rfl
        rw [hnegR];field_simp [ne_of_gt hrR,show (h : ℝ)≠0 by exact_mod_cast (ne_of_lt hneg)]
lemma N2_eq_sq_of_base2r_trapezoid {r : ℕ} (hr : 0< r) {B₁ : Finset (Fin 2→ ℤ)}
    (hB1_conv : LatConv2 B₁)
    (h0_mem : (![0,0] : Fin 2→ ℤ)∈B₁)
    (h2r_mem : (![2*(r : ℤ),0] : Fin 2→ ℤ)∈B₁)
    (α₁ α₂ sgn : ℤ) (hsgn : sgn=1∨sgn = -1) (hlt : α₁ < α₂)
    (hpa : (![(r : ℤ) * α₁,(r : ℤ)*sgn] : Fin 2→ ℤ)∈B₁)
    (hpb : (![(r : ℤ) * α₂,(r : ℤ)*sgn] : Fin 2→ ℤ)∈B₁) :
    N2 r B₁ = r^2:=by
  apply N2_eq_sq_of_full_rows hr
  intro y₀
  have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
  rcases hsgn with rfl|rfl
  · refine ⟨(y₀.val : ℤ),by simp,(y₀.val : ℤ) * α₁,fun k => ?_⟩
    have hk_le : (k.val : ℤ)≤2*(r - y₀.val)+(y₀.val : ℤ)*(α₂ - α₁):=by
      have : 1 ≤ α₂ - α₁ := by omega
      have h1:=k.isLt;have h2:=y₀.isLt
      nlinarith
    let a : ℕ:=min k.val (2*(r - y₀.val))
    let b : ℕ:=k.val - a
    have ha_le : a≤2*(r - y₀.val):=min_le_right _ _
    have hb_le : (b : ℤ)≤(y₀.val : ℤ)*(α₂ - α₁):=by
      have ha_le_k : a≤ k.val:=min_le_left _ _
      have hba : (b : ℤ)=(k.val : ℤ) - (a : ℤ):=by dsimp [b];omega
      have ha_cases : a= k.val∨a=2*(r - y₀.val):=min_choice _ _
      rcases ha_cases with ha1|ha2
      · have : (0 : ℤ)≤(y₀.val : ℤ)*(α₂ - α₁):=mul_nonneg (Nat.cast_nonneg _) (by omega)
        rw [hba,ha1];linarith
      · have hr_sub : ((r - y₀.val : ℕ) : ℤ)=(r : ℤ) - (y₀.val : ℤ):=Nat.cast_sub (le_of_lt y₀.isLt)
        rw [hba,ha2];push_cast;rw [hr_sub];linarith
    let w1 : ℝ:=(a : ℝ)/(2*(r : ℝ))
    let w3 : ℝ:=if y₀.val=0 then 0 else (b : ℝ)/((r : ℝ)*((α₂ - α₁ : ℤ) : ℝ))
    let w2 : ℝ:=(y₀.val : ℝ)/(r : ℝ) - w3
    let w0 : ℝ:=1 - w1 - w2 - w3
    have hdiff_pos : (0 : ℝ)<((α₂ - α₁ : ℤ) : ℝ):=by
      have : (0 : ℤ) < α₂ - α₁ := by omega
      exact_mod_cast this
    have hw1_0 : 0≤ w1:=by positivity
    have hw3_0 : 0≤ w3:=by dsimp [w3];split_ifs <;> positivity
    have hw2_0 : 0≤ w2:=by
      dsimp [w2,w3];split_ifs with hy0
      · rw [sub_zero];positivity
      · rw [sub_nonneg,div_le_div_iff₀ (by positivity) hrR]
        have hbR : (b : ℝ)≤(y₀.val : ℝ)*((α₂ - α₁ : ℤ) : ℝ):=by exact_mod_cast hb_le
        nlinarith
    have hw0_0 : 0≤ w0:=by
      have h1 : w2+w3=(y₀.val : ℝ)/(r : ℝ):=by dsimp [w2];ring
      have haR : (a : ℝ)≤2*((r : ℝ) - (y₀.val : ℝ)):=by
        have := Nat.cast_le (α := ℝ).2 ha_le
        rwa [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (le_of_lt y₀.isLt)] at this
      have hw1_le : w1≤1 - (y₀.val : ℝ)/(r : ℝ):=by
        dsimp [w1];rw [div_le_iff₀ (by positivity)]
        have : (1 - (y₀.val : ℝ)/(r : ℝ))*(2*(r : ℝ))=2*((r : ℝ) - (y₀.val : ℝ)):=by
          field_simp [ne_of_gt hrR]
        linarith
      dsimp [w0];linarith
    apply hB1_conv.mem_of_convex4 h0_mem h2r_mem hpa hpb hw0_0 hw1_0 hw2_0 hw3_0 (by dsimp [w0];ring)
    intro j;rcases fin2_cases j with rfl|rfl
    · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        Int.cast_zero,Int.cast_ofNat,mul_zero,zero_add]
      have hab_eq : (a : ℝ)+(b : ℝ)=(k.val : ℝ):=by
        have : a+b= k.val:=Nat.add_sub_of_le (min_le_left _ _)
        exact_mod_cast this
      dsimp [w1,w2,w3]
      split_ifs with hy0
      · have hb0 : b=0:=by omega
        have ha_k : a= k.val:=by omega
        simp only [hy0,Nat.cast_zero,zero_mul,zero_div,sub_zero,zero_add]
        rw [ha_k];field_simp [ne_of_gt hrR];ring
      · have hα_ne : ((α₂ - α₁ : ℤ) : ℝ)≠0:=ne_of_gt hdiff_pos
        have h2r_a : (a : ℝ)/(2*(r : ℝ))*(2*(r : ℝ))=(a : ℝ):=
          div_mul_cancel₀ _ (by positivity)
        have hrem : ((y₀.val : ℝ)/(r : ℝ) - (b : ℝ)/((r : ℝ)*((α₂ - α₁ : ℤ) : ℝ))) *
            ((r : ℝ)*(α₁ : ℝ))+(b : ℝ)/((r : ℝ)*((α₂ - α₁ : ℤ) : ℝ)) *
            ((r : ℝ)*(α₂ : ℝ))=(y₀.val : ℝ)*(α₁ : ℝ)+(b : ℝ):=by
          field_simp [ne_of_gt hrR,hα_ne];push_cast;ring
        linarith
    · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,
        Int.cast_mul,Int.cast_one,mul_zero,zero_add,mul_one]
      have h23 : w2+w3=(y₀.val : ℝ)/(r : ℝ):=by dsimp [w2];ring
      calc (y₀.val : ℝ)=((y₀.val : ℝ)/(r : ℝ))*(r : ℝ):=(div_mul_cancel₀ _ (ne_of_gt hrR)).symm
        _=(w2+w3)*(r : ℝ):=by rw [h23]
        _= w2*(r : ℝ)+w3*(r : ℝ):=by ring
  · by_cases hy0 : y₀.val=0
    · refine ⟨0,by simp [hy0],0,fun k => ?_⟩
      apply hB1_conv.mem_segment h0_mem h2r_mem (t:=(k.val : ℝ)/(2*(r : ℝ)))
        (by positivity) ((div_le_one (by positivity)).2 (by
          have : (k.val : ℝ)≤(r : ℝ):=by exact_mod_cast le_of_lt k.isLt
          linarith))
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,zero_add,Int.cast_natCast,Int.cast_zero,
          Int.cast_mul,Int.cast_ofNat,mul_zero]
        field_simp [ne_of_gt hrR]
      · simp
    · let y1 : ℕ:=r - y₀.val
      have hy1_lt : y1< r:=by omega
      refine ⟨-(y1 : ℤ),?_,(y1 : ℤ) * α₁,fun k => ?_⟩
      · exact neg_sub_zmod r y₀
      · have hk_le : (k.val : ℤ)≤2*(r - y1)+(y1 : ℤ)*(α₂ - α₁):=by
          have : 1 ≤ α₂ - α₁ := by omega
          have h1:=k.isLt;nlinarith
        let a : ℕ:=min k.val (2*(r - y1))
        let b : ℕ:=k.val - a
        have ha_le : a≤2*(r - y1):=min_le_right _ _
        have hb_le : (b : ℤ)≤(y1 : ℤ)*(α₂ - α₁):=by
          have ha_le_k : a≤ k.val:=min_le_left _ _
          have hba : (b : ℤ)=(k.val : ℤ) - (a : ℤ):=by dsimp [b];omega
          have ha_cases : a= k.val∨a=2*(r - y1):=min_choice _ _
          rcases ha_cases with ha1|ha2
          · have : (0 : ℤ)≤(y1 : ℤ)*(α₂ - α₁):=mul_nonneg (Nat.cast_nonneg _) (by omega)
            rw [hba,ha1];linarith
          · have hr_sub : ((r - y1 : ℕ) : ℤ)=(r : ℤ) - (y1 : ℤ):=Nat.cast_sub (le_of_lt hy1_lt)
            rw [hba,ha2];push_cast;rw [hr_sub];linarith
        have hdiff_pos : (0 : ℝ)<((α₂ - α₁ : ℤ) : ℝ):=by
          have : (0 : ℤ) < α₂ - α₁ := by omega
          exact_mod_cast this
        let w1 : ℝ:=(a : ℝ)/(2*(r : ℝ))
        let w3 : ℝ:=(b : ℝ)/((r : ℝ)*((α₂ - α₁ : ℤ) : ℝ))
        let w2 : ℝ:=(y1 : ℝ)/(r : ℝ) - w3
        let w0 : ℝ:=1 - w1 - w2 - w3
        have hw1_0 : 0≤ w1:=by positivity
        have hw3_0 : 0≤ w3:=by positivity
        have hw2_0 : 0≤ w2:=by
          dsimp [w2,w3];rw [sub_nonneg,div_le_div_iff₀ (by positivity) hrR]
          have hbR : (b : ℝ)≤(y1 : ℝ)*((α₂ - α₁ : ℤ) : ℝ):=by exact_mod_cast hb_le
          nlinarith
        have hw0_0 : 0≤ w0:=by
          have h1 : w2+w3=(y1 : ℝ)/(r : ℝ):=by dsimp [w2];ring
          have haR : (a : ℝ)≤2*((r : ℝ) - (y1 : ℝ)):=by
            have := Nat.cast_le (α := ℝ).2 ha_le
            rwa [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (le_of_lt hy1_lt)] at this
          have hw1_le : w1≤1 - (y1 : ℝ)/(r : ℝ):=by
            dsimp [w1];rw [div_le_iff₀ (by positivity)]
            have : (1 - (y1 : ℝ)/(r : ℝ))*(2*(r : ℝ))=2*((r : ℝ) - (y1 : ℝ)):=by
              field_simp [ne_of_gt hrR]
            linarith
          dsimp [w0];linarith
        apply hB1_conv.mem_of_convex4 h0_mem h2r_mem hpa hpb hw0_0 hw1_0 hw2_0 hw3_0 (by dsimp [w0];ring)
        intro j;rcases fin2_cases j with rfl|rfl
        · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,
            Int.cast_zero,Int.cast_ofNat,mul_zero,zero_add]
          have hab_eq : (a : ℝ)+(b : ℝ)=(k.val : ℝ):=by
            have : a+b= k.val:=Nat.add_sub_of_le (min_le_left _ _)
            exact_mod_cast this
          have hα_ne : ((α₂ - α₁ : ℤ) : ℝ)≠0:=ne_of_gt hdiff_pos
          dsimp [w1,w2,w3]
          have h2r_a : (a : ℝ)/(2*(r : ℝ))*(2*(r : ℝ))=(a : ℝ):=
            div_mul_cancel₀ _ (by positivity)
          have hrem : ((y1 : ℝ)/(r : ℝ) - (b : ℝ)/((r : ℝ)*((α₂ - α₁ : ℤ) : ℝ))) *
              ((r : ℝ)*(α₁ : ℝ))+(b : ℝ)/((r : ℝ)*((α₂ - α₁ : ℤ) : ℝ)) *
              ((r : ℝ)*(α₂ : ℝ))=(y1 : ℝ)*(α₁ : ℝ)+(b : ℝ):=by
            field_simp [ne_of_gt hrR,hα_ne];push_cast;ring
          linarith
        · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_neg,Int.cast_natCast,
            Int.cast_zero,Int.cast_mul,Int.cast_one,mul_zero,zero_add,mul_neg,mul_one]
          have h23 : w2+w3=(y1 : ℝ)/(r : ℝ):=by dsimp [w2];ring
          calc -(y1 : ℝ) = -(((y1 : ℝ)/(r : ℝ))*(r : ℝ)):=by rw [div_mul_cancel₀ _ (ne_of_gt hrR)]
            _ = -((w2+w3)*(r : ℝ)):=by rw [h23]
            _ = -(w2*(r : ℝ)) + -(w3*(r : ℝ)):=by ring
lemma N2_eq_sq_of_base2r_double {r : ℕ} (hr : 0< r) {B₁ : Finset (Fin 2→ ℤ)}
    (hB1_conv : LatConv2 B₁)
    (h0_mem : (![0,0] : Fin 2→ ℤ)∈B₁)
    (h2r_mem : (![2*(r : ℤ),0] : Fin 2→ ℤ)∈B₁)
    (α₁ α₂ : ℤ)
    (hup : (![(r : ℤ) * α₁,(r : ℤ)] : Fin 2→ ℤ)∈B₁)
    (hdn : (![(r : ℤ) * α₂,-(r : ℤ)] : Fin 2→ ℤ)∈B₁) :
    N2 r B₁ = r^2:=by
  apply N2_eq_sq_of_full_rows hr
  intro y₀
  have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
  by_cases hhalf : 2*y₀.val≤ r
  · refine ⟨(y₀.val : ℤ),by simp,(y₀.val : ℤ) * α₁,fun k => ?_⟩
    let w2 : ℝ:=(y₀.val : ℝ)/(r : ℝ)
    let w1 : ℝ:=(k.val : ℝ)/(2*(r : ℝ))
    have hw2_0 : 0≤ w2:=by positivity
    have hw1_0 : 0≤ w1:=by positivity
    have hw0_0 : 0≤1 - w1 - w2:=by
      have h1 : (2*y₀.val : ℝ)≤(r : ℝ):=by exact_mod_cast hhalf
      have h2 : (k.val : ℝ)≤(r : ℝ):=by exact_mod_cast le_of_lt k.isLt
      dsimp [w1,w2];rw [sub_nonneg];field_simp [ne_of_gt hrR];linarith
    apply hB1_conv.mem_of_convex3 h0_mem h2r_mem hup hw0_0 hw1_0 hw2_0 (by ring)
    intro j;rcases fin2_cases j with rfl|rfl
    · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        Int.cast_zero,Int.cast_ofNat,mul_zero,zero_add]
      dsimp [w1,w2];field_simp [ne_of_gt hrR];ring
    · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,
        mul_zero,zero_add]
      dsimp [w2];field_simp [ne_of_gt hrR]
  · let y1 : ℕ:=r - y₀.val
    have hy1_half : 2*y1≤ r:=by omega
    refine ⟨-(y1 : ℤ),?_,(y1 : ℤ) * α₂,fun k => ?_⟩
    · exact neg_sub_zmod r y₀
    · let w2 : ℝ:=(y1 : ℝ)/(r : ℝ)
      let w1 : ℝ:=(k.val : ℝ)/(2*(r : ℝ))
      have hw2_0 : 0≤ w2:=by positivity
      have hw1_0 : 0≤ w1:=by positivity
      have hw0_0 : 0≤1 - w1 - w2:=by
        have h1 : (2*y1 : ℝ)≤(r : ℝ):=by exact_mod_cast hy1_half
        have h2 : (k.val : ℝ)≤(r : ℝ):=by exact_mod_cast le_of_lt k.isLt
        dsimp [w1,w2];rw [sub_nonneg];field_simp [ne_of_gt hrR];linarith
      apply hB1_conv.mem_of_convex3 h0_mem h2r_mem hdn hw0_0 hw1_0 hw2_0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,
          Int.cast_zero,Int.cast_ofNat,mul_zero,zero_add]
        dsimp [w1,w2];field_simp [ne_of_gt hrR];ring
      · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_neg,Int.cast_natCast,
          Int.cast_zero,mul_zero,zero_add]
        dsimp [w2];field_simp [ne_of_gt hrR]
lemma pl_dich {r s : ℕ} (hr : 0< r) (h2r : 2*r≤ s) (h3r : s≤3*r)
    {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B) :
    r^2*N2 s B≤ s^2*N2 r B:=by
  have hs : 0< s:=by omega
  rcases planar_peeling hs B.card B rfl hB with ⟨B',hB'sub,hB'conv,hB'inj,hB'card⟩
  have hN2_le : N2 r B'≤ N2 r B:=N2_mono hB'sub
  suffices h : r^2*B'.card≤ s^2*N2 r B' by
    rw [← hB'card]
    exact le_trans h (Nat.mul_le_mul_left _ hN2_le)
  let modr : (Fin 2→ ℤ)→(Fin 2→ ZMod r):=fun z j=>(z j : ZMod r)
  have hN2_def : N2 r B'=(B'.image modr).card:=rfl
  by_cases hall : ∀ c∈B'.image modr,(B'.filter (fun z=>modr z= c)).card≤4
  · have h4 : B'.card≤4*N2 r B':=by
      rw [hN2_def,Finset.card_eq_sum_card_image modr B']
      calc ∑ c∈B'.image modr,(B'.filter (fun z=>modr z= c)).card
          ≤ ∑ _c∈B'.image modr,4:=Finset.sum_le_sum fun c hc=>hall c hc
        _=(B'.image modr).card*4:=by simp [Finset.sum_const]
        _=4*(B'.image modr).card:=Nat.mul_comm _ _
    have h4r : 4*r^2≤ s^2:=by nlinarith
    calc r^2*B'.card≤ r^2*(4*N2 r B'):=Nat.mul_le_mul_left _ h4
      _=(4*r^2)*N2 r B':=by ring
      _≤ s^2*N2 r B':=Nat.mul_le_mul_right _ h4r
  ·
    push Not at hall
    rcases hall with ⟨c,_,hF5⟩
    set F:=B'.filter (fun z=>modr z= c)
    rcases Finset.card_pos.1 (by omega : 0< F.card) with ⟨x₀,hx₀F⟩
    have hx₀c : modr x₀ = c:=(Finset.mem_filter.1 hx₀F).2
    let u : (Fin 2→ ℤ)→(Fin 2→ ℤ):=fun x j=>(x j - x₀ j)/(r : ℤ)
    have hu_mul : ∀ x∈F,∀ j : Fin 2,(r : ℤ)*u x j= x j - x₀ j:=fun x hx j=>
      Int.mul_ediv_cancel' ((dvd_zmod r (x j) (x₀ j)).2
        (congrFun ((Finset.mem_filter.1 hx).2.trans hx₀c.symm) j))
    let C : Finset (Fin 2→ ℤ):=F.image u
    have hC_card : C.card= F.card:=by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      ext j
      have h1:=hu_mul x hx j;have h2:=hu_mul y hy j
      have h3:=congrFun hxy j
      rw [h3] at h1;linarith
    have hpair : ∃ u₁∈C,∃ u₂∈C,u₁≠u₂∧∀ j : Fin 2,(2 : ℤ)∣u₂ j - u₁ j:=by
      let mod2 : (Fin 2→ ℤ)→(Fin 2→ ZMod 2):=fun z j=>(z j : ZMod 2)
      by_contra hnone
      have hinj2 : Set.InjOn mod2 (C : Set (Fin 2→ ℤ)):=by
        intro a ha b hb hab
        by_contra hne
        exact hnone ⟨a,ha,b,hb,hne,fun j=>
          (dvd_zmod 2 (b j) (a j)).2 (congrFun hab.symm j)⟩
      have hle4 : C.card≤4:=by
        calc C.card=(C.image mod2).card:=(Finset.card_image_of_injOn hinj2).symm
          _≤ Fintype.card (Fin 2→ ZMod 2):=Finset.card_le_univ _
          _=4:=by simp [ZMod.card]
      omega
    rcases hpair with ⟨u₁,hu₁C,u₂,hu₂C,hu12,hdvd2⟩
    let dvec : Fin 2→ ℤ:=fun j=>(u₂ j - u₁ j)/2
    have hdvec_mul : ∀ j : Fin 2,2*dvec j= u₂ j - u₁ j:=fun j=>
      Int.mul_ediv_cancel' (hdvd2 j)
    have hdvec_ne : dvec≠0:=by
      intro h;apply hu12;ext j
      have h1:=hdvec_mul j;have h2:=congrFun h j;simp at h2;linarith
    let g : ℕ:=Nat.gcd (dvec 0).natAbs (dvec 1).natAbs
    have hg_pos : 0< g:=by
      apply Nat.pos_of_ne_zero
      intro hg0
      have h0 : (dvec 0).natAbs=0:=by
        have := Nat.gcd_eq_zero_iff.1 hg0;exact this.1
      have h1 : (dvec 1).natAbs=0:=by
        have := Nat.gcd_eq_zero_iff.1 hg0;exact this.2
      apply hdvec_ne;ext j;rcases fin2_cases j with rfl|rfl <;> simp [Int.natAbs_eq_zero.1 h0,Int.natAbs_eq_zero.1 h1]
    let e₁ : Fin 2→ ℤ:=fun j=>dvec j/(g : ℤ)
    have he₁_mul : ∀ j : Fin 2,(g : ℤ)*e₁ j= dvec j:=fun j=>by
      have hdvd_g : (g : ℤ)∣dvec j:=by
        rcases fin2_cases j with rfl|rfl
        · exact Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
        · exact Int.ofNat_dvd_left.2 (Nat.gcd_dvd_right _ _)
      exact Int.mul_ediv_cancel' hdvd_g
    have he₁_prim : Nat.gcd (e₁ 0).natAbs (e₁ 1).natAbs=1:=by
      have ha0 : (e₁ 0).natAbs*g=(dvec 0).natAbs:=by
        have h:=congrArg Int.natAbs (he₁_mul 0)
        simpa [Int.natAbs_mul,mul_comm] using h
      have ha1 : (e₁ 1).natAbs*g=(dvec 1).natAbs:=by
        have h:=congrArg Int.natAbs (he₁_mul 1)
        simpa [Int.natAbs_mul,mul_comm] using h
      have hmul : Nat.gcd (e₁ 0).natAbs (e₁ 1).natAbs*g= g:=by
        rw [← Nat.gcd_mul_right,ha0,ha1]
      exact Nat.eq_of_mul_eq_mul_right hg_pos (by simpa using hmul)
    rcases exists_unimodular_partner e₁ he₁_prim with ⟨e₂,hdet1⟩
    rcases Finset.mem_image.1 hu₁C with ⟨x₁,hx₁F,rfl⟩
    rcases Finset.mem_image.1 hu₂C with ⟨x₂,hx₂F,rfl⟩
    have ⟨hψφ,hφψ,hB1_conv,_,hB1_N2,hB1_inj⟩:=
      unimodular_transform hB'conv e₁ e₂ x₁ (Or.inl hdet1)
    set φ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
      fun z => ![det2 e₁ e₂ * (e₂ 1*(z 0 - x₁ 0) - e₂ 0*(z 1 - x₁ 1)),
                 det2 e₁ e₂ * (-e₁ 1*(z 0 - x₁ 0)+e₁ 0*(z 1 - x₁ 1))]
    set B₁ := B'.image φ
    have hB1_inj_s:=hB1_inj s hB'inj
    have h0_mem : (![0,0] : Fin 2→ ℤ)∈B₁ := by
      refine Finset.mem_image.2 ⟨x₁,(Finset.mem_filter.1 hx₁F).1,?_⟩
      ext j;rcases fin2_cases j with rfl|rfl <;> simp [φ]
    have hx2_φ : φ x₂ = ![2*(g : ℤ)*(r : ℤ),0]:=by
      have hdiff : ∀ j : Fin 2,x₂ j - x₁ j=(2*(g : ℤ)*(r : ℤ))*e₁ j:=fun j=>by
        have h1:=hu_mul x₁ hx₁F j;have h2:=hu_mul x₂ hx₂F j
        have h3:=hdvec_mul j;have h4:=he₁_mul j
        rw [← h4] at h3
        have : x₂ j - x₁ j=(r : ℤ)*(u x₂ j - u x₁ j):=by linarith
        rw [this,← h3];ring
      ext j;rcases fin2_cases j with rfl|rfl
      · dsimp [φ]
        rw [hdet1,one_mul,hdiff 0,hdiff 1]
        dsimp [det2] at hdet1
        linear_combination (2*(g : ℤ)*(r : ℤ))*hdet1
      · dsimp [φ]
        rw [hdet1,one_mul,hdiff 0,hdiff 1];ring
    have h2r_mem : (![2*(r : ℤ),0] : Fin 2→ ℤ)∈B₁ := by
      have hx2B1 : (![2*(g : ℤ)*(r : ℤ),0] : Fin 2→ ℤ)∈B₁ :=
        hx2_φ ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.1 hx₂F).1
      apply hB1_conv.mem_segment h0_mem hx2B1 (t:=1/(g : ℝ))
        (by positivity) ((div_le_one (by exact_mod_cast hg_pos)).2 (by exact_mod_cast hg_pos))
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
          Int.cast_zero,mul_zero,zero_add]
        have hg0 : (g : ℝ)≠0:=by exact_mod_cast (ne_of_gt hg_pos)
        field_simp [hg0]
      · simp
    have hF_img : ∀ x∈F,∃ w : Fin 2→ ℤ,φ x = ![r*w 0,r*w 1]:=by
      intro x hx
      refine ⟨![det2 e₁ e₂ * (e₂ 1*(u x 0 - u x₁ 0) - e₂ 0*(u x 1 - u x₁ 1)),
                det2 e₁ e₂ * (-e₁ 1*(u x 0 - u x₁ 0)+e₁ 0*(u x 1 - u x₁ 1))],?_⟩
      have h0:=hu_mul x hx 0;have h1:=hu_mul x hx 1
      have h0':=hu_mul x₁ hx₁F 0;have h1':=hu_mul x₁ hx₁F 1
      have hd0 : x 0 - x₁ 0=(r : ℤ)*(u x 0 - u x₁ 0):=by linarith
      have hd1 : x 1 - x₁ 1=(r : ℤ)*(u x 1 - u x₁ 1):=by linarith
      ext j;rcases fin2_cases j with rfl|rfl <;>
        (simp only [φ,Matrix.cons_val_zero,Matrix.cons_val_one,hdet1,hd0,hd1];ring)
    let C₁ : Finset (Fin 2→ ℤ):=F.image (fun x => ![φ x 0/(r : ℤ),φ x 1/(r : ℤ)])
    have hC1_mul : ∀ w∈C₁,(![(r : ℤ)*w 0,(r : ℤ)*w 1] : Fin 2→ ℤ)∈B₁ := by
      intro w hw
      rcases Finset.mem_image.1 hw with ⟨x,hxF,rfl⟩
      rcases hF_img x hxF with ⟨w0,hw0⟩
      have hr0 : (r : ℤ)≠0:=by exact_mod_cast (ne_of_gt hr)
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      have heq : (![(r : ℤ)*(φ x 0/(r : ℤ)),(r : ℤ)*(φ x 1/(r : ℤ))] : Fin 2→ ℤ) = φ x:=by
        rw [hw0];ext j;rcases fin2_cases j with rfl|rfl <;> simp [Int.mul_ediv_cancel_left _ hr0]
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hxF).1
    have hC1_card : 5≤ C₁.card:=by
      have heq : C₁.card= F.card:=by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        rcases hF_img x hx with ⟨wx,hwx⟩
        rcases hF_img y hy with ⟨wy,hwy⟩
        have hr0 : (r : ℤ)≠0:=by exact_mod_cast (ne_of_gt hr)
        have hφxy : φ x = φ y:=by
          ext j;rcases fin2_cases j with rfl|rfl
          · have h0:=congrFun hxy 0
            simp only [Matrix.cons_val_zero,hwx,hwy,Int.mul_ediv_cancel_left _ hr0] at h0
            rw [hwx,hwy];simp [h0]
          · have h1:=congrFun hxy 1
            simp only [Matrix.cons_val_one,Matrix.cons_val_zero,hwx,hwy,Int.mul_ediv_cancel_left _ hr0] at h1
            rw [hwx,hwy];simp [h1]
        have := congrArg (fun z => ![x₁ 0+z 0*e₁ 0+z 1*e₂ 0,x₁ 1+z 0*e₁ 1+z 1*e₂ 1]) hφxy
        have hx' : ![x₁ 0 + φ x 0*e₁ 0 + φ x 1*e₂ 0,x₁ 1 + φ x 0*e₁ 1 + φ x 1*e₂ 1]= x:=hψφ x
        have hy' : ![x₁ 0 + φ y 0*e₁ 0 + φ y 1*e₂ 0,x₁ 1 + φ y 0*e₁ 1 + φ y 1*e₂ 1]= y:=hψφ y
        rw [hx',hy'] at this
        exact this
      omega
    have hline_le3 : (C₁.filter (fun w=>w 1=0)).card≤3:=by
      by_contra hgt;push Not at hgt
      set L:=C₁.filter (fun w=>w 1=0)
      set X:=L.image (fun w=>w 0)
      have hX_card : X.card= L.card:=by
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        ext j;rcases fin2_cases j with rfl|rfl
        · exact hab
        · exact (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm
      have hXne : X.Nonempty:=Finset.card_pos.1 (by omega)
      let a:=X.min' hXne
      let b:=X.max' hXne
      have hab : 3≤ b - a:=by
        have hsub : X⊆Finset.Icc a b:=fun x hx=>Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
        have hle:=Finset.card_le_card hsub
        rw [Int.card_Icc] at hle
        omega
      rcases Finset.mem_image.1 (Finset.min'_mem X hXne) with ⟨wa,hwaL,hwa0⟩
      rcases Finset.mem_image.1 (Finset.max'_mem X hXne) with ⟨wb,hwbL,hwb0⟩
      have hpa : (![(r : ℤ)*a,0] : Fin 2→ ℤ)∈B₁ := by
        have h:=hC1_mul wa (Finset.mem_filter.1 hwaL).1
        rwa [hwa0,(Finset.mem_filter.1 hwaL).2,mul_zero] at h
      have hpb : (![(r : ℤ)*b,0] : Fin 2→ ℤ)∈B₁ := by
        have h:=hC1_mul wb (Finset.mem_filter.1 hwbL).1
        rwa [hwb0,(Finset.mem_filter.1 hwbL).2,mul_zero] at h
      have hps : (![(r : ℤ)*a+(s : ℤ),0] : Fin 2→ ℤ)∈B₁ := by
        have hden : (0 : ℝ)<((r : ℤ)*(b - a) : ℝ):=by
          have : (0 : ℤ)<(r : ℤ)*(b - a):=by nlinarith
          exact_mod_cast this
        apply hB1_conv.mem_segment hpa hpb (t:=(s : ℝ)/((r : ℤ)*(b - a) : ℝ))
          (div_nonneg (Nat.cast_nonneg s) hden.le)
          ((div_le_one hden).2 (by
            have : (s : ℤ)≤(r : ℤ)*(b - a):=by nlinarith
            exact_mod_cast this))
        intro j;rcases fin2_cases j with rfl|rfl
        · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub]
          have hrR : (r : ℝ)≠0:=by exact_mod_cast (ne_of_gt hr)
          have hbaR : (b : ℝ) - (a : ℝ)≠0:=by
            have : (0 : ℤ)< b - a:=by omega
            have h' : (0 : ℝ)<((b - a : ℤ) : ℝ):=by exact_mod_cast this
            push_cast at h';linarith
          field_simp [hrR,hbaR];ring
        · simp
      have heq:=hB1_inj_s _ hpa _ hps fun j=>by
        rcases fin2_cases j with rfl|rfl
        · refine ⟨-1,?_⟩;simp
        · exact dvd_zero _
      have h0:=congrFun heq 0;simp at h0;omega
    set Off:=C₁.filter (fun w=>w 1≠0)
    have hOff_ge2 : 2≤ Off.card:=by
      have hpart:=Finset.card_filter_add_card_filter_not (s:=C₁) (p:=fun w : Fin 2→ ℤ=>w 1=0)
      have hOff_eq : Off= C₁.filter (fun w => ¬w 1=0):=rfl
      rw [← hOff_eq] at hpart
      omega
    have hN2_B1 : N2 r B₁ = r^2:=by
      by_cases hex2 : ∃ w∈Off,2≤(w 1).natAbs
      · rcases hex2 with ⟨w,hwOff,hw2⟩
        exact N2_eq_sq_of_base2r_height_ge2 hr hB1_conv h0_mem h2r_mem (w 0) (w 1) hw2
          (hC1_mul w (Finset.mem_filter.1 hwOff).1)
      · push Not at hex2
        rcases Finset.card_pos.1 (by omega : 0< Off.card) with ⟨w₁,hw₁⟩
        have hOff1 : 1≤(Off.erase w₁).card:=by rw [Finset.card_erase_of_mem hw₁];omega
        rcases Finset.card_pos.1 (by omega : 0<(Off.erase w₁).card) with ⟨w₂,hw₂⟩
        rcases Finset.mem_erase.1 hw₂ with ⟨hw21,hw₂Off⟩
        have hw1_pm : w₁ 1=1∨w₁ 1 = -1:=by
          have h1:=hex2 w₁ hw₁;have hne:=(Finset.mem_filter.1 hw₁).2;omega
        have hw2_pm : w₂ 1=1∨w₂ 1 = -1:=by
          have h1:=hex2 w₂ hw₂Off;have hne:=(Finset.mem_filter.1 hw₂Off).2;omega
        have hp1 : (![(r : ℤ)*w₁ 0,(r : ℤ)*w₁ 1] : Fin 2→ ℤ)∈B₁ :=
          hC1_mul w₁ (Finset.mem_filter.1 hw₁).1
        have hp2 : (![(r : ℤ)*w₂ 0,(r : ℤ)*w₂ 1] : Fin 2→ ℤ)∈B₁ :=
          hC1_mul w₂ (Finset.mem_filter.1 hw₂Off).1
        rcases hw1_pm with h1|h1 <;> rcases hw2_pm with h2|h2
        · have hne0 : w₁ 0≠w₂ 0:=fun heq=>hw21 (by
            ext j;rcases fin2_cases j with rfl|rfl;exact heq.symm;rw [h1,h2])
          rcases lt_or_gt_of_ne hne0 with hlt|hgt
          · exact N2_eq_sq_of_base2r_trapezoid hr hB1_conv h0_mem h2r_mem (w₁ 0) (w₂ 0) 1 (Or.inl rfl) hlt
              (by rwa [h1] at hp1) (by rwa [h2] at hp2)
          · exact N2_eq_sq_of_base2r_trapezoid hr hB1_conv h0_mem h2r_mem (w₂ 0) (w₁ 0) 1 (Or.inl rfl) hgt
              (by rwa [h2] at hp2) (by rwa [h1] at hp1)
        · exact N2_eq_sq_of_base2r_double hr hB1_conv h0_mem h2r_mem (w₁ 0) (w₂ 0)
            (by simpa [h1] using hp1) (by simpa [h2] using hp2)
        · exact N2_eq_sq_of_base2r_double hr hB1_conv h0_mem h2r_mem (w₂ 0) (w₁ 0)
            (by simpa [h2] using hp2) (by simpa [h1] using hp1)
        · have hne0 : w₁ 0≠w₂ 0:=fun heq=>hw21 (by
            ext j;rcases fin2_cases j with rfl|rfl;exact heq.symm;rw [h1,h2])
          rcases lt_or_gt_of_ne hne0 with hlt|hgt
          · exact N2_eq_sq_of_base2r_trapezoid hr hB1_conv h0_mem h2r_mem (w₁ 0) (w₂ 0) (-1) (Or.inr rfl) hlt
              (by rwa [h1] at hp1) (by rwa [h2] at hp2)
          · exact N2_eq_sq_of_base2r_trapezoid hr hB1_conv h0_mem h2r_mem (w₂ 0) (w₁ 0) (-1) (Or.inr rfl) hgt
              (by rwa [h2] at hp2) (by rwa [h1] at hp1)
    have hN2_B' : N2 r B'= r^2:=by rw [← hB1_N2 r,hN2_B1]
    have hB'_le : B'.card≤ s^2:=by
      have hcard_eq : B'.card= N2 s B':=by
        dsimp [N2];symm;apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        exact hB'inj x hx y hy fun j=>(dvd_zmod s (x j) (y j)).2 (congrFun hxy j)
      rw [hcard_eq];exact N2_le_sq hs B'
    rw [hN2_B',mul_comm (s^2)]
    exact Nat.mul_le_mul_left (r^2) hB'_le
lemma pl_ge2r {r : ℕ} (hr : 0< r) {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B) :
    ∀ s : ℕ,((2*r≤ s∧s≤3*r)∨4*r≤ s)→ r^2*N2 s B≤ s^2*N2 r B:=by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih=>
    intro hrange
    rcases hrange with ⟨h2,h3⟩|h4
    · exact pl_dich hr h2 h3 hB
    · by_cases h6 : s≤6*r
      · have h1:=pl_dich (r:=2*r) (s:=s) (by omega) (by omega) (by omega) hB
        have h2:=N2_dvd_le hr (by omega : 0<2*r) ⟨2,mul_comm 2 r⟩ B
        rw [Nat.mul_div_cancel 2 hr] at h2
        have h3 : (2*r)^2*N2 s B≤ s^2*(2^2*N2 r B):=
          le_trans h1 (Nat.mul_le_mul_left _ h2)
        have h4' : 4*(r^2*N2 s B)≤4*(s^2*N2 r B):=by linarith
        omega
      · by_cases h9 : s≤9*r
        · have h1:=pl_dich (r:=3*r) (s:=s) (by omega) (by omega) (by omega) hB
          have h2:=N2_dvd_le hr (by omega : 0<3*r) ⟨3,mul_comm 3 r⟩ B
          rw [Nat.mul_div_cancel 3 hr] at h2
          have h3 : (3*r)^2*N2 s B≤ s^2*(3^2*N2 r B):=
            le_trans h1 (Nat.mul_le_mul_left _ h2)
          have h4' : 9*(r^2*N2 s B)≤9*(s^2*N2 r B):=by linarith
          omega
        ·
          let m:=s/2
          have hm_lt : m< s:=Nat.div_lt_self (by omega) (by decide)
          have hm_ge4 : 4*r≤ m:=by omega
          have hm_pos : 0< m:=by omega
          have h1:=ih m hm_lt (Or.inr hm_ge4)
          have h2:=pl_dich hm_pos (by omega : 2*m≤ s) (by omega : s≤3*m) hB
          have hmul : m^2*(r^2*N2 s B)≤ m^2*(s^2*N2 r B):=by
            calc m^2*(r^2*N2 s B)
                = r^2*(m^2*N2 s B):=by ring
              _≤ r^2*(s^2*N2 m B):=Nat.mul_le_mul_left _ h2
              _= s^2*(r^2*N2 m B):=by ring
              _≤ s^2*(m^2*N2 r B):=Nat.mul_le_mul_left _ h1
              _= m^2*(s^2*N2 r B):=by ring
          exact Nat.le_of_mul_le_mul_left hmul (by positivity : 0< m^2)
lemma tri_det1 {u v : Fin 2→ ℤ} (hodd : Odd (det2 u v))
    (hempty : ∀ w : Fin 2→ ℤ,
      (∃ a b : ℝ,0≤ a∧0≤ b∧a+b≤1 ∧
        (w 0 : ℝ)= a*(u 0 : ℝ)+b*(v 0 : ℝ) ∧
        (w 1 : ℝ)= a*(u 1 : ℝ)+b*(v 1 : ℝ)) →
      w=0∨w= u∨w= v) :
    det2 u v=1∨det2 u v = -1:=by
  set D : ℤ:=det2 u v
  have hD_ne0 : D≠0:=by rintro h0;rcases hodd with ⟨k,hk⟩;omega
  by_contra hnot
  have hD_ge2 : 2≤ D.natAbs:=by omega
  have hex_f : ∃ f : Fin 2→ ℤ,∀ a b : ℤ,f≠![a*u 0+b*v 0,a*u 1+b*v 1]:=by
    by_contra hall;push Not at hall
    rcases hall ![1,0] with ⟨a₁,b₁,h1⟩
    rcases hall ![0,1] with ⟨a₂,b₂,h2⟩
    have h10 : (1 : ℤ)= a₁ * u 0+b₁ * v 0:=congrFun h1 0
    have h11 : (0 : ℤ)= a₁ * u 1+b₁ * v 1:=congrFun h1 1
    have h20 : (0 : ℤ)= a₂ * u 0+b₂ * v 0:=congrFun h2 0
    have h21 : (1 : ℤ)= a₂ * u 1+b₂ * v 1:=congrFun h2 1
    have hdet_mul : (a₁ * b₂ - b₁ * a₂)*D=1:=by
      have hprod : (a₁ * b₂ - b₁ * a₂)*D =
          (a₁ * u 0+b₁ * v 0)*(a₂ * u 1+b₂ * v 1) - (a₁ * u 1+b₁ * v 1)*(a₂ * u 0+b₂ * v 0):=by
        dsimp [D,det2];ring
      rw [hprod,← h10,← h21,← h11,← h20];ring
    have hmul_abs:=congrArg Int.natAbs hdet_mul
    rw [Int.natAbs_mul] at hmul_abs
    have h1abs : (1 : ℤ).natAbs=1:=rfl
    rw [h1abs] at hmul_abs
    have hD_le1 : D.natAbs≤1:=Nat.le_of_dvd (by decide) ⟨(a₁ * b₂ - b₁ * a₂).natAbs,by linarith⟩
    omega
  rcases hex_f with ⟨f,hf⟩
  have hDR : (D : ℝ)≠0:=by exact_mod_cast hD_ne0
  let α : ℝ:=((det2 f v : ℤ) : ℝ)/(D : ℝ)
  let β : ℝ:=((det2 u f : ℤ) : ℝ)/(D : ℝ)
  have hf_repr : ∀ j : Fin 2,(f j : ℝ) = α * (u j : ℝ) + β * (v j : ℝ):=by
    have hD' : (D : ℝ)=(u 0 : ℝ)*(v 1 : ℝ) - (u 1 : ℝ)*(v 0 : ℝ):=by
      dsimp [D,det2];push_cast;rfl
    intro j;rcases fin2_cases j with rfl|rfl
    · dsimp only [α,β];field_simp [hDR];rw [hD'];dsimp [det2];push_cast;ring
    · dsimp only [α,β];field_simp [hDR];rw [hD'];dsimp [det2];push_cast;ring
  let a : ℤ := ⌊α⌋
  let b : ℤ := ⌊β⌋
  let α' : ℝ := α - (a : ℝ)
  let β' : ℝ := β - (b : ℝ)
  have hα0 : 0 ≤ α':=sub_nonneg.2 (Int.floor_le α)
  have hα1 : α'<1:=by dsimp [α',a];exact Int.fract_lt_one α
  have hβ0 : 0 ≤ β':=sub_nonneg.2 (Int.floor_le β)
  have hβ1 : β'<1:=by dsimp [β',b];exact Int.fract_lt_one β
  let w : Fin 2→ ℤ := ![f 0 - a*u 0 - b*v 0,f 1 - a*u 1 - b*v 1]
  have hw_repr : ∀ j : Fin 2,(w j : ℝ) = α'*(u j : ℝ) + β'*(v j : ℝ):=by
    intro j;rcases fin2_cases j with rfl|rfl
    · have := hf_repr 0;simp only [w,Matrix.cons_val_zero,Int.cast_sub,Int.cast_mul,α',β'];linarith
    · have := hf_repr 1;simp only [w,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_sub,Int.cast_mul,α',β'];linarith
  have hw_ne0 : w≠0:=fun h=>hf a b (by
    ext j;rcases fin2_cases j with rfl|rfl
    · have h0:=congrFun h 0;simp only [w,Matrix.cons_val_zero,Pi.zero_apply] at h0 ⊢;linarith
    · have h1:=congrFun h 1;simp only [w,Matrix.cons_val_one,Matrix.cons_val_zero,Pi.zero_apply] at h1 ⊢;linarith)
  have hw_neu : w≠u:=fun h=>hf (a+1) b (by
    ext j;rcases fin2_cases j with rfl|rfl
    · have h0:=congrFun h 0;simp only [w,Matrix.cons_val_zero] at h0 ⊢;linarith
    · have h1:=congrFun h 1;simp only [w,Matrix.cons_val_one,Matrix.cons_val_zero] at h1 ⊢;linarith)
  have hw_nev : w≠v:=fun h=>hf a (b+1) (by
    ext j;rcases fin2_cases j with rfl|rfl
    · have h0:=congrFun h 0;simp only [w,Matrix.cons_val_zero] at h0 ⊢;linarith
    · have h1:=congrFun h 1;simp only [w,Matrix.cons_val_one,Matrix.cons_val_zero] at h1 ⊢;linarith)
  by_cases hsum : α' + β'≤1
  · rcases hempty w ⟨α',β',hα0,hβ0,hsum,hw_repr 0,hw_repr 1⟩ with h|h|h
    · exact hw_ne0 h
    · exact hw_neu h
    · exact hw_nev h
  · let w' : Fin 2→ ℤ := ![u 0+v 0 - w 0,u 1+v 1 - w 1]
    have hw'_repr : ∀ j : Fin 2,(w' j : ℝ)=(1 - α')*(u j : ℝ)+(1 - β')*(v j : ℝ):=by
      intro j;rcases fin2_cases j with rfl|rfl
      · have := hw_repr 0;simp only [w',Matrix.cons_val_zero,Int.cast_sub,Int.cast_add];linarith
      · have := hw_repr 1;simp only [w',Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_sub,Int.cast_add];linarith
    have hw'_ne0 : w'≠0:=fun h=>hf (a+1) (b+1) (by
      ext j;rcases fin2_cases j with rfl|rfl
      · have h0:=congrFun h 0;simp only [w',w,Matrix.cons_val_zero,Pi.zero_apply] at h0 ⊢;linarith
      · have h1:=congrFun h 1;simp only [w',w,Matrix.cons_val_one,Matrix.cons_val_zero,Pi.zero_apply] at h1 ⊢;linarith)
    have hw'_neu : w'≠u:=fun h=>hf a (b+1) (by
      ext j;rcases fin2_cases j with rfl|rfl
      · have h0:=congrFun h 0;simp only [w',w,Matrix.cons_val_zero] at h0 ⊢;linarith
      · have h1:=congrFun h 1;simp only [w',w,Matrix.cons_val_one,Matrix.cons_val_zero] at h1 ⊢;linarith)
    have hw'_nev : w'≠v:=fun h=>hf (a+1) b (by
      ext j;rcases fin2_cases j with rfl|rfl
      · have h0:=congrFun h 0;simp only [w',w,Matrix.cons_val_zero] at h0 ⊢;linarith
      · have h1:=congrFun h 1;simp only [w',w,Matrix.cons_val_one,Matrix.cons_val_zero] at h1 ⊢;linarith)
    rcases hempty w' ⟨1 - α',1 - β',by linarith,by linarith,by linarith,hw'_repr 0,hw'_repr 1⟩ with h|h|h
    · exact hw'_ne0 h
    · exact hw'_neu h
    · exact hw'_nev h
lemma N2_eq_sq_of_unit_square {r : ℕ} (hr : 0< r) {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    (h00 : (![0,0] : Fin 2→ ℤ)∈B) (h10 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B)
    (h01 : (![0,(r : ℤ)] : Fin 2→ ℤ)∈B) (h11 : (![(r : ℤ),(r : ℤ)] : Fin 2→ ℤ)∈B) :
    N2 r B= r^2:=by
  apply N2_eq_sq_of_full_rows hr
  intro y₀
  refine ⟨(y₀.val : ℤ),by simp,0,fun k => ?_⟩
  have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
  let a : ℝ:=(k.val : ℝ)/(r : ℝ)
  let b : ℝ:=(y₀.val : ℝ)/(r : ℝ)
  have ha0 : 0≤ a:=by positivity
  have ha1 : a≤1:=(div_le_one hrR).2 (by exact_mod_cast le_of_lt k.isLt)
  have hb0 : 0≤ b:=by positivity
  have hb1 : b≤1:=(div_le_one hrR).2 (by exact_mod_cast le_of_lt y₀.isLt)
  apply hB.mem_of_convex4 h00 h10 h01 h11
    (mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1))
    (mul_nonneg ha0 (sub_nonneg.2 hb1))
    (mul_nonneg (sub_nonneg.2 ha1) hb0)
    (mul_nonneg ha0 hb0) (by ring)
  intro j;rcases fin2_cases j with rfl|rfl
  · simp only [Matrix.cons_val_zero,zero_add,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
    dsimp [a,b];field_simp [ne_of_gt hrR];ring
  · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
    dsimp [a,b];field_simp [ne_of_gt hrR];ring
lemma N2_eq_sq_of_centered_triangle {r : ℕ} (hr : 0< r) {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    (h00 : (![0,0] : Fin 2→ ℤ)∈B) (h10 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B)
    (h01 : (![0,(r : ℤ)] : Fin 2→ ℤ)∈B) (hnn : (![-(r : ℤ),-(r : ℤ)] : Fin 2→ ℤ)∈B) :
    N2 r B= r^2:=by
  have : NeZero r:=⟨Nat.ne_of_gt hr⟩
  apply le_antisymm (N2_le_sq hr B)
  have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
  dsimp [N2]
  have hsub : Finset.univ⊆B.image (fun z (j : Fin 2)=>(z j : ZMod r)):=by
    intro g _
    let i : ℕ:=(g 0).val
    let j : ℕ:=(g 1).val
    have hi : i< r:=ZMod.val_lt _
    have hj : j< r:=ZMod.val_lt _
    have hmem : ∀ z : Fin 2→ ℤ,z∈B→(z 0 : ZMod r)= g 0→(z 1 : ZMod r)= g 1 →
        g∈B.image (fun z (j : Fin 2)=>(z j : ZMod r)):=fun z hz h0 h1=>
      Finset.mem_image.2 ⟨z,hz,by ext k;rcases fin2_cases k with rfl|rfl <;> assumption⟩
    by_cases h1 : i+j≤ r
    · apply hmem ![(i : ℤ),(j : ℤ)] _ (by simp [i]) (by simp [j])
      have hiR : (0 : ℝ)≤(i : ℝ)/(r : ℝ):=by positivity
      have hjR : (0 : ℝ)≤(j : ℝ)/(r : ℝ):=by positivity
      have hs : (i : ℝ)/(r : ℝ)+(j : ℝ)/(r : ℝ)≤1:=by
        rw [← add_div,div_le_one hrR];exact_mod_cast h1
      apply hB.mem_of_convex3 h00 h10 h01 (sub_nonneg.2 hs) hiR hjR (by ring)
      intro k;rcases fin2_cases k with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add,add_zero]
        field_simp [ne_of_gt hrR]
      · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
        field_simp [ne_of_gt hrR]
    · by_cases h2 : j≤2*i∧i≤2*j
      · apply hmem ![(i : ℤ) - (r : ℤ),(j : ℤ) - (r : ℤ)] _ (by simp [i]) (by simp [j])
        let α : ℝ:=((2*i - j : ℤ) : ℝ)/(3*(r : ℝ))
        let β : ℝ:=((2*j - i : ℤ) : ℝ)/(3*(r : ℝ))
        let γ : ℝ:=((3*r - i - j : ℤ) : ℝ)/(3*(r : ℝ))
        have hα0 : 0 ≤ α := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*i - j by omega)) (by positivity)
        have hβ0 : 0 ≤ β := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*j - i by omega)) (by positivity)
        have hγ0 : 0 ≤ γ := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤3*r - i - j by omega)) (by positivity)
        apply hB.mem_of_convex3 h10 h01 hnn hα0 hβ0 hγ0
          (by dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring)
        intro k;rcases fin2_cases k with rfl|rfl
        · simp only [Matrix.cons_val_zero,Int.cast_sub,Int.cast_natCast,Int.cast_zero,Int.cast_neg,mul_zero,add_zero]
          dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring
        · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_sub,Int.cast_natCast,Int.cast_zero,Int.cast_neg,mul_zero,zero_add]
          dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring
      · by_cases h3 : 2*i< j
        · apply hmem ![(i : ℤ),(j : ℤ) - (r : ℤ)] _ (by simp [i]) (by simp [j])
          let α : ℝ:=((2*r+2*i - j : ℤ) : ℝ)/(3*(r : ℝ))
          let β : ℝ:=((2*j - r - i : ℤ) : ℝ)/(3*(r : ℝ))
          let γ : ℝ:=((2*r - i - j : ℤ) : ℝ)/(3*(r : ℝ))
          have hα0 : 0 ≤ α := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*r+2*i - j by omega)) (by positivity)
          have hβ0 : 0 ≤ β := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*j - r - i by omega)) (by positivity)
          have hγ0 : 0 ≤ γ := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*r - i - j by omega)) (by positivity)
          apply hB.mem_of_convex3 h10 h01 hnn hα0 hβ0 hγ0
            (by dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring)
          intro k;rcases fin2_cases k with rfl|rfl
          · simp only [Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,Int.cast_neg,mul_zero,add_zero]
            dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring
          · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_sub,Int.cast_natCast,Int.cast_zero,Int.cast_neg,mul_zero,zero_add]
            dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring
        · have h4 : 2*j< i:=by omega
          apply hmem ![(i : ℤ) - (r : ℤ),(j : ℤ)] _ (by simp [i]) (by simp [j])
          let α : ℝ:=((2*i - r - j : ℤ) : ℝ)/(3*(r : ℝ))
          let β : ℝ:=((2*r+2*j - i : ℤ) : ℝ)/(3*(r : ℝ))
          let γ : ℝ:=((2*r - i - j : ℤ) : ℝ)/(3*(r : ℝ))
          have hα0 : 0 ≤ α := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*i - r - j by omega)) (by positivity)
          have hβ0 : 0 ≤ β := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*r+2*j - i by omega)) (by positivity)
          have hγ0 : 0 ≤ γ := div_nonneg (by exact_mod_cast (show (0 : ℤ)≤2*r - i - j by omega)) (by positivity)
          apply hB.mem_of_convex3 h10 h01 hnn hα0 hβ0 hγ0
            (by dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring)
          intro k;rcases fin2_cases k with rfl|rfl
          · simp only [Matrix.cons_val_zero,Int.cast_sub,Int.cast_natCast,Int.cast_zero,Int.cast_neg,mul_zero,add_zero]
            dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring
          · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,Int.cast_neg,mul_zero,zero_add]
            dsimp [α,β,γ];push_cast;field_simp [ne_of_gt hrR];ring
  calc r^2=(Finset.univ : Finset (Fin 2→ ZMod r)).card:=by simp [ZMod.card]
    _≤(B.image (fun z (j : Fin 2)=>(z j : ZMod r))).card:=Finset.card_le_card hsub
lemma fiber4_case_interior {r : ℕ} (hr : 0< r) {B' C : Finset (Fin 2→ ℤ)}
    (hB' : LatConv2 B') (hC_conv : LatConv2 C) (hC_card4 : C.card=4)
    {x₀ : Fin 2→ ℤ}
    (hC_lift : ∀ w∈C,(![x₀ 0+(r : ℤ)*w 0,x₀ 1+(r : ℤ)*w 1] : Fin 2→ ℤ)∈B')
    (hdet_odd : ∀ q₀∈C,∀ q₁∈C,∀ q₂∈C,q₀≠q₁ → q₀≠q₂ → q₁≠q₂ →
      Odd (det2 (fun j=>q₁ j - q₀ j) (fun j=>q₂ j - q₀ j)))
    (q₀ : Fin 2→ ℤ) (h0 : q₀∈C) (q₁ : Fin 2→ ℤ) (h1 : q₁∈C)
    (q₂ : Fin 2→ ℤ) (h2 : q₂∈C) (q₃ : Fin 2→ ℤ) (h3 : q₃∈C)
    (h01 : q₀≠q₁) (h02 : q₀≠q₂) (h03 : q₀≠q₃)
    (h12 : q₁≠q₂) (h13 : q₁≠q₃) (h23 : q₂≠q₃)
    (hint : ∃ c₁ c₂ c₃ : ℝ,0< c₁∧0< c₂∧0< c₃∧c₁ + c₂ + c₃ = 1 ∧
      ∀ j : Fin 2,(q₀ j : ℝ)= c₁ * (q₁ j : ℝ)+c₂ * (q₂ j : ℝ)+c₃ * (q₃ j : ℝ)) :
    N2 r B'= r^2:=by
  rcases hint with ⟨c₁,c₂,c₃,hc1,hc2,hc3,hcsum,hq0_eq⟩
  have hC_eq : C={q₀,q₁,q₂,q₃}:=by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h01,h02,h03]),
          Finset.card_insert_of_notMem (by simp [h12,h13]),
          Finset.card_insert_of_notMem (by simp [h23]),Finset.card_singleton,hC_card4]
  let e₁ : Fin 2→ ℤ:=fun j=>q₁ j - q₀ j
  let e₂ : Fin 2→ ℤ:=fun j=>q₂ j - q₀ j
  let e₃ : Fin 2→ ℤ:=fun j=>q₃ j - q₀ j
  have hrel : ∀ j : Fin 2,c₁ * (e₁ j : ℝ)+c₂ * (e₂ j : ℝ)+c₃ * (e₃ j : ℝ)=0:=fun j=>by
    have := hq0_eq j;dsimp [e₁,e₂,e₃];push_cast;linear_combination -this - (q₀ j : ℝ)*hcsum
  have hempty_sub : ∀ (a b d : Fin 2→ ℤ) (ca cb cd : ℝ),
      0< ca→0< cb→0< cd →
      (∀ j : Fin 2,ca*(a j : ℝ)+cb*(b j : ℝ)+cd*(d j : ℝ)=0) →
      ({q₀,![q₀ 0+a 0,q₀ 1+a 1],![q₀ 0+b 0,q₀ 1+b 1],![q₀ 0+d 0,q₀ 1+d 1]} : Finset (Fin 2→ ℤ))= C →
      Odd (det2 a b) →
      det2 a b=1∨det2 a b = -1:=by
    intro a b d ca cb cd hca hcb hcd hlin hset hodd
    apply tri_det1 hodd
    intro w ⟨α,β,hα0,hβ0,hαβ,hw0,hw1⟩
    let pw : Fin 2→ ℤ := ![q₀ 0+w 0,q₀ 1+w 1]
    have hpa : (![q₀ 0+a 0,q₀ 1+a 1] : Fin 2→ ℤ)∈C:=by rw [← hset];simp
    have hpb : (![q₀ 0+b 0,q₀ 1+b 1] : Fin 2→ ℤ)∈C:=by rw [← hset];simp
    have hpwC : pw∈C:=by
      apply hC_conv.mem_of_convex3 h0 hpa hpb (sub_nonneg.2 hαβ) hα0 hβ0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [pw,Matrix.cons_val_zero,Int.cast_add];linarith
      · simp only [pw,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_add];linarith
    rw [← hset] at hpwC
    simp only [Finset.mem_insert,Finset.mem_singleton] at hpwC
    rcases hpwC with h|h|h|h
    · left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw] at this ⊢;linarith
      · have := congrFun h 1;simp [pw] at this ⊢;linarith
    · right;left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw] at this;linarith
      · have := congrFun h 1;simp [pw] at this;linarith
    · right;right;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw] at this;linarith
      · have := congrFun h 1;simp [pw] at this;linarith
    · exfalso
      have hwd : w= d:=by
        ext j;rcases fin2_cases j with rfl|rfl
        · have := congrFun h 0;simp [pw] at this;linarith
        · have := congrFun h 1;simp [pw] at this;linarith
      rw [hwd] at hw0 hw1
      have hlin0:=hlin 0;have hlin1:=hlin 1
      have hdet0 : (det2 a b : ℝ)*(cd * α + ca)=0:=by
        dsimp [det2];push_cast
        linear_combination (b 1 : ℝ)*(hlin0 - cd*hw0) - (b 0 : ℝ)*(hlin1 - cd*hw1)
      have hDne : (det2 a b : ℝ)≠0:=by
        intro hd0;have h0' : det2 a b=0:=by exact_mod_cast hd0
        rcases hodd with ⟨k,hk⟩;rw [h0'] at hk;omega
      have := (mul_eq_zero.1 hdet0).resolve_left hDne
      nlinarith
  have hset12 : ({q₀,![q₀ 0+e₁ 0,q₀ 1+e₁ 1],![q₀ 0+e₂ 0,q₀ 1+e₂ 1],![q₀ 0+e₃ 0,q₀ 1+e₃ 1]} : Finset (Fin 2→ ℤ))= C:=by
    have h1e : (![q₀ 0+e₁ 0,q₀ 1+e₁ 1] : Fin 2→ ℤ)= q₁ := by ext j;rcases fin2_cases j with rfl|rfl <;> simp [e₁]
    have h2e : (![q₀ 0+e₂ 0,q₀ 1+e₂ 1] : Fin 2→ ℤ)= q₂ := by ext j;rcases fin2_cases j with rfl|rfl <;> simp [e₂]
    have h3e : (![q₀ 0+e₃ 0,q₀ 1+e₃ 1] : Fin 2→ ℤ)= q₃ := by ext j;rcases fin2_cases j with rfl|rfl <;> simp [e₃]
    rw [h1e,h2e,h3e,← hC_eq]
  have hd12 : det2 e₁ e₂ = 1∨det2 e₁ e₂ = -1:=
    hempty_sub e₁ e₂ e₃ c₁ c₂ c₃ hc1 hc2 hc3 hrel hset12 (hdet_odd q₀ h0 q₁ h1 q₂ h2 h01 h02 h12)
  have hd23 : det2 e₂ e₃ = 1∨det2 e₂ e₃ = -1:=by
    have hset' : ({q₀,![q₀ 0+e₂ 0,q₀ 1+e₂ 1],![q₀ 0+e₃ 0,q₀ 1+e₃ 1],![q₀ 0+e₁ 0,q₀ 1+e₁ 1]} : Finset (Fin 2→ ℤ))= C:=by
      rw [← hset12];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    exact hempty_sub e₂ e₃ e₁ c₂ c₃ c₁ hc2 hc3 hc1 (fun j=>by linarith [hrel j]) hset'
      (hdet_odd q₀ h0 q₂ h2 q₃ h3 h02 h03 h23)
  have hd31 : det2 e₃ e₁ = 1∨det2 e₃ e₁ = -1:=by
    have hset' : ({q₀,![q₀ 0+e₃ 0,q₀ 1+e₃ 1],![q₀ 0+e₁ 0,q₀ 1+e₁ 1],![q₀ 0+e₂ 0,q₀ 1+e₂ 1]} : Finset (Fin 2→ ℤ))= C:=by
      rw [← hset12];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    exact hempty_sub e₃ e₁ e₂ c₃ c₁ c₂ hc3 hc1 hc2 (fun j=>by linarith [hrel j]) hset'
      (hdet_odd q₀ h0 q₃ h3 q₁ h1 h03 h01 h13.symm)
  have hsign1 : c₁ * (det2 e₁ e₂ : ℝ)= c₃ * (det2 e₂ e₃ : ℝ):=by
    have h0:=hrel 0;have h1:=hrel 1
    dsimp [det2];push_cast
    linear_combination (e₂ 1 : ℝ)*h0 - (e₂ 0 : ℝ)*h1
  have hsign2 : c₂ * (det2 e₁ e₂ : ℝ)= c₃ * (det2 e₃ e₁ : ℝ):=by
    have h0:=hrel 0;have h1:=hrel 1
    dsimp [det2];push_cast
    linear_combination -(e₁ 1 : ℝ)*h0+(e₁ 0 : ℝ)*h1
  have hs_eq1 : det2 e₂ e₃ = det2 e₁ e₂ := by
    rcases hd12 with h1|h1 <;> rcases hd23 with h2|h2
    · rw [h1,h2]
    · rw [h1,h2] at hsign1;norm_num at hsign1;linarith
    · rw [h1,h2] at hsign1;norm_num at hsign1;linarith
    · rw [h1,h2]
  have hs_eq2 : det2 e₃ e₁ = det2 e₁ e₂ := by
    rcases hd12 with h1|h1 <;> rcases hd31 with h2|h2
    · rw [h1,h2]
    · rw [h1,h2] at hsign2;norm_num at hsign2;linarith
    · rw [h1,h2] at hsign2;norm_num at hsign2;linarith
    · rw [h1,h2]
  have hsum0 : ∀ j : Fin 2,e₁ j+e₂ j+e₃ j=0:=by
    have hcramer : ∀ j : Fin 2,det2 e₂ e₃ * e₁ j+det2 e₃ e₁ * e₂ j+det2 e₁ e₂ * e₃ j=0:=by
      intro j;rcases fin2_cases j with rfl|rfl <;> (dsimp [det2];ring)
    intro j
    have hcj:=hcramer j
    rw [hs_eq1,hs_eq2] at hcj
    have hfac : det2 e₁ e₂ * (e₁ j+e₂ j+e₃ j)=0:=by linarith
    rcases hd12 with hd|hd <;> rw [hd] at hfac <;> linarith
  let c₀ : Fin 2→ ℤ := ![x₀ 0+(r : ℤ)*q₀ 0,x₀ 1+(r : ℤ)*q₀ 1]
  have ⟨_,_,hB1_conv,_,hB1_N2,_⟩:=unimodular_transform hB' e₁ e₂ c₀ hd12
  set φ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
    fun z => ![det2 e₁ e₂ * (e₂ 1*(z 0 - c₀ 0) - e₂ 0*(z 1 - c₀ 1)),
               det2 e₁ e₂ * (-e₁ 1*(z 0 - c₀ 0)+e₁ 0*(z 1 - c₀ 1))]
  have hd_sq : det2 e₁ e₂ * det2 e₁ e₂ = 1:=by rcases hd12 with h|h <;> simp [h]
  have h00 : (![0,0] : Fin 2→ ℤ)∈B'.image φ :=
    Finset.mem_image.2 ⟨c₀,hC_lift q₀ h0,by ext j;rcases fin2_cases j with rfl|rfl <;> simp [φ]⟩
  have h10 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B'.image φ := by
    refine Finset.mem_image.2 ⟨![x₀ 0+(r : ℤ)*q₁ 0,x₀ 1+(r : ℤ)*q₁ 1],hC_lift q₁ h1,?_⟩
    ext j;rcases fin2_cases j with rfl|rfl
    · dsimp [φ,c₀,e₁,det2] at hd_sq ⊢
      have hdiff0 : x₀ 0+(r : ℤ)*q₁ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₁ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₁ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₁ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1];linear_combination (r : ℤ)*hd_sq
    · dsimp [φ,c₀,e₁];ring
  have h01 : (![0,(r : ℤ)] : Fin 2→ ℤ)∈B'.image φ := by
    refine Finset.mem_image.2 ⟨![x₀ 0+(r : ℤ)*q₂ 0,x₀ 1+(r : ℤ)*q₂ 1],hC_lift q₂ h2,?_⟩
    ext j;rcases fin2_cases j with rfl|rfl
    · dsimp [φ,c₀,e₂];ring
    · dsimp [φ,c₀,e₂,det2] at hd_sq ⊢
      have hdiff0 : x₀ 0+(r : ℤ)*q₂ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₂ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₂ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₂ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1];linear_combination (r : ℤ)*hd_sq
  have hnn : (![-(r : ℤ),-(r : ℤ)] : Fin 2→ ℤ)∈B'.image φ := by
    refine Finset.mem_image.2 ⟨![x₀ 0+(r : ℤ)*q₃ 0,x₀ 1+(r : ℤ)*q₃ 1],hC_lift q₃ h3,?_⟩
    have he30 : q₃ 0 - q₀ 0 = -e₁ 0 - e₂ 0:=by have := hsum0 0;dsimp [e₃] at this;linarith
    have he31 : q₃ 1 - q₀ 1 = -e₁ 1 - e₂ 1:=by have := hsum0 1;dsimp [e₃] at this;linarith
    ext j;rcases fin2_cases j with rfl|rfl
    · dsimp [φ,c₀]
      have hdiff0 : x₀ 0+(r : ℤ)*q₃ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₃ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₃ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₃ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1,he30,he31]
      dsimp [det2] at hd_sq ⊢;linear_combination -(r : ℤ)*hd_sq
    · dsimp [φ,c₀]
      have hdiff0 : x₀ 0+(r : ℤ)*q₃ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₃ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₃ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₃ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1,he30,he31]
      dsimp [det2] at hd_sq ⊢;linear_combination -(r : ℤ)*hd_sq
  rw [← hB1_N2 r]
  exact N2_eq_sq_of_centered_triangle hr hB1_conv h00 h10 h01 hnn
lemma fiber4_case_convex {r : ℕ} (hr : 0< r) {B' C : Finset (Fin 2→ ℤ)}
    (hB' : LatConv2 B') (hC_conv : LatConv2 C) (hC_card4 : C.card=4)
    {x₀ : Fin 2→ ℤ}
    (hC_lift : ∀ w∈C,(![x₀ 0+(r : ℤ)*w 0,x₀ 1+(r : ℤ)*w 1] : Fin 2→ ℤ)∈B')
    (hdet_odd : ∀ q₀∈C,∀ q₁∈C,∀ q₂∈C,q₀≠q₁ → q₀≠q₂ → q₁≠q₂ →
      Odd (det2 (fun j=>q₁ j - q₀ j) (fun j=>q₂ j - q₀ j)))
    (q₀ : Fin 2→ ℤ) (h0 : q₀∈C) (q₁ : Fin 2→ ℤ) (h1 : q₁∈C)
    (q₂ : Fin 2→ ℤ) (h2 : q₂∈C) (q₃ : Fin 2→ ℤ) (h3 : q₃∈C)
    (h01 : q₀≠q₁) (h02 : q₀≠q₂) (h03 : q₀≠q₃)
    (h12 : q₁≠q₂) (h13 : q₁≠q₃) (h23 : q₂≠q₃)
    (hconv_pos : ∃ α β : ℝ,0 < α∧0 < β∧1 < α + β ∧
      ∀ j : Fin 2,(q₃ j - q₀ j : ℝ) = α * (q₁ j - q₀ j : ℝ) + β * (q₂ j - q₀ j : ℝ)) :
    N2 r B'= r^2:=by
  rcases hconv_pos with ⟨α,β,hα,hβ,hαβ,hq3_eq⟩
  have hC_eq : C={q₀,q₁,q₂,q₃}:=by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h01,h02,h03]),
          Finset.card_insert_of_notMem (by simp [h12,h13]),
          Finset.card_insert_of_notMem (by simp [h23]),Finset.card_singleton,hC_card4]
  let e₁ : Fin 2→ ℤ:=fun j=>q₁ j - q₀ j
  let e₂ : Fin 2→ ℤ:=fun j=>q₂ j - q₀ j
  let e₃ : Fin 2→ ℤ:=fun j=>q₃ j - q₀ j
  have hodd12:=hdet_odd q₀ h0 q₁ h1 q₂ h2 h01 h02 h12
  have hodd13:=hdet_odd q₀ h0 q₁ h1 q₃ h3 h01 h03 h13
  have hodd32:=hdet_odd q₀ h0 q₃ h3 q₂ h2 h03 h02 h23.symm
  have hD12_ne : (det2 e₁ e₂ : ℝ)≠0:=by
    intro h;have h0' : det2 e₁ e₂ = 0:=by exact_mod_cast h
    rcases hodd12 with ⟨k,hk⟩;rw [h0'] at hk;omega
  have hd12 : det2 e₁ e₂ = 1∨det2 e₁ e₂ = -1:=by
    apply tri_det1 hodd12
    intro w ⟨a,b,ha0,hb0,hab,hw0,hw1⟩
    let pw : Fin 2→ ℤ := ![q₀ 0+w 0,q₀ 1+w 1]
    have hpwC : pw∈C:=by
      apply hC_conv.mem_of_convex3 h0 h1 h2 (sub_nonneg.2 hab) ha0 hb0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [pw,Matrix.cons_val_zero,Int.cast_add];push_cast at hw0;linarith
      · simp only [pw,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_add];push_cast at hw1;linarith
    rw [hC_eq] at hpwC;simp only [Finset.mem_insert,Finset.mem_singleton] at hpwC
    rcases hpwC with h|h|h|h
    · left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw] at this ⊢;linarith
      · have := congrFun h 1;simp [pw] at this ⊢;linarith
    · right;left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw,e₁] at this ⊢;linarith
      · have := congrFun h 1;simp [pw,e₁] at this ⊢;linarith
    · right;right;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw,e₂] at this ⊢;linarith
      · have := congrFun h 1;simp [pw,e₂] at this ⊢;linarith
    · exfalso
      have hw30 : (w 0 : ℝ)=(q₃ 0 - q₀ 0 : ℝ):=by
        have := congrFun h 0;simp [pw] at this;exact_mod_cast (by linarith : w 0= q₃ 0 - q₀ 0)
      have hw31 : (w 1 : ℝ)=(q₃ 1 - q₀ 1 : ℝ):=by
        have := congrFun h 1;simp [pw] at this;exact_mod_cast (by linarith : w 1= q₃ 1 - q₀ 1)
      have hq0:=hq3_eq 0;have hq1:=hq3_eq 1
      have ha_eq : (det2 e₁ e₂ : ℝ)*(a - α)=0:=by
        dsimp [det2,e₁,e₂] at hw0 hw1 ⊢;push_cast at hw0 hw1 ⊢
        linear_combination -(q₂ 1 - q₀ 1 : ℝ)*(hw0 - hw30 - hq0)+(q₂ 0 - q₀ 0 : ℝ)*(hw1 - hw31 - hq1)
      have hb_eq : (det2 e₁ e₂ : ℝ)*(b - β)=0:=by
        dsimp [det2,e₁,e₂] at hw0 hw1 ⊢;push_cast at hw0 hw1 ⊢
        linear_combination (q₁ 1 - q₀ 1 : ℝ)*(hw0 - hw30 - hq0) - (q₁ 0 - q₀ 0 : ℝ)*(hw1 - hw31 - hq1)
      have haα : a = α := sub_eq_zero.1 ((mul_eq_zero.1 ha_eq).resolve_left hD12_ne)
      have hbβ : b = β := sub_eq_zero.1 ((mul_eq_zero.1 hb_eq).resolve_left hD12_ne)
      linarith
  have hd13 : det2 e₁ e₃ = 1∨det2 e₁ e₃ = -1:=by
    apply tri_det1 hodd13
    intro w ⟨a,b,ha0,hb0,hab,hw0,hw1⟩
    let pw : Fin 2→ ℤ := ![q₀ 0+w 0,q₀ 1+w 1]
    have hpwC : pw∈C:=by
      apply hC_conv.mem_of_convex3 h0 h1 h3 (sub_nonneg.2 hab) ha0 hb0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [pw,Matrix.cons_val_zero,Int.cast_add];push_cast at hw0;linarith
      · simp only [pw,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_add];push_cast at hw1;linarith
    rw [hC_eq] at hpwC;simp only [Finset.mem_insert,Finset.mem_singleton] at hpwC
    rcases hpwC with h|h|h|h
    · left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw] at this ⊢;linarith
      · have := congrFun h 1;simp [pw] at this ⊢;linarith
    · right;left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw,e₁] at this ⊢;linarith
      · have := congrFun h 1;simp [pw,e₁] at this ⊢;linarith
    · exfalso
      have hw20 : (w 0 : ℝ)=(e₂ 0 : ℝ):=by
        have := congrFun h 0;simp [pw] at this;dsimp [e₂];exact_mod_cast (by linarith : w 0= q₂ 0 - q₀ 0)
      have hw21 : (w 1 : ℝ)=(e₂ 1 : ℝ):=by
        have := congrFun h 1;simp [pw] at this;dsimp [e₂];exact_mod_cast (by linarith : w 1= q₂ 1 - q₀ 1)
      have hq0:=hq3_eq 0;have hq1:=hq3_eq 1
      have hbad : (det2 e₁ e₂ : ℝ)*(a+b * α)=0:=by
        dsimp [det2,e₁,e₂,e₃] at hw0 hw1 hw20 hw21 ⊢;push_cast at hw0 hw1 hw20 hw21 ⊢
        linear_combination -(q₂ 1 - q₀ 1 : ℝ)*(hw0 - hw20+b*hq0)+(q₂ 0 - q₀ 0 : ℝ)*(hw1 - hw21+b*hq1)
      have hbad' : (det2 e₁ e₂ : ℝ)*(b * β - 1)=0:=by
        dsimp [det2,e₁,e₂,e₃] at hw0 hw1 hw20 hw21 ⊢;push_cast at hw0 hw1 hw20 hw21 ⊢
        linear_combination (q₁ 1 - q₀ 1 : ℝ)*(hw0 - hw20+b*hq0) - (q₁ 0 - q₀ 0 : ℝ)*(hw1 - hw21+b*hq1)
      have h1:=(mul_eq_zero.1 hbad).resolve_left hD12_ne
      have h2:=(mul_eq_zero.1 hbad').resolve_left hD12_ne
      nlinarith
    · right;right;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw,e₃] at this ⊢;linarith
      · have := congrFun h 1;simp [pw,e₃] at this ⊢;linarith
  have hd32 : det2 e₃ e₂ = 1∨det2 e₃ e₂ = -1:=by
    apply tri_det1 hodd32
    intro w ⟨a,b,ha0,hb0,hab,hw0,hw1⟩
    let pw : Fin 2→ ℤ := ![q₀ 0+w 0,q₀ 1+w 1]
    have hpwC : pw∈C:=by
      apply hC_conv.mem_of_convex3 h0 h3 h2 (sub_nonneg.2 hab) ha0 hb0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [pw,Matrix.cons_val_zero,Int.cast_add];push_cast at hw0;linarith
      · simp only [pw,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_add];push_cast at hw1;linarith
    rw [hC_eq] at hpwC;simp only [Finset.mem_insert,Finset.mem_singleton] at hpwC
    rcases hpwC with h|h|h|h
    · left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw] at this ⊢;linarith
      · have := congrFun h 1;simp [pw] at this ⊢;linarith
    · exfalso
      have hw10 : (w 0 : ℝ)=(e₁ 0 : ℝ):=by
        have := congrFun h 0;simp [pw] at this;dsimp [e₁];exact_mod_cast (by linarith : w 0= q₁ 0 - q₀ 0)
      have hw11 : (w 1 : ℝ)=(e₁ 1 : ℝ):=by
        have := congrFun h 1;simp [pw] at this;dsimp [e₁];exact_mod_cast (by linarith : w 1= q₁ 1 - q₀ 1)
      have hq0:=hq3_eq 0;have hq1:=hq3_eq 1
      have hbad : (det2 e₁ e₂ : ℝ)*(a * α - 1)=0:=by
        dsimp [det2,e₁,e₂,e₃] at hw0 hw1 hw10 hw11 ⊢;push_cast at hw0 hw1 hw10 hw11 ⊢
        linear_combination -(q₂ 1 - q₀ 1 : ℝ)*(hw0 - hw10+a*hq0)+(q₂ 0 - q₀ 0 : ℝ)*(hw1 - hw11+a*hq1)
      have hbad' : (det2 e₁ e₂ : ℝ)*(a * β + b)=0:=by
        dsimp [det2,e₁,e₂,e₃] at hw0 hw1 hw10 hw11 ⊢;push_cast at hw0 hw1 hw10 hw11 ⊢
        linear_combination (q₁ 1 - q₀ 1 : ℝ)*(hw0 - hw10+a*hq0) - (q₁ 0 - q₀ 0 : ℝ)*(hw1 - hw11+a*hq1)
      have h1:=(mul_eq_zero.1 hbad).resolve_left hD12_ne
      have h2:=(mul_eq_zero.1 hbad').resolve_left hD12_ne
      nlinarith
    · right;right;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw,e₂] at this ⊢;linarith
      · have := congrFun h 1;simp [pw,e₂] at this ⊢;linarith
    · right;left;ext j;rcases fin2_cases j with rfl|rfl
      · have := congrFun h 0;simp [pw,e₃] at this ⊢;linarith
      · have := congrFun h 1;simp [pw,e₃] at this ⊢;linarith
  have hdet_β : (det2 e₁ e₃ : ℝ) = β * (det2 e₁ e₂ : ℝ):=by
    have h0:=hq3_eq 0;have h1:=hq3_eq 1
    dsimp [det2,e₁,e₂,e₃];push_cast
    linear_combination (q₁ 0 - q₀ 0 : ℝ)*h1 - (q₁ 1 - q₀ 1 : ℝ)*h0
  have hdet_α : (det2 e₃ e₂ : ℝ) = α * (det2 e₁ e₂ : ℝ):=by
    have h0:=hq3_eq 0;have h1:=hq3_eq 1
    dsimp [det2,e₁,e₂,e₃];push_cast
    linear_combination (q₂ 1 - q₀ 1 : ℝ)*h0 - (q₂ 0 - q₀ 0 : ℝ)*h1
  have hα1 : α = 1:=by
    rcases hd12 with h1|h1 <;> rcases hd32 with h2|h2 <;> rw [h1,h2] at hdet_α <;> norm_num at hdet_α <;> linarith
  have hβ1 : β = 1:=by
    rcases hd12 with h1|h1 <;> rcases hd13 with h2|h2 <;> rw [h1,h2] at hdet_β <;> norm_num at hdet_β <;> linarith
  have he3_eq : ∀ j : Fin 2,e₃ j= e₁ j+e₂ j:=fun j=>by
    have := hq3_eq j;rw [hα1,hβ1,one_mul,one_mul] at this
    dsimp [e₁,e₂,e₃];exact_mod_cast this
  let c₀ : Fin 2→ ℤ := ![x₀ 0+(r : ℤ)*q₀ 0,x₀ 1+(r : ℤ)*q₀ 1]
  have ⟨_,_,hB1_conv,_,hB1_N2,_⟩:=unimodular_transform hB' e₁ e₂ c₀ hd12
  set φ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
    fun z => ![det2 e₁ e₂ * (e₂ 1*(z 0 - c₀ 0) - e₂ 0*(z 1 - c₀ 1)),
               det2 e₁ e₂ * (-e₁ 1*(z 0 - c₀ 0)+e₁ 0*(z 1 - c₀ 1))]
  have hd_sq : det2 e₁ e₂ * det2 e₁ e₂ = 1:=by rcases hd12 with h|h <;> simp [h]
  have h00 : (![0,0] : Fin 2→ ℤ)∈B'.image φ :=
    Finset.mem_image.2 ⟨c₀,hC_lift q₀ h0,by ext j;rcases fin2_cases j with rfl|rfl <;> simp [φ]⟩
  have h10 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B'.image φ := by
    refine Finset.mem_image.2 ⟨![x₀ 0+(r : ℤ)*q₁ 0,x₀ 1+(r : ℤ)*q₁ 1],hC_lift q₁ h1,?_⟩
    ext j;rcases fin2_cases j with rfl|rfl
    · dsimp [φ,c₀,e₁,det2] at hd_sq ⊢
      have hdiff0 : x₀ 0+(r : ℤ)*q₁ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₁ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₁ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₁ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1];linear_combination (r : ℤ)*hd_sq
    · dsimp [φ,c₀,e₁];ring
  have h01 : (![0,(r : ℤ)] : Fin 2→ ℤ)∈B'.image φ := by
    refine Finset.mem_image.2 ⟨![x₀ 0+(r : ℤ)*q₂ 0,x₀ 1+(r : ℤ)*q₂ 1],hC_lift q₂ h2,?_⟩
    ext j;rcases fin2_cases j with rfl|rfl
    · dsimp [φ,c₀,e₂];ring
    · dsimp [φ,c₀,e₂,det2] at hd_sq ⊢
      have hdiff0 : x₀ 0+(r : ℤ)*q₂ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₂ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₂ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₂ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1];linear_combination (r : ℤ)*hd_sq
  have h11 : (![(r : ℤ),(r : ℤ)] : Fin 2→ ℤ)∈B'.image φ := by
    refine Finset.mem_image.2 ⟨![x₀ 0+(r : ℤ)*q₃ 0,x₀ 1+(r : ℤ)*q₃ 1],hC_lift q₃ h3,?_⟩
    have he30 : q₃ 0 - q₀ 0= e₁ 0+e₂ 0:=he3_eq 0
    have he31 : q₃ 1 - q₀ 1= e₁ 1+e₂ 1:=he3_eq 1
    ext j;rcases fin2_cases j with rfl|rfl
    · dsimp [φ,c₀]
      have hdiff0 : x₀ 0+(r : ℤ)*q₃ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₃ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₃ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₃ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1,he30,he31]
      dsimp [det2] at hd_sq ⊢;linear_combination (r : ℤ)*hd_sq
    · dsimp [φ,c₀]
      have hdiff0 : x₀ 0+(r : ℤ)*q₃ 0 - (x₀ 0+(r : ℤ)*q₀ 0)=(r : ℤ)*(q₃ 0 - q₀ 0):=by ring
      have hdiff1 : x₀ 1+(r : ℤ)*q₃ 1 - (x₀ 1+(r : ℤ)*q₀ 1)=(r : ℤ)*(q₃ 1 - q₀ 1):=by ring
      rw [hdiff0,hdiff1,he30,he31]
      dsimp [det2] at hd_sq ⊢;linear_combination (r : ℤ)*hd_sq
  rw [← hB1_N2 r]
  exact N2_eq_sq_of_unit_square hr hB1_conv h00 h10 h01 h11
lemma pl_fib4 {r s : ℕ} (hr : 0< r) (hs : 0< s) (h2r : s≤2*r)
    {B' : Finset (Fin 2→ ℤ)} (hB' : LatConv2 B')
    (hB'inj : ∀ x∈B',∀ y∈B',(∀ j : Fin 2,(s : ℤ)∣x j - y j)→ x= y)
    {c : Fin 2→ ZMod r} (hF4 : 4≤(B'.filter (fun z=>(fun j=>(z j : ZMod r))= c)).card) :
    N2 r B'= r^2:=by
  let modr : (Fin 2→ ℤ)→(Fin 2→ ZMod r):=fun z j=>(z j : ZMod r)
  set F:=B'.filter (fun z=>modr z= c)
  rcases Finset.card_pos.1 (by omega : 0< F.card) with ⟨x₀,hx₀F⟩
  have hx₀c : modr x₀ = c:=(Finset.mem_filter.1 hx₀F).2
  let u : (Fin 2→ ℤ)→(Fin 2→ ℤ):=fun x j=>(x j - x₀ j)/(r : ℤ)
  have hu_mul : ∀ x∈F,∀ j : Fin 2,(r : ℤ)*u x j= x j - x₀ j:=fun x hx j=>
    Int.mul_ediv_cancel' ((dvd_zmod r (x j) (x₀ j)).2
      (congrFun ((Finset.mem_filter.1 hx).2.trans hx₀c.symm) j))
  set C : Finset (Fin 2→ ℤ):=F.image u
  have hC_card : C.card= F.card:=by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy;ext j
    have h1:=hu_mul x hx j;have h2:=hu_mul y hy j;have h3:=congrFun hxy j;rw [h3] at h1;linarith
  have hC_lift : ∀ w∈C,(![x₀ 0+(r : ℤ)*w 0,x₀ 1+(r : ℤ)*w 1] : Fin 2→ ℤ)∈B':=by
    intro w hw;rcases Finset.mem_image.1 hw with ⟨x,hxF,rfl⟩
    have heq : (![x₀ 0+(r : ℤ)*u x 0,x₀ 1+(r : ℤ)*u x 1] : Fin 2→ ℤ)= x:=by
      ext j;rcases fin2_cases j with rfl|rfl
      · have := hu_mul x hxF 0;simp;linarith
      · have := hu_mul x hxF 1;simp;linarith
    rw [heq];exact (Finset.mem_filter.1 hxF).1
  have hC_conv : LatConv2 C:=by
    intro w hw
    let z : Fin 2→ ℤ := ![x₀ 0+(r : ℤ)*w 0,x₀ 1+(r : ℤ)*w 1]
    have hzB' : z∈B':=by
      apply hB'
      rw [convexHull_eq] at hw ⊢
      rcases hw with ⟨ι,idx,f,p,hf0,hf1,hp,hcm⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hf1] at hcm
      refine ⟨ι,idx,f,fun a => ![(x₀ 0 : ℝ)+(r : ℝ)*p a 0,(x₀ 1 : ℝ)+(r : ℝ)*p a 1],
        hf0,hf1,fun a ha => ?_,?_⟩
      · rcases hp a ha with ⟨u₀,hu₀C,hpa⟩
        refine ⟨![x₀ 0+(r : ℤ)*u₀ 0,x₀ 1+(r : ℤ)*u₀ 1],hC_lift u₀ hu₀C,?_⟩
        dsimp only;rw [← hpa];ext j;rcases fin2_cases j with rfl|rfl <;> simp [castZ2]
      · rw [Finset.centerMass_eq_of_sum_1 _ _ hf1]
        ext j;rw [Finset.sum_apply];rcases fin2_cases j with rfl|rfl
        · have h0:=congrFun hcm 0;rw [Finset.sum_apply] at h0
          simp only [Matrix.cons_val_zero,Pi.smul_apply,smul_eq_mul,castZ2,z,Int.cast_add,
            Int.cast_mul,Int.cast_natCast] at h0 ⊢
          have hs : ∑ a∈idx,f a*((x₀ 0 : ℝ)+(r : ℝ)*p a 0) =
              (∑ a∈idx,f a)*(x₀ 0 : ℝ)+(r : ℝ) * ∑ a∈idx,f a*p a 0:=by
            have hpt : ∀ a∈idx,f a*((x₀ 0 : ℝ)+(r : ℝ)*p a 0) =
                f a*(x₀ 0 : ℝ)+(r : ℝ)*(f a*p a 0):=fun a _=>by ring
            rw [Finset.sum_congr rfl hpt,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
          rw [hs,hf1,one_mul,h0]
        · have h1:=congrFun hcm 1;rw [Finset.sum_apply] at h1
          simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Pi.smul_apply,smul_eq_mul,castZ2,z,
            Int.cast_add,Int.cast_mul,Int.cast_natCast] at h1 ⊢
          have hs : ∑ a∈idx,f a*((x₀ 1 : ℝ)+(r : ℝ)*p a 1) =
              (∑ a∈idx,f a)*(x₀ 1 : ℝ)+(r : ℝ) * ∑ a∈idx,f a*p a 1:=by
            have hpt : ∀ a∈idx,f a*((x₀ 1 : ℝ)+(r : ℝ)*p a 1) =
                f a*(x₀ 1 : ℝ)+(r : ℝ)*(f a*p a 1):=fun a _=>by ring
            rw [Finset.sum_congr rfl hpt,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
          rw [hs,hf1,one_mul,h1]
    have hzF : z∈F:=Finset.mem_filter.2 ⟨hzB',by
      ext j;rcases fin2_cases j with rfl|rfl <;> simp [modr,z,← congrFun hx₀c _]⟩
    refine Finset.mem_image.2 ⟨z,hzF,?_⟩
    have hr0 : (r : ℤ)≠0:=by exact_mod_cast (ne_of_gt hr)
    ext j;rcases fin2_cases j with rfl|rfl <;> simp [u,z,Int.mul_ediv_cancel_left _ hr0]
  let mod2 : (Fin 2→ ℤ)→(Fin 2→ ZMod 2):=fun z j=>(z j : ZMod 2)
  have hC_inj2 : ∀ a∈C,∀ b∈C,mod2 a= mod2 b→ a= b:=by
    intro a ha b hb hab
    by_contra hne
    let d : Fin 2→ ℤ:=fun j=>(b j - a j)/2
    have hd_mul : ∀ j : Fin 2,2*d j= b j - a j:=fun j=>
      Int.mul_ediv_cancel' ((dvd_zmod 2 (b j) (a j)).2 (congrFun hab.symm j))
    let pa : Fin 2→ ℤ := ![x₀ 0+(r : ℤ)*a 0,x₀ 1+(r : ℤ)*a 1]
    let pb : Fin 2→ ℤ := ![x₀ 0+(r : ℤ)*b 0,x₀ 1+(r : ℤ)*b 1]
    let ps : Fin 2→ ℤ := ![pa 0+(s : ℤ)*d 0,pa 1+(s : ℤ)*d 1]
    have hpsB' : ps∈B':=by
      have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
      apply hB'.mem_segment (hC_lift a ha) (hC_lift b hb) (t:=(s : ℝ)/(2*(r : ℝ)))
        (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast h2r))
      intro j;rcases fin2_cases j with rfl|rfl
      · have h0:=hd_mul 0
        have h0R : 2*(d 0 : ℝ)=(b 0 : ℝ) - (a 0 : ℝ):=by exact_mod_cast h0
        simp only [ps,pa,pb,Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast]
        field_simp [ne_of_gt hrR];linear_combination (s : ℝ)*(r : ℝ)*h0R
      · have h1:=hd_mul 1
        have h1R : 2*(d 1 : ℝ)=(b 1 : ℝ) - (a 1 : ℝ):=by exact_mod_cast h1
        simp only [ps,pa,pb,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast]
        field_simp [ne_of_gt hrR];linear_combination (s : ℝ)*(r : ℝ)*h1R
    have heq:=hB'inj pa (hC_lift a ha) ps hpsB' fun j=>by
      rcases fin2_cases j with rfl|rfl
      · exact ⟨-d 0,by simp [ps,pa]⟩
      · exact ⟨-d 1,by simp [ps,pa]⟩
    apply hne;ext j
    have hj:=congrFun heq j
    have hd_j:=hd_mul j
    have hs0 : (s : ℤ)≠0:=by exact_mod_cast (ne_of_gt hs)
    rcases fin2_cases j with rfl|rfl
    · simp only [ps,pa,Matrix.cons_val_zero,left_eq_add,mul_eq_zero] at hj
      rcases hj with h|h;exact absurd h hs0;linarith
    · simp only [ps,pa,Matrix.cons_val_one,Matrix.cons_val_zero,left_eq_add,mul_eq_zero] at hj
      rcases hj with h|h;exact absurd h hs0;linarith
  have hC_card4 : C.card=4:=by
    have hle : C.card≤4:=by
      calc C.card=(C.image mod2).card:=(Finset.card_image_of_injOn (fun a ha b hb=>hC_inj2 a ha b hb)).symm
        _≤ Fintype.card (Fin 2→ ZMod 2):=Finset.card_le_univ _
        _=4:=by simp [ZMod.card]
    omega
  have hmod2_surj : ∀ v : Fin 2→ ZMod 2,∃ p∈C,mod2 p= v:=by
    have heq : C.image mod2= Finset.univ:=Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn (fun a ha b hb=>hC_inj2 a ha b hb),hC_card4];simp [ZMod.card])
    intro v
    have hv : v∈C.image mod2:=by rw [heq];exact Finset.mem_univ v
    exact Finset.mem_image.1 hv
  have hdet_odd : ∀ q₀∈C,∀ q₁∈C,∀ q₂∈C,q₀≠q₁ → q₀≠q₂ → q₁≠q₂ →
      Odd (det2 (fun j=>q₁ j - q₀ j) (fun j=>q₂ j - q₀ j)):=by
    intro q₀ h0 q₁ h1 q₂ h2 h01 h02 h12
    have hne1 : mod2 q₁ - mod2 q₀≠0:=fun h=>h01 (hC_inj2 q₁ h1 q₀ h0 (sub_eq_zero.1 h)).symm
    have hne2 : mod2 q₂ - mod2 q₀≠0:=fun h=>h02 (hC_inj2 q₂ h2 q₀ h0 (sub_eq_zero.1 h)).symm
    have hne12 : mod2 q₁ - mod2 q₀≠mod2 q₂ - mod2 q₀ := fun h=>h12 (hC_inj2 q₁ h1 q₂ h2 (sub_left_inj.1 h))
    have hmod2_det : ((det2 (fun j=>q₁ j - q₀ j) (fun j=>q₂ j - q₀ j) : ℤ) : ZMod 2)=1:=by
      have hz : ∀ a b : Fin 2→ ZMod 2,a≠0→ b≠0→ a≠b→ a 0*b 1 - a 1*b 0=1:=by decide
      have := hz (mod2 q₁ - mod2 q₀) (mod2 q₂ - mod2 q₀) hne1 hne2 hne12
      simpa [det2,mod2,Pi.sub_apply] using this
    have hndvd : ¬ (2 : ℤ)∣det2 (fun j=>q₁ j - q₀ j) (fun j=>q₂ j - q₀ j):=by
      intro hd
      have h0':=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hd
      rw [hmod2_det] at h0';exact one_ne_zero h0'
    rw [Int.odd_iff];omega
  rcases hmod2_surj ![0,0] with ⟨p₀,hp0,hm0⟩
  rcases hmod2_surj ![1,0] with ⟨p₁,hp1,hm1⟩
  rcases hmod2_surj ![0,1] with ⟨p₂,hp2,hm2⟩
  rcases hmod2_surj ![1,1] with ⟨p₃,hp3,hm3⟩
  have h01 : p₀≠p₁ := fun h=>by rw [h,hm1] at hm0;exact absurd hm0 (by decide)
  have h02 : p₀≠p₂ := fun h=>by rw [h,hm2] at hm0;exact absurd hm0 (by decide)
  have h03 : p₀≠p₃ := fun h=>by rw [h,hm3] at hm0;exact absurd hm0 (by decide)
  have h12 : p₁≠p₂ := fun h=>by rw [h,hm2] at hm1;exact absurd hm1 (by decide)
  have h13 : p₁≠p₃ := fun h=>by rw [h,hm3] at hm1;exact absurd hm1 (by decide)
  have h23 : p₂≠p₃ := fun h=>by rw [h,hm3] at hm2;exact absurd hm2 (by decide)
  let e₁ : Fin 2→ ℤ:=fun j=>p₁ j - p₀ j
  let e₂ : Fin 2→ ℤ:=fun j=>p₂ j - p₀ j
  let e₃ : Fin 2→ ℤ:=fun j=>p₃ j - p₀ j
  have hD12_ne : (det2 e₁ e₂ : ℝ)≠0:=by
    intro h;have h0' : det2 e₁ e₂ = 0:=by exact_mod_cast h
    rcases hdet_odd p₀ hp0 p₁ hp1 p₂ hp2 h01 h02 h12 with ⟨k,hk⟩;rw [h0'] at hk;omega
  let α : ℝ:=(det2 e₃ e₂ : ℝ)/(det2 e₁ e₂ : ℝ)
  let β : ℝ:=(det2 e₁ e₃ : ℝ)/(det2 e₁ e₂ : ℝ)
  have hp3_repr : ∀ j : Fin 2,(p₃ j - p₀ j : ℝ) = α * (p₁ j - p₀ j : ℝ) + β * (p₂ j - p₀ j : ℝ):=by
    have hD_eq : (det2 e₁ e₂ : ℝ)=(p₁ 0 - p₀ 0 : ℝ)*(p₂ 1 - p₀ 1 : ℝ) - (p₁ 1 - p₀ 1 : ℝ)*(p₂ 0 - p₀ 0 : ℝ):=by
      dsimp [det2,e₁,e₂];push_cast;rfl
    intro j;rcases fin2_cases j with rfl|rfl <;>
      (dsimp only [α,β];field_simp [hD12_ne];rw [hD_eq];dsimp [det2,e₁,e₂,e₃];push_cast;ring)
  have hα_ne0 : α≠0:=by
    intro h
    have h0 : det2 e₃ e₂ = 0:=by
      have : (det2 e₃ e₂ : ℝ)=0:=(div_eq_zero_iff.1 h).resolve_right hD12_ne
      exact_mod_cast this
    rcases hdet_odd p₀ hp0 p₃ hp3 p₂ hp2 h03 h02 h23.symm with ⟨k,hk⟩;rw [h0] at hk;omega
  have hβ_ne0 : β≠0:=by
    intro h
    have h0 : det2 e₁ e₃ = 0:=by
      have : (det2 e₁ e₃ : ℝ)=0:=(div_eq_zero_iff.1 h).resolve_right hD12_ne
      exact_mod_cast this
    rcases hdet_odd p₀ hp0 p₁ hp1 p₃ hp3 h01 h03 h13 with ⟨k,hk⟩;rw [h0] at hk;omega
  have hαβ_ne1 : α + β≠1:=by
    intro h
    have hsum_det : det2 e₃ e₂ + det2 e₁ e₃ = det2 e₁ e₂ := by
      have hR : (det2 e₃ e₂ : ℝ)+(det2 e₁ e₃ : ℝ)=(det2 e₁ e₂ : ℝ):=by
        dsimp [α,β] at h;field_simp [hD12_ne] at h;linarith
      exact_mod_cast hR
    have hdet123 : det2 (fun j=>p₂ j - p₁ j) (fun j=>p₃ j - p₁ j)= det2 e₁ e₂ - det2 e₃ e₂ - det2 e₁ e₃ := by
      dsimp [det2,e₁,e₂,e₃];ring
    have h0 : det2 (fun j=>p₂ j - p₁ j) (fun j=>p₃ j - p₁ j)=0:=by omega
    rcases hdet_odd p₁ hp1 p₂ hp2 p₃ hp3 h12 h13 h23 with ⟨k,hk⟩;rw [h0] at hk;omega
  rcases lt_or_gt_of_ne hα_ne0 with hαn|hαp <;> rcases lt_or_gt_of_ne hβ_ne0 with hβn|hβp
  · set S:=1 - α - β
    have hS : 0< S:=by dsimp [S];linarith
    have hSne : S≠0:=ne_of_gt hS
    exact fiber4_case_interior hr hB' hC_conv hC_card4 hC_lift hdet_odd p₀ hp0 p₁ hp1 p₂ hp2 p₃ hp3 h01 h02 h03 h12 h13 h23
      ⟨-α / S,-β / S,1/S,div_pos (by linarith) hS,div_pos (by linarith) hS,div_pos one_pos hS,
        by field_simp [hSne];dsimp [S];ring,fun j=>by
          have := hp3_repr j;field_simp [hSne];dsimp [S];linarith⟩
  · rcases lt_or_gt_of_ne hαβ_ne1 with hlt1|hgt1
    · exact fiber4_case_convex hr hB' hC_conv hC_card4 hC_lift hdet_odd p₀ hp0 p₁ hp1 p₃ hp3 p₂ hp2 h01 h03 h02 h13 h12 h23.symm
        ⟨(-α) / β,1 / β,div_pos (by linarith) hβp,div_pos one_pos hβp,
          by rw [← add_div,lt_div_iff₀ hβp];linarith,fun j=>by
            have := hp3_repr j;field_simp [ne_of_gt hβp];linarith⟩
    · exact fiber4_case_interior hr hB' hC_conv hC_card4 hC_lift hdet_odd p₂ hp2 p₀ hp0 p₁ hp1 p₃ hp3 h02.symm h12.symm h23 h01 h03 h13
        ⟨(α + β - 1) / β,(-α) / β,1 / β,div_pos (by linarith) hβp,div_pos (by linarith) hβp,
          div_pos one_pos hβp,by field_simp [ne_of_gt hβp];ring,fun j=>by
            have := hp3_repr j;field_simp [ne_of_gt hβp];linarith⟩
  · rcases lt_or_gt_of_ne hαβ_ne1 with hlt1|hgt1
    · exact fiber4_case_convex hr hB' hC_conv hC_card4 hC_lift hdet_odd p₀ hp0 p₂ hp2 p₃ hp3 p₁ hp1 h02 h03 h01 h23 h12.symm h13.symm
        ⟨(-β) / α,1 / α,div_pos (by linarith) hαp,div_pos one_pos hαp,
          by rw [← add_div,lt_div_iff₀ hαp];linarith,fun j=>by
            have := hp3_repr j;field_simp [ne_of_gt hαp];linarith⟩
    · exact fiber4_case_interior hr hB' hC_conv hC_card4 hC_lift hdet_odd p₁ hp1 p₀ hp0 p₂ hp2 p₃ hp3 h01.symm h12 h13 h02 h03 h23
        ⟨(α + β - 1) / α,(-β) / α,1 / α,div_pos (by linarith) hαp,div_pos (by linarith) hαp,
          div_pos one_pos hαp,by field_simp [ne_of_gt hαp];ring,fun j=>by
            have := hp3_repr j;field_simp [ne_of_gt hαp];linarith⟩
  · rcases lt_or_gt_of_ne hαβ_ne1 with hlt1|hgt1
    · exact fiber4_case_interior hr hB' hC_conv hC_card4 hC_lift hdet_odd p₃ hp3 p₀ hp0 p₁ hp1 p₂ hp2 h03.symm h13.symm h23.symm h01 h02 h12
        ⟨1 - α - β,α,β,by linarith,hαp,hβp,by ring,fun j=>by
          have := hp3_repr j;linarith⟩
    · exact fiber4_case_convex hr hB' hC_conv hC_card4 hC_lift hdet_odd p₀ hp0 p₁ hp1 p₂ hp2 p₃ hp3 h01 h02 h03 h12 h13 h23 ⟨α,β,hαp,hβp,hgt1,hp3_repr⟩
lemma pl_le3 {r s : ℕ} (hr : 0< r) (hrs : r≤ s) (h2r : s≤2*r)
    {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B) :
    r^2*N2 s B≤ max (3*r^2) (s^2)*N2 r B:=by
  have hs : 0< s:=lt_of_lt_of_le hr hrs
  rcases planar_peeling hs B.card B rfl hB with ⟨B',hB'sub,hB'conv,hB'inj,hB'card⟩
  have hN2_le : N2 r B'≤ N2 r B:=N2_mono hB'sub
  suffices h : r^2*B'.card≤ max (3*r^2) (s^2)*N2 r B' by
    rw [← hB'card];exact le_trans h (Nat.mul_le_mul_left _ hN2_le)
  let modr : (Fin 2→ ℤ)→(Fin 2→ ZMod r):=fun z j=>(z j : ZMod r)
  by_cases hall : ∀ c∈B'.image modr,(B'.filter (fun z=>modr z= c)).card≤3
  · have h3 : B'.card≤3*N2 r B':=by
      change B'.card≤3*(B'.image modr).card
      rw [Finset.card_eq_sum_card_image modr B']
      calc ∑ c∈B'.image modr,(B'.filter (fun z=>modr z= c)).card
          ≤ ∑ _c∈B'.image modr,3:=Finset.sum_le_sum fun c hc=>hall c hc
        _=(B'.image modr).card*3:=by simp [Finset.sum_const]
        _=3*(B'.image modr).card:=Nat.mul_comm _ _
    calc r^2*B'.card≤ r^2*(3*N2 r B'):=Nat.mul_le_mul_left _ h3
      _=(3*r^2)*N2 r B':=by ring
      _≤ max (3*r^2) (s^2)*N2 r B':=Nat.mul_le_mul_right _ (le_max_left _ _)
  · push Not at hall
    rcases hall with ⟨c,_,hc4⟩
    have hfull : N2 r B'= r^2:=pl_fib4 hr hs h2r hB'conv hB'inj hc4
    have hB'_le : B'.card≤ s^2:=by
      have hcard_eq : B'.card= N2 s B':=by
        dsimp [N2];symm;apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        exact hB'inj x hx y hy fun j=>(dvd_zmod s (x j) (y j)).2 (congrFun hxy j)
      rw [hcard_eq];exact N2_le_sq hs B'
    rw [hfull]
    calc r^2*B'.card≤ r^2*s^2:=Nat.mul_le_mul_left _ hB'_le
      _= s^2*r^2:=Nat.mul_comm _ _
      _≤ max (3*r^2) (s^2)*r^2:=Nat.mul_le_mul_right _ (le_max_right _ _)
lemma pl_34 {r s : ℕ} (hr : 0< r) (h3r : 3*r< s) (h4r : s<4*r)
    {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B) :
    r^2*N2 s B≤ max (12*r^2) (s^2)*N2 r B:=by
  have h1:=pl_le3 (r:=2*r) (s:=s) (by omega) (by omega) (by omega) hB
  have h2:=N2_dvd_le hr (by omega : 0<2*r) ⟨2,mul_comm 2 r⟩ B
  rw [Nat.mul_div_cancel 2 hr] at h2
  have h3 : (2*r)^2*N2 s B≤ max (3*(2*r)^2) (s^2)*(2^2*N2 r B):=
    le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hmax : max (3*(2*r)^2) (s^2)= max (12*r^2) (s^2):=by
    congr 1;ring
  rw [hmax] at h3
  have h4 : 4*(r^2*N2 s B)≤4*(max (12*r^2) (s^2)*N2 r B):=by linarith
  omega
def nDet (r : ℕ) : ℕ:=
  r + ∑ j∈Finset.Ico 1 r,min (r - 1) (2*j - 1)
lemma N2_nDet {r : ℕ} (hr : 0< r) {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    (h00 : (![0,0] : Fin 2→ ℤ)∈B) (hr0 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B)
    {x₁ h₁ x₂ h₂ : ℤ} (hp1 : (![x₁,h₁] : Fin 2→ ℤ)∈B) (hp2 : (![x₂,h₂] : Fin 2→ ℤ)∈B)
    (hspan : 2*r≤(h₂ - h₁).natAbs) :
    nDet r≤ N2 r B:=by
  have : NeZero r:=⟨Nat.ne_of_gt hr⟩
  suffices hord : ∀ (a₁ b₁ a₂ b₂ : ℤ),
      (![a₁,b₁] : Fin 2→ ℤ)∈B→(![a₂,b₂] : Fin 2→ ℤ)∈B→(2*r : ℤ)≤ b₂ - b₁ →
      nDet r≤ N2 r B by
    by_cases hle : h₁ ≤ h₂
    · exact hord x₁ h₁ x₂ h₂ hp1 hp2 (by omega)
    · exact hord x₂ h₂ x₁ h₁ hp2 hp1 (by omega)
  intro a₁ b₁ a₂ b₂ hq1 hq2 hdiff
  let A : ℕ:=(-b₁).toNat
  let H : ℕ:=b₂.toNat
  have hAH : 2*r≤ A+H:=by dsimp [A,H];omega
  let modr : (Fin 2→ ℤ)→(Fin 2→ ZMod r):=fun z j=>(z j : ZMod r)
  let rowCard : ℕ→ ℕ:=fun m=>((B.image modr).filter (fun g=>g 1=(m : ZMod r))).card
  have htri_pos : ∀ (x : ℤ) (yTop y k : ℕ),0< yTop→1≤ k→ k< r →
      (![x,(yTop : ℤ)] : Fin 2→ ℤ)∈B→ r*y≤(r - k)*yTop →
      k≤ rowCard y:=by
    intro x yTop y k hyTop hk1 hkr hpt hry
    have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
    have hyR : (0 : ℝ)<(yTop : ℝ):=by exact_mod_cast hyTop
    let x0 : ℤ := ⌈((y : ℝ)*(x : ℝ))/(yTop : ℝ)⌉
    have hpts : ∀ i : Fin k,(![x0+(i.val : ℤ),(y : ℤ)] : Fin 2→ ℤ)∈B:=by
      intro i
      let w2 : ℝ:=(y : ℝ)/(yTop : ℝ)
      let w1 : ℝ:=((x0 : ℝ)+(i.val : ℝ) - (y : ℝ)*(x : ℝ)/(yTop : ℝ))/(r : ℝ)
      have hw2_0 : 0≤ w2:=by positivity
      have hw1_0 : 0≤ w1:=by
        apply div_nonneg _ hrR.le
        have hx0:=Int.le_ceil (((y : ℝ)*(x : ℝ))/(yTop : ℝ))
        have hi0 : (0 : ℝ)≤(i.val : ℝ):=Nat.cast_nonneg _
        linarith
      have hw0_0 : 0≤1 - w1 - w2:=by
        have hx0:=Int.ceil_lt_add_one (((y : ℝ)*(x : ℝ))/(yTop : ℝ))
        have hi_le : (i.val : ℝ)+1≤(k : ℝ):=by exact_mod_cast i.isLt
        have hryR : (r : ℝ)*(y : ℝ)≤((r : ℝ) - (k : ℝ))*(yTop : ℝ):=by
          have := Nat.cast_le (α := ℝ).2 hry
          rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (le_of_lt hkr)] at this
        have hw1_le : w1≤(k : ℝ)/(r : ℝ):=by
          dsimp [w1];rw [div_le_div_iff_of_pos_right hrR];linarith
        have hw2_le : w2≤1 - (k : ℝ)/(r : ℝ):=by
          dsimp [w2];rw [le_sub_iff_add_le,div_add_div _ _ (ne_of_gt hyR) (ne_of_gt hrR),
            div_le_one (mul_pos hyR hrR)]
          linarith
        linarith
      apply hB.mem_of_convex3 h00 hr0 hpt hw0_0 hw1_0 hw2_0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
        dsimp [w1,w2];field_simp [ne_of_gt hrR,ne_of_gt hyR];ring
      · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
        dsimp [w2];field_simp [ne_of_gt hyR]
    let img:=(Finset.univ : Finset (Fin k)).image (fun i=>modr ![x0+(i.val : ℤ),(y : ℤ)])
    have hinj : Function.Injective (fun i : Fin k=>modr ![x0+(i.val : ℤ),(y : ℤ)]):=by
      intro i₁ i₂ heq
      have h0:=congrFun heq 0
      simp only [modr,Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,add_right_inj] at h0
      have hdvd : (r : ℤ)∣(i₁.val : ℤ) - (i₂.val : ℤ):=
        (dvd_zmod r _ _).2 (by simpa using h0)
      rcases hdvd with ⟨q,hq⟩
      have h1:=i₁.isLt;have h2:=i₂.isLt
      have hq0 : q=0:=by nlinarith
      rw [hq0,mul_zero] at hq
      ext;omega
    have hsub : img⊆(B.image modr).filter (fun g=>g 1=(y : ZMod r)):=by
      intro g hg
      rcases Finset.mem_image.1 hg with ⟨i,_,rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (hpts i),by simp [modr]⟩
    calc k= img.card:=by rw [Finset.card_image_of_injective _ hinj];simp
      _≤ rowCard y:=Finset.card_le_card hsub
  have htri_neg : ∀ (x : ℤ) (yBot y k : ℕ),0< yBot→1≤ y→ y< r→1≤ k→ k< r →
      (![x,-(yBot : ℤ)] : Fin 2→ ℤ)∈B→ r*y≤(r - k)*yBot →
      k≤ rowCard (r - y):=by
    intro x yBot y k hyBot hy1 hyr hk1 hkr hpt hry
    have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
    have hyR : (0 : ℝ)<(yBot : ℝ):=by exact_mod_cast hyBot
    let x0 : ℤ := ⌈((y : ℝ)*(x : ℝ))/(yBot : ℝ)⌉
    have hpts : ∀ i : Fin k,(![x0+(i.val : ℤ),-(y : ℤ)] : Fin 2→ ℤ)∈B:=by
      intro i
      let w2 : ℝ:=(y : ℝ)/(yBot : ℝ)
      let w1 : ℝ:=((x0 : ℝ)+(i.val : ℝ) - (y : ℝ)*(x : ℝ)/(yBot : ℝ))/(r : ℝ)
      have hw2_0 : 0≤ w2:=by positivity
      have hw1_0 : 0≤ w1:=by
        apply div_nonneg _ hrR.le
        have hx0:=Int.le_ceil (((y : ℝ)*(x : ℝ))/(yBot : ℝ))
        have hi0 : (0 : ℝ)≤(i.val : ℝ):=Nat.cast_nonneg _
        linarith
      have hw0_0 : 0≤1 - w1 - w2:=by
        have hx0:=Int.ceil_lt_add_one (((y : ℝ)*(x : ℝ))/(yBot : ℝ))
        have hi_le : (i.val : ℝ)+1≤(k : ℝ):=by exact_mod_cast i.isLt
        have hryR : (r : ℝ)*(y : ℝ)≤((r : ℝ) - (k : ℝ))*(yBot : ℝ):=by
          have := Nat.cast_le (α := ℝ).2 hry
          rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (le_of_lt hkr)] at this
        have hw1_le : w1≤(k : ℝ)/(r : ℝ):=by
          dsimp [w1];rw [div_le_div_iff_of_pos_right hrR];linarith
        have hw2_le : w2≤1 - (k : ℝ)/(r : ℝ):=by
          dsimp [w2];rw [le_sub_iff_add_le,div_add_div _ _ (ne_of_gt hyR) (ne_of_gt hrR),
            div_le_one (mul_pos hyR hrR)]
          linarith
        linarith
      apply hB.mem_of_convex3 h00 hr0 hpt hw0_0 hw1_0 hw2_0 (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
        dsimp [w1,w2];field_simp [ne_of_gt hrR,ne_of_gt hyR];ring
      · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_neg,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
        dsimp [w2];field_simp [ne_of_gt hyR]
    let img:=(Finset.univ : Finset (Fin k)).image (fun i=>modr ![x0+(i.val : ℤ),-(y : ℤ)])
    have hinj : Function.Injective (fun i : Fin k=>modr ![x0+(i.val : ℤ),-(y : ℤ)]):=by
      intro i₁ i₂ heq
      have h0:=congrFun heq 0
      simp only [modr,Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,add_right_inj] at h0
      have hdvd : (r : ℤ)∣(i₁.val : ℤ) - (i₂.val : ℤ):=
        (dvd_zmod r _ _).2 (by simpa using h0)
      rcases hdvd with ⟨q,hq⟩
      have h1:=i₁.isLt;have h2:=i₂.isLt
      have hq0 : q=0:=by nlinarith
      rw [hq0,mul_zero] at hq
      ext;omega
    have hsub : img⊆(B.image modr).filter (fun g=>g 1=((r - y : ℕ) : ZMod r)):=by
      intro g hg
      rcases Finset.mem_image.1 hg with ⟨i,_,rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (hpts i),?_⟩
      simp only [modr,Matrix.cons_val_one,Matrix.cons_val_zero]
      have hcast : ((r - y : ℕ) : ZMod r)=(((r - y : ℕ) : ℤ) : ZMod r):=by simp
      rw [hcast,← dvd_zmod r]
      refine ⟨-1,?_⟩;omega
    calc k= img.card:=by rw [Finset.card_image_of_injective _ hinj];simp
      _≤ rowCard (r - y):=Finset.card_le_card hsub
  have hrow0 : r≤ rowCard 0:=by
    have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
    let img:=(Finset.univ : Finset (Fin r)).image (fun i=>modr ![(i.val : ℤ),0])
    have hinj : Function.Injective (fun i : Fin r=>modr ![(i.val : ℤ),0]):=by
      intro i₁ i₂ heq
      have h0:=congrFun heq 0
      simp only [modr,Matrix.cons_val_zero,Int.cast_natCast] at h0
      have hdvd : (r : ℤ)∣(i₁.val : ℤ) - (i₂.val : ℤ):=
        (dvd_zmod r _ _).2 (by simpa using h0)
      rcases hdvd with ⟨q,hq⟩
      have h1:=i₁.isLt;have h2:=i₂.isLt
      have hq0 : q=0:=by nlinarith
      rw [hq0,mul_zero] at hq
      ext;omega
    have hsub : img⊆(B.image modr).filter (fun g=>g 1=(0 : ZMod r)):=by
      intro g hg
      rcases Finset.mem_image.1 hg with ⟨i,_,rfl⟩
      have hiB : (![(i.val : ℤ),0] : Fin 2→ ℤ)∈B:=by
        apply hB.mem_segment h00 hr0 (t:=(i.val : ℝ)/(r : ℝ)) (by positivity)
          ((div_le_one hrR).2 (by exact_mod_cast le_of_lt i.isLt))
        intro j;rcases fin2_cases j with rfl|rfl
        · simp only [Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
          field_simp [ne_of_gt hrR]
        · simp
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hiB,by simp [modr]⟩
    calc r= img.card:=by rw [Finset.card_image_of_injective _ hinj];simp
      _≤ rowCard 0:=by simpa [rowCard] using Finset.card_le_card hsub
  have hpart : N2 r B= rowCard 0 + ∑ m∈Finset.Ico 1 r,rowCard m:=by
    dsimp [N2]
    have h1:=Finset.card_eq_sum_card_fiberwise (f:=fun g : Fin 2→ ZMod r=>g 1)
      (s:=B.image modr) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
    rw [h1]
    have hbij : ∑ y : ZMod r,((B.image modr).filter (fun g=>g 1= y)).card =
        ∑ m∈Finset.range r,rowCard m:=by
      symm
      refine Finset.sum_bij (fun m _=>(m : ZMod r)) (fun _ _=>Finset.mem_univ _) ?_ ?_ (fun _ _=>rfl)
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have h:=congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at h
      · intro y _
        exact ⟨y.val,Finset.mem_range.2 (ZMod.val_lt y),ZMod.natCast_zmod_val y⟩
    rw [hbij]
    have hsplit : Finset.range r= insert 0 (Finset.Ico 1 r):=by
      ext m;simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico];omega
    rw [hsplit,Finset.sum_insert (by simp)]
  have hlayer : ∑ j∈Finset.Ico 1 r,min (r - 1) (2*j - 1) ≤ ∑ m∈Finset.Ico 1 r,rowCard m:=by
    have hpt_le : ∀ m∈Finset.Ico 1 r,
        ∑ k∈Finset.Ico 1 r,(if k≤ rowCard m then 1 else 0)≤ rowCard m:=by
      intro m _
      have h1 : ∑ k∈Finset.Ico 1 r,(if k≤ rowCard m then 1 else 0) =
          ((Finset.Ico 1 r).filter (fun k=>k≤ rowCard m)).card:=by
        rw [Finset.card_filter]
      rw [h1]
      have hsub : (Finset.Ico 1 r).filter (fun k=>k≤ rowCard m)⊆Finset.Ico 1 (rowCard m+1):=by
        intro k hk;simp only [Finset.mem_filter,Finset.mem_Ico] at hk ⊢;omega
      calc ((Finset.Ico 1 r).filter (fun k=>k≤ rowCard m)).card
          ≤ (Finset.Ico 1 (rowCard m+1)).card:=Finset.card_le_card hsub
        _= rowCard m:=by simp
    have hswap : ∑ k∈Finset.Ico 1 r,((Finset.Ico 1 r).filter (fun m=>k≤ rowCard m)).card ≤
        ∑ m∈Finset.Ico 1 r,rowCard m:=by
      calc ∑ k∈Finset.Ico 1 r,((Finset.Ico 1 r).filter (fun m=>k≤ rowCard m)).card
          = ∑ k∈Finset.Ico 1 r,∑ m∈Finset.Ico 1 r,(if k≤ rowCard m then 1 else 0):=by
            refine Finset.sum_congr rfl fun k _=>by rw [Finset.card_filter]
        _ = ∑ m∈Finset.Ico 1 r,∑ k∈Finset.Ico 1 r,(if k≤ rowCard m then 1 else 0):=
            Finset.sum_comm
        _ ≤ ∑ m∈Finset.Ico 1 r,rowCard m:=Finset.sum_le_sum hpt_le
    have hreidx : ∑ j∈Finset.Ico 1 r,min (r - 1) (2*j - 1) =
        ∑ k∈Finset.Ico 1 r,min (r - 1) (2*(r - k) - 1):=by
      refine Finset.sum_bij (fun j _=>r - j) ?_ ?_ ?_ ?_
      · intro j hj;rw [Finset.mem_Ico] at hj ⊢;omega
      · intro a ha b hb hab;rw [Finset.mem_Ico] at ha hb;omega
      · intro k hk;rw [Finset.mem_Ico] at hk;exact ⟨r - k,Finset.mem_Ico.2 ⟨by omega,by omega⟩,by omega⟩
      · intro j hj;rw [Finset.mem_Ico] at hj;congr 2;omega
    rw [hreidx]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) hswap
    rw [Finset.mem_Ico] at hk
    let j:=r - k
    set a:=j*H/r
    set b:=j*A/r
    have hab_ge : 2*j - 1≤ a+b:=by
      have ha_lt : j*H< r*(a+1):=Nat.lt_mul_div_succ (j*H) hr
      have hb_lt : j*A< r*(b+1):=Nat.lt_mul_div_succ (j*A) hr
      have hmul : 2*r*j≤ j*H+j*A:=by
        calc 2*r*j= j*(2*r):=by ring
          _≤ j*(A+H):=Nat.mul_le_mul_left j hAH
          _= j*H+j*A:=by ring
      have hlt : 2*r*j< r*(a+b+2):=by linarith
      have hlt2 : 2*j< a+b+2:=by nlinarith
      omega
    let S_k:=(Finset.Ico 1 r).filter (fun m=>m≤ a∨r - m≤ b)
    have hSk_sub : S_k⊆(Finset.Ico 1 r).filter (fun m=>k≤ rowCard m):=by
      intro m hm
      rcases Finset.mem_filter.1 hm with ⟨hmI,hord⟩
      rw [Finset.mem_Ico] at hmI
      rcases hmI with ⟨hm1,hmr⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hm1,hmr⟩,?_⟩
      rcases hord with hma|hmb
      · have ha_pos : 0< a:=by omega
        have hH_pos : 0< H:=by
          by_contra h0;have : H=0:=by omega
          simp [a,this] at ha_pos
        have hb2_eq : b₂ = (H : ℤ):=by dsimp [H];omega
        have hrm : r*m≤(r - k)*H:=by
          calc r*m≤ r*a:=Nat.mul_le_mul_left r hma
            _≤ j*H:=Nat.mul_div_le (j*H) r
        exact htri_pos a₂ H m k hH_pos hk.1 hk.2 (by rwa [← hb2_eq]) hrm
      · have hb_pos : 0< b:=by omega
        have hA_pos : 0< A:=by
          by_contra h0;have : A=0:=by omega
          simp [b,this] at hb_pos
        have hb1_eq : b₁ = -(A : ℤ):=by dsimp [A];omega
        have hrm : r*(r - m)≤(r - k)*A:=by
          calc r*(r - m)≤ r*b:=Nat.mul_le_mul_left r hmb
            _≤ j*A:=Nat.mul_div_le (j*A) r
        have hrow:=htri_neg a₁ A (r - m) k hA_pos (by omega) (by omega) hk.1 hk.2 (by rwa [← hb1_eq]) hrm
        rwa [show r - (r - m)= m by omega] at hrow
    have hSk_card : min (r - 1) (a+b)≤ S_k.card:=by
      by_cases hfull : r - 1≤ a+b
      · rw [min_eq_left hfull]
        have heq : S_k= Finset.Ico 1 r:=by
          ext m;simp only [S_k,Finset.mem_filter,Finset.mem_Ico,and_iff_left_iff_imp];omega
        rw [heq];simp
      · have hab_lt : a+b< r - 1:=by omega
        have ha_lt : a< r - 1:=lt_of_le_of_lt (Nat.le_add_right a b) hab_lt
        have hb_lt : b< r - 1:=lt_of_le_of_lt (Nat.le_add_left b a) hab_lt
        rw [min_eq_right (by omega : a+b≤ r - 1)]
        let L:=Finset.Ico 1 (a+1)
        let R:=Finset.Ico (r - b) r
        have hLsub : L⊆S_k:=fun m hm=>by
          rw [Finset.mem_Ico] at hm
          rcases hm with ⟨hm1,hm2⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hm1,by omega⟩,Or.inl (by omega)⟩
        have hRsub : R⊆S_k:=fun m hm=>by
          rw [Finset.mem_Ico] at hm
          rcases hm with ⟨hm1,hm2⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega,hm2⟩,Or.inr (by omega)⟩
        have hdisj : Disjoint L R:=by
          rw [Finset.disjoint_left];intro m hmL hmR
          rw [Finset.mem_Ico] at hmL hmR;omega
        calc a+b=(a+1 - 1)+(r - (r - b)):=by
              rw [Nat.add_sub_cancel,Nat.sub_sub_self (le_trans (le_of_lt hb_lt) (Nat.sub_le r 1))]
          _= L.card+R.card:=by simp only [L,R,Nat.card_Ico]
          _=(L∪R).card:=(Finset.card_union_of_disjoint hdisj).symm
          _≤ S_k.card:=Finset.card_le_card (Finset.union_subset hLsub hRsub)
    calc min (r - 1) (2*(r - k) - 1)≤ min (r - 1) (a+b):=min_le_min_left _ hab_ge
      _≤ S_k.card:=hSk_card
      _≤((Finset.Ico 1 r).filter (fun m=>k≤ rowCard m)).card:=Finset.card_le_card hSk_sub
  dsimp [nDet]
  omega
lemma N2_eq_sq_of_parallel_segments {r : ℕ} (hr : 0< r) {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    (h00 : (![0,0] : Fin 2→ ℤ)∈B) (hr0 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B)
    {p q : ℤ} (hq : r≤ q.natAbs)
    (hpq : (![p,q] : Fin 2→ ℤ)∈B) (hprq : (![p+(r : ℤ),q] : Fin 2→ ℤ)∈B) :
    N2 r B= r^2:=by
  have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
  apply N2_eq_sq_of_full_rows hr
  intro y₀
  by_cases hpos : 0< q
  · have hqR : (0 : ℝ)<(q : ℝ):=by exact_mod_cast hpos
    have hy_le : (y₀.val : ℝ)≤(q : ℝ):=by
      have : (y₀.val : ℤ)≤ q:=by have := y₀.isLt;omega
      exact_mod_cast this
    let x0 : ℤ := ⌈((y₀.val : ℝ)*(p : ℝ))/(q : ℝ)⌉
    refine ⟨(y₀.val : ℤ),by simp,x0,fun k => ?_⟩
    let b : ℝ:=(y₀.val : ℝ)/(q : ℝ)
    let a : ℝ:=((x0 : ℝ)+(k.val : ℝ) - b*(p : ℝ))/(r : ℝ)
    have hb0 : 0≤ b:=by positivity
    have hb1 : b≤1:=(div_le_one hqR).2 hy_le
    have ha0 : 0≤ a:=by
      apply div_nonneg _ hrR.le
      have hx0:=Int.le_ceil (((y₀.val : ℝ)*(p : ℝ))/(q : ℝ))
      have hk0 : (0 : ℝ)≤(k.val : ℝ):=Nat.cast_nonneg _
      dsimp [b];rw [div_mul_eq_mul_div];linarith
    have ha1 : a≤1:=by
      rw [div_le_one hrR]
      have hx0:=Int.ceil_lt_add_one (((y₀.val : ℝ)*(p : ℝ))/(q : ℝ))
      have hk_le : (k.val : ℝ)+1≤(r : ℝ):=by exact_mod_cast k.isLt
      dsimp [b];rw [div_mul_eq_mul_div];linarith
    apply hB.mem_of_convex4 h00 hr0 hpq hprq
      (mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1))
      (mul_nonneg ha0 (sub_nonneg.2 hb1))
      (mul_nonneg (sub_nonneg.2 ha1) hb0)
      (mul_nonneg ha0 hb0) (by ring)
    intro j;rcases fin2_cases j with rfl|rfl
    · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
      have har : a*(r : ℝ)=(x0 : ℝ)+(k.val : ℝ) - b*(p : ℝ):=by
        dsimp [a];exact div_mul_cancel₀ _ (ne_of_gt hrR)
      linarith
    · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
      have hbq : b*(q : ℝ)=(y₀.val : ℝ):=by dsimp [b];exact div_mul_cancel₀ _ (ne_of_gt hqR)
      linarith
  · have hneg : q<0:=by omega
    have hqR : (0 : ℝ)<((-q : ℤ) : ℝ):=by exact_mod_cast (show 0 < -q by omega)
    let y1 : ℕ:=if y₀.val=0 then 0 else r - y₀.val
    have hy1_le : (y1 : ℝ)≤((-q : ℤ) : ℝ):=by
      have : (y1 : ℤ) ≤ -q:=by dsimp [y1];split_ifs <;> omega
      exact_mod_cast this
    let x0 : ℤ := ⌈((y1 : ℝ)*(p : ℝ))/((-q : ℤ) : ℝ)⌉
    refine ⟨-(y1 : ℤ),?_,x0,fun k => ?_⟩
    · dsimp [y1];split_ifs with hy0
      · simp [hy0]
      · exact neg_sub_zmod r y₀
    · let b : ℝ:=(y1 : ℝ)/((-q : ℤ) : ℝ)
      let a : ℝ:=((x0 : ℝ)+(k.val : ℝ) - b*(p : ℝ))/(r : ℝ)
      have hb0 : 0≤ b:=by positivity
      have hb1 : b≤1:=(div_le_one hqR).2 hy1_le
      have ha0 : 0≤ a:=by
        apply div_nonneg _ hrR.le
        have hx0:=Int.le_ceil (((y1 : ℝ)*(p : ℝ))/((-q : ℤ) : ℝ))
        have hk0 : (0 : ℝ)≤(k.val : ℝ):=Nat.cast_nonneg _
        dsimp [b];rw [div_mul_eq_mul_div];linarith
      have ha1 : a≤1:=by
        rw [div_le_one hrR]
        have hx0:=Int.ceil_lt_add_one (((y1 : ℝ)*(p : ℝ))/((-q : ℤ) : ℝ))
        have hk_le : (k.val : ℝ)+1≤(r : ℝ):=by exact_mod_cast k.isLt
        dsimp [b];rw [div_mul_eq_mul_div];linarith
      apply hB.mem_of_convex4 h00 hr0 hpq hprq
        (mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hb1))
        (mul_nonneg ha0 (sub_nonneg.2 hb1))
        (mul_nonneg (sub_nonneg.2 ha1) hb0)
        (mul_nonneg ha0 hb0) (by ring)
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
        have har : a*(r : ℝ)=(x0 : ℝ)+(k.val : ℝ) - b*(p : ℝ):=by
          dsimp [a];exact div_mul_cancel₀ _ (ne_of_gt hrR)
        linarith
      · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_neg,Int.cast_natCast,Int.cast_zero,mul_zero,zero_add]
        have hbq : b*(q : ℝ) = -(y1 : ℝ):=by
          dsimp [b]
          have hcast : ((-q : ℤ) : ℝ) = -(q : ℝ):=by push_cast;rfl
          rw [hcast];field_simp [show (q : ℝ)≠0 by exact_mod_cast (ne_of_lt hneg)]
        linarith
lemma horiz1 {r s : ℕ} (hr : 0< r) (hrs : r< s)
    {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B)
    (hBinj : ∀ x∈B,∀ y∈B,(∀ j : Fin 2,(s : ℤ)∣x j - y j)→ x= y)
    {S_dir : Finset (Fin 2→ ℤ)} (hS_sub : S_dir⊆B)
    (hS_inj : Set.InjOn (fun z (j : Fin 2)=>(z j : ZMod r)) (S_dir : Set (Fin 2→ ℤ)))
    (hS_seg : ∀ x∈S_dir,(![x 0+(r : ℤ),x 1] : Fin 2→ ℤ)∈B∨(![x 0 - (r : ℤ),x 1] : Fin 2→ ℤ)∈B) :
    let Y : Finset (ZMod r):=S_dir.image (fun x=>(x 1 : ZMod r))
    (∀ g : Fin 2→ ZMod r,g 1∈Y→ g∈B.image (fun z (j : Fin 2)=>(z j : ZMod r))) ∧
    (N2 r B= r^2∨S_dir.card≤(s - r)*Y.card):=by
  have : NeZero r:=⟨Nat.ne_of_gt hr⟩
  have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
  intro Y
  constructor
  ·
    intro g hgY
    rcases Finset.mem_image.1 hgY with ⟨x,hxS,hxy⟩
    have hxB : x∈B:=hS_sub hxS
    have hseg : ∃ a : ℤ,(![a,x 1] : Fin 2→ ℤ)∈B∧(![a+(r : ℤ),x 1] : Fin 2→ ℤ)∈B:=by
      rcases hS_seg x hxS with hp|hm
      · exact ⟨x 0,by convert hxB;ext j;rcases fin2_cases j with rfl|rfl <;> rfl,hp⟩
      · exact ⟨x 0 - (r : ℤ),hm,by convert hxB;ext j;fin_cases j;simp;rfl⟩
    rcases hseg with ⟨a,haB,harB⟩
    let k : ℕ:=(g 0 - (a : ZMod r)).val
    have hk : k< r:=ZMod.val_lt _
    have hptB : (![a+(k : ℤ),x 1] : Fin 2→ ℤ)∈B:=by
      apply hB.mem_segment haB harB (t:=(k : ℝ)/(r : ℝ)) (by positivity)
        ((div_le_one hrR).2 (by exact_mod_cast le_of_lt hk))
      intro j;rcases fin2_cases j with rfl|rfl
      · simp only [Matrix.cons_val_zero,Int.cast_add,Int.cast_natCast]
        field_simp [ne_of_gt hrR];ring
      · simp;ring
    refine Finset.mem_image.2 ⟨![a+(k : ℤ),x 1],hptB,?_⟩
    ext j;rcases fin2_cases j with rfl|rfl
    · simp [k]
    · simpa using hxy
  ·
    by_cases htwo : ∃ x₁∈S_dir,∃ x₂∈S_dir,(x₁ 1 : ZMod r)=(x₂ 1 : ZMod r)∧x₁ 1≠x₂ 1
    · left
      rcases htwo with ⟨x₁,hx₁,x₂,hx₂,hy_mod,hy_ne⟩
      have hseg1 : ∃ a₁ : ℤ,(![a₁,x₁ 1] : Fin 2→ ℤ)∈B∧(![a₁ + (r : ℤ),x₁ 1] : Fin 2→ ℤ)∈B:=by
        rcases hS_seg x₁ hx₁ with hp|hm
        · exact ⟨x₁ 0,by convert hS_sub hx₁;ext j;rcases fin2_cases j with rfl|rfl <;> rfl,hp⟩
        · exact ⟨x₁ 0 - (r : ℤ),hm,by convert hS_sub hx₁;ext j;fin_cases j;simp;rfl⟩
      have hseg2 : ∃ a₂ : ℤ,(![a₂,x₂ 1] : Fin 2→ ℤ)∈B∧(![a₂ + (r : ℤ),x₂ 1] : Fin 2→ ℤ)∈B:=by
        rcases hS_seg x₂ hx₂ with hp|hm
        · exact ⟨x₂ 0,by convert hS_sub hx₂;ext j;rcases fin2_cases j with rfl|rfl <;> rfl,hp⟩
        · exact ⟨x₂ 0 - (r : ℤ),hm,by convert hS_sub hx₂;ext j;fin_cases j;simp;rfl⟩
      rcases hseg1 with ⟨a₁,ha1,har1⟩
      rcases hseg2 with ⟨a₂,ha2,har2⟩
      have ⟨_,_,hB1_conv,_,hB1_N2,_⟩:=
        unimodular_transform hB ![1,0] ![0,1] ![a₁,x₁ 1] (Or.inl (by decide))
      set φ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
        fun z => ![det2 ![1,0] ![0,1]*((![0,1] : Fin 2→ ℤ) 1*(z 0 - a₁) - (![0,1] : Fin 2→ ℤ) 0*(z 1 - x₁ 1)),
                   det2 ![1,0] ![0,1]*(-(![1,0] : Fin 2→ ℤ) 1*(z 0 - a₁)+(![1,0] : Fin 2→ ℤ) 0*(z 1 - x₁ 1))]
      have hφ_eq : ∀ z : Fin 2→ ℤ,φ z = ![z 0 - a₁,z 1 - x₁ 1]:=fun z=>by
        ext j;rcases fin2_cases j with rfl|rfl <;> simp [φ,det2]
      have h00 : (![0,0] : Fin 2→ ℤ)∈B.image φ :=
        Finset.mem_image.2 ⟨![a₁,x₁ 1],ha1,by rw [hφ_eq];simp⟩
      have hr0 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B.image φ :=
        Finset.mem_image.2 ⟨![a₁ + (r : ℤ),x₁ 1],har1,by rw [hφ_eq];simp⟩
      have hpq : (![a₂ - a₁,x₂ 1 - x₁ 1] : Fin 2→ ℤ)∈B.image φ :=
        Finset.mem_image.2 ⟨![a₂,x₂ 1],ha2,by rw [hφ_eq];simp⟩
      have hprq : (![(a₂ - a₁)+(r : ℤ),x₂ 1 - x₁ 1] : Fin 2→ ℤ)∈B.image φ :=
        Finset.mem_image.2 ⟨![a₂ + (r : ℤ),x₂ 1],har2,by rw [hφ_eq];ext j;rcases fin2_cases j with rfl|rfl <;> simp;ring⟩
      have hq_ge : r≤(x₂ 1 - x₁ 1).natAbs:=by
        have hdvd : (r : ℤ)∣x₂ 1 - x₁ 1:=(dvd_zmod r _ _).2 hy_mod.symm
        rcases hdvd with ⟨k,hk⟩
        have hk0 : k≠0:=fun h=>hy_ne (by rw [h,mul_zero] at hk;omega)
        have : (r : ℕ)*k.natAbs=(x₂ 1 - x₁ 1).natAbs:=by
          have := congrArg Int.natAbs hk;simpa [Int.natAbs_mul] using this.symm
        have hk1 : 1≤ k.natAbs:=Int.natAbs_pos.2 hk0
        nlinarith
      rw [← hB1_N2 r]
      exact N2_eq_sq_of_parallel_segments hr hB1_conv h00 hr0 hq_ge hpq hprq
    · right
      push Not at htwo
      rw [Finset.card_eq_sum_card_image (fun x : Fin 2→ ℤ=>(x 1 : ZMod r)) S_dir]
      calc ∑ y₀∈Y,(S_dir.filter (fun x=>(x 1 : ZMod r)= y₀)).card
          ≤ ∑ _y₀∈Y,(s - r):=by
            refine Finset.sum_le_sum fun y₀ hy₀ => ?_
            let F:=S_dir.filter (fun x=>(x 1 : ZMod r)= y₀)
            rcases Finset.mem_image.1 hy₀ with ⟨x₀,hx₀S,rfl⟩
            have hsame_y : ∀ x∈F,x 1= x₀ 1:=fun x hx=>
              htwo x (Finset.mem_filter.1 hx).1 x₀ hx₀S (Finset.mem_filter.1 hx).2
            let I : Finset ℤ:=(B.filter (fun z=>z 1= x₀ 1)).image (fun z=>z 0)
            have hIne : I.Nonempty:=⟨x₀ 0,Finset.mem_image.2 ⟨x₀,Finset.mem_filter.2 ⟨hS_sub hx₀S,rfl⟩,rfl⟩⟩
            set a:=I.min' hIne
            set b:=I.max' hIne
            have hba_lt : b - a<(s : ℤ):=by
              by_contra hge;push Not at hge
              rcases Finset.mem_image.1 (Finset.min'_mem I hIne) with ⟨za,hzaF,hza0⟩
              rcases Finset.mem_image.1 (Finset.max'_mem I hIne) with ⟨zb,hzbF,hzb0⟩
              change za 0= a at hza0
              change zb 0= b at hzb0
              rcases Finset.mem_filter.1 hzaF with ⟨hzaB,hza1⟩
              rcases Finset.mem_filter.1 hzbF with ⟨hzbB,hzb1⟩
              have hden : (0 : ℝ)<((b - a : ℤ) : ℝ):=by exact_mod_cast (by omega : (0 : ℤ)< b - a)
              have hps : (![a+(s : ℤ),x₀ 1] : Fin 2→ ℤ)∈B:=by
                apply hB.mem_segment hzaB hzbB (t:=(s : ℝ)/((b - a : ℤ) : ℝ))
                  (by positivity) ((div_le_one hden).2 (by exact_mod_cast hge))
                intro j;rcases fin2_cases j with rfl|rfl
                · simp only [Matrix.cons_val_zero,hza0,hzb0,Int.cast_add,Int.cast_natCast]
                  have hbaR : (b : ℝ) - (a : ℝ)≠0:=by
                    have := ne_of_gt hden;push_cast at this;exact this
                  push_cast;field_simp [hbaR];ring
                · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,hza1,hzb1];ring
              have heq:=hBinj za hzaB ![a+(s : ℤ),x₀ 1] hps fun j=>by
                rcases fin2_cases j with rfl|rfl
                · exact ⟨-1,by simp [hza0]⟩
                · exact ⟨0,by simp [hza1]⟩
              have h0:=congrFun heq 0;simp [hza0] at h0;omega
            let mp : (Fin 2→ ℤ)→ ℤ:=fun x=>if (![x 0+(r : ℤ),x 1] : Fin 2→ ℤ)∈B then x 0 else x 0 - (r : ℤ)
            have hmp_mem : ∀ x∈F,mp x∈Finset.Icc a (b - (r : ℤ)):=by
              intro x hx
              have hxS:=(Finset.mem_filter.1 hx).1
              have hxy:=hsame_y x hx
              have hx0I : x 0∈I:=Finset.mem_image.2 ⟨x,Finset.mem_filter.2 ⟨hS_sub hxS,hxy⟩,rfl⟩
              have hle_b:=Finset.le_max' I (x 0) hx0I
              have hge_a:=Finset.min'_le I (x 0) hx0I
              dsimp [mp]
              split_ifs with hplus
              · have hprI : x 0+(r : ℤ)∈I:=
                  Finset.mem_image.2 ⟨![x 0+(r : ℤ),x 1],Finset.mem_filter.2 ⟨hplus,by simpa using hxy⟩,rfl⟩
                have := Finset.le_max' I _ hprI
                exact Finset.mem_Icc.2 ⟨hge_a,by omega⟩
              · have hminus : (![x 0 - (r : ℤ),x 1] : Fin 2→ ℤ)∈B:=(hS_seg x hxS).resolve_left hplus
                have hmrI : x 0 - (r : ℤ)∈I:=
                  Finset.mem_image.2 ⟨![x 0 - (r : ℤ),x 1],Finset.mem_filter.2 ⟨hminus,by simpa using hxy⟩,rfl⟩
                have := Finset.min'_le I _ hmrI
                exact Finset.mem_Icc.2 ⟨this,by omega⟩
            have hmp_inj : Set.InjOn mp (F : Set (Fin 2→ ℤ)):=by
              intro x hx y hy hxy
              have hmod : (fun j : Fin 2=>(x j : ZMod r))=(fun j : Fin 2=>(y j : ZMod r)):=by
                ext j;rcases fin2_cases j with rfl|rfl
                · have hmp_mod : ∀ z : Fin 2→ ℤ,(mp z : ZMod r)=(z 0 : ZMod r):=fun z=>by
                    dsimp [mp];split_ifs <;> simp
                  rw [← hmp_mod x,← hmp_mod y,hxy]
                · exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm
              exact hS_inj (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 hmod
            calc F.card=(F.image mp).card:=(Finset.card_image_of_injOn hmp_inj).symm
              _≤(Finset.Icc a (b - (r : ℤ))).card:=Finset.card_le_card (Finset.image_subset_iff.2 hmp_mem)
              _≤ s - r:=by rw [Int.card_Icc];omega
        _= Y.card*(s - r):=by simp [Finset.sum_const]
        _=(s - r)*Y.card:=Nat.mul_comm _ _
lemma bonf3 {r : ℕ} (hr : 0< r)
    (H V D : Finset (ZMod r)) (U : Finset (Fin 2→ ZMod r))
    (hH : ∀ g : Fin 2→ ZMod r,g 1∈H→ g∈U)
    (hV : ∀ g : Fin 2→ ZMod r,g 0∈V→ g∈U)
    (hD : ∀ g : Fin 2→ ZMod r,g 0 - g 1∈D→ g∈U) :
    (H.card+V.card+D.card)*r≤ U.card+(H.card*V.card+V.card*D.card+D.card*H.card):=by
  have : NeZero r:=⟨Nat.ne_of_gt hr⟩
  let ih : (Fin 2→ ZMod r)→ ℕ:=fun g=>if g 1∈H then 1 else 0
  let iv : (Fin 2→ ZMod r)→ ℕ:=fun g=>if g 0∈V then 1 else 0
  let id_ : (Fin 2→ ZMod r)→ ℕ:=fun g=>if g 0 - g 1∈D then 1 else 0
  let iu : (Fin 2→ ZMod r)→ ℕ:=fun g=>if g∈U then 1 else 0
  have hpt : ∀ g : Fin 2→ ZMod r,
      ih g+iv g+id_ g≤ iu g+(ih g*iv g+iv g*id_ g+id_ g*ih g):=by
    intro g
    dsimp [ih,iv,id_,iu]
    by_cases h1 : g 1∈H <;> by_cases h2 : g 0∈V <;> by_cases h3 : g 0 - g 1∈D <;>
      simp [h1,h2,h3,hH g,hV g,hD g]
  have hsum:=Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 2→ ZMod r))) (fun g _=>hpt g)
  simp only [Finset.sum_add_distrib] at hsum
  have hsum_u : ∑ g : Fin 2→ ZMod r,iu g= U.card:=by
    simp [iu,Finset.sum_boole]
  have hsum_H : ∑ g : Fin 2→ ZMod r,ih g= H.card*r:=by
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 1∈H)).card =
        (H ×ˢ (Finset.univ : Finset (ZMod r))).card:=by
      refine Finset.card_bij (fun g _=>(g 1,g 0)) ?_ ?_ ?_
      · intro g hg;exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hg).2,Finset.mem_univ _⟩
      · intro a _ b _ h;ext j;rcases fin2_cases j with rfl|rfl
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h
      · intro p hp;refine ⟨![p.2,p.1],Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_product.1 hp).1⟩,rfl⟩
    simpa [hcard,ZMod.card]
  have hsum_V : ∑ g : Fin 2→ ZMod r,iv g= V.card*r:=by
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 0∈V)).card =
        (V ×ˢ (Finset.univ : Finset (ZMod r))).card:=by
      refine Finset.card_bij (fun g _=>(g 0,g 1)) ?_ ?_ ?_
      · intro g hg;exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hg).2,Finset.mem_univ _⟩
      · intro a _ b _ h;ext j;rcases fin2_cases j with rfl|rfl
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      · intro p hp;refine ⟨![p.1,p.2],Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_product.1 hp).1⟩,rfl⟩
    simpa [hcard,ZMod.card]
  have hsum_D : ∑ g : Fin 2→ ZMod r,id_ g= D.card*r:=by
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 0 - g 1∈D)).card =
        (D ×ˢ (Finset.univ : Finset (ZMod r))).card:=by
      refine Finset.card_bij (fun g _=>(g 0 - g 1,g 1)) ?_ ?_ ?_
      · intro g hg;exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hg).2,Finset.mem_univ _⟩
      · intro a _ b _ h
        have h1 : a 1= b 1:=congrArg Prod.snd h
        have h0 : a 0 - a 1= b 0 - b 1:=congrArg Prod.fst h
        ext j;rcases fin2_cases j with rfl|rfl
        · rw [h1] at h0;exact sub_left_inj.1 h0
        · exact h1
      · intro p hp
        refine ⟨![p.1+p.2,p.2],Finset.mem_filter.2 ⟨Finset.mem_univ _,by simpa using (Finset.mem_product.1 hp).1⟩,by simp⟩
    simpa [hcard,ZMod.card]
  have hsum_HV : ∑ g : Fin 2→ ZMod r,ih g*iv g= H.card*V.card:=by
    have h1 : ∑ g : Fin 2→ ZMod r,ih g*iv g =
        (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 1∈H∧g 0∈V)).card:=by
      rw [Finset.card_filter];refine Finset.sum_congr rfl fun g _ => ?_
      dsimp [ih,iv];split_ifs <;> simp_all
    rw [h1]
    have hcard : (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 1∈H∧g 0∈V)).card=(H ×ˢ V).card:=by
      refine Finset.card_bij (fun g _=>(g 1,g 0)) ?_ ?_ ?_
      · intro g hg;exact Finset.mem_product.2 (Finset.mem_filter.1 hg).2
      · intro a _ b _ h;ext j;rcases fin2_cases j with rfl|rfl
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h
      · intro p hp;rcases Finset.mem_product.1 hp with ⟨h1,h2⟩
        exact ⟨![p.2,p.1],Finset.mem_filter.2 ⟨Finset.mem_univ _,h1,h2⟩,rfl⟩
    simpa [hcard]
  have hsum_VD : ∑ g : Fin 2→ ZMod r,iv g*id_ g= V.card*D.card:=by
    have h1 : ∑ g : Fin 2→ ZMod r,iv g*id_ g =
        (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 0∈V∧g 0 - g 1∈D)).card:=by
      rw [Finset.card_filter];refine Finset.sum_congr rfl fun g _ => ?_
      dsimp [iv,id_];split_ifs <;> simp_all
    rw [h1]
    have hcard : (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 0∈V∧g 0 - g 1∈D)).card=(V ×ˢ D).card:=by
      refine Finset.card_bij (fun g _=>(g 0,g 0 - g 1)) ?_ ?_ ?_
      · intro g hg;exact Finset.mem_product.2 (Finset.mem_filter.1 hg).2
      · intro a _ b _ h
        have h0 : a 0= b 0:=congrArg Prod.fst h
        have h1 : a 0 - a 1= b 0 - b 1:=congrArg Prod.snd h
        ext j;rcases fin2_cases j with rfl|rfl
        · exact h0
        · rw [h0] at h1;exact sub_right_inj.1 h1
      · intro p hp;rcases Finset.mem_product.1 hp with ⟨h1,h2⟩
        exact ⟨![p.1,p.1 - p.2],Finset.mem_filter.2 ⟨Finset.mem_univ _,h1,by simpa using h2⟩,by simp⟩
    simpa [hcard]
  have hsum_DH : ∑ g : Fin 2→ ZMod r,id_ g*ih g= D.card*H.card:=by
    have h1 : ∑ g : Fin 2→ ZMod r,id_ g*ih g =
        (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 0 - g 1∈D∧g 1∈H)).card:=by
      rw [Finset.card_filter];refine Finset.sum_congr rfl fun g _ => ?_
      dsimp [id_,ih];split_ifs <;> simp_all
    rw [h1]
    have hcard : (Finset.univ.filter (fun g : Fin 2→ ZMod r=>g 0 - g 1∈D∧g 1∈H)).card=(D ×ˢ H).card:=by
      refine Finset.card_bij (fun g _=>(g 0 - g 1,g 1)) ?_ ?_ ?_
      · intro g hg;exact Finset.mem_product.2 (Finset.mem_filter.1 hg).2
      · intro a _ b _ h
        have h1 : a 1= b 1:=congrArg Prod.snd h
        have h0 : a 0 - a 1= b 0 - b 1:=congrArg Prod.fst h
        ext j;rcases fin2_cases j with rfl|rfl
        · rw [h1] at h0;exact sub_left_inj.1 h0
        · exact h1
      · intro p hp;rcases Finset.mem_product.1 hp with ⟨h1,h2⟩
        exact ⟨![p.1+p.2,p.2],Finset.mem_filter.2 ⟨Finset.mem_univ _,by simpa using h1,h2⟩,by simp⟩
    simpa [hcard]
  rw [hsum_H,hsum_V,hsum_D,hsum_u,hsum_HV,hsum_VD,hsum_DH] at hsum
  linarith
lemma ext_segs {r s : ℕ} (hr : 0< r) (hs : 0< s) (h2r : s<2*r)
    {B' : Finset (Fin 2→ ℤ)} (hB'conv : LatConv2 B')
    (hB'inj : ∀ x∈B',∀ y∈B',(∀ j : Fin 2,(s : ℤ)∣x j - y j)→ x= y)
    (hfib4 : ∀ c∈B'.image (fun z (j : Fin 2)=>(z j : ZMod r)),
      (B'.filter (fun z=>(fun j=>(z j : ZMod r))= c)).card<4) :
    ∃ Seg : Finset ((Fin 2→ ℤ)×(Fin 2→ ℤ)),
      Seg.card+N2 r B'= B'.card ∧
      (∀ p∈Seg,p.1∈B' ∧
        (![p.1 0+(r : ℤ)*p.2 0,p.1 1+(r : ℤ)*p.2 1] : Fin 2→ ℤ)∈B' ∧
        Nat.gcd (p.2 0).natAbs (p.2 1).natAbs=1) ∧
      (∀ p₁∈Seg,∀ p₂∈Seg,p₁≠p₂ →
        (fun j : Fin 2=>(p₁.1 j : ZMod r))=(fun j : Fin 2=>(p₂.1 j : ZMod r)) →
        det2 p₁.2 p₂.2≠0):=by
  let modr : (Fin 2→ ℤ)→(Fin 2→ ZMod r):=fun z j=>(z j : ZMod r)
  have hprim_seg : ∀ x∈B',∀ y∈B',modr x= modr y→ x≠y →
      let v : Fin 2→ ℤ:=fun j=>(y j - x j)/(r : ℤ)
      (∀ j : Fin 2,(r : ℤ)*v j= y j - x j) ∧
      Nat.gcd (v 0).natAbs (v 1).natAbs=1:=by
    intro x hx y hy hmod hne v
    have hmul : ∀ j : Fin 2,(r : ℤ)*v j= y j - x j:=fun j=>
      Int.mul_ediv_cancel' ((dvd_zmod r (y j) (x j)).2 (congrFun hmod.symm j))
    refine ⟨hmul,?_⟩
    let g:=Nat.gcd (v 0).natAbs (v 1).natAbs
    have hg_pos : 0< g:=by
      apply Nat.pos_of_ne_zero;intro hg0
      have h0:=(Nat.gcd_eq_zero_iff.1 hg0).1
      have h1:=(Nat.gcd_eq_zero_iff.1 hg0).2
      apply hne;ext j;rcases fin2_cases j with rfl|rfl
      · have := hmul 0;simp [Int.natAbs_eq_zero.1 h0] at this;linarith
      · have := hmul 1;simp [Int.natAbs_eq_zero.1 h1] at this;linarith
    by_contra hne1
    have hg2 : 2≤ g:=by omega
    let w : Fin 2→ ℤ:=fun j=>v j/(g : ℤ)
    have hw_mul : ∀ j : Fin 2,(g : ℤ)*w j= v j:=fun j=>by
      have hd : (g : ℤ)∣v j:=by
        rcases fin2_cases j with rfl|rfl
        · exact Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
        · exact Int.ofNat_dvd_left.2 (Nat.gcd_dvd_right _ _)
      exact Int.mul_ediv_cancel' hd
    let ps : Fin 2→ ℤ := ![x 0+(s : ℤ)*w 0,x 1+(s : ℤ)*w 1]
    have hpsB' : ps∈B':=by
      have hden : (0 : ℝ)<((r*g : ℕ) : ℝ):=by positivity
      apply hB'conv.mem_segment hx hy (t:=(s : ℝ)/((r*g : ℕ) : ℝ))
        (by positivity) ((div_le_one hden).2 (by exact_mod_cast (show s≤ r*g by nlinarith)))
      intro j;rcases fin2_cases j with rfl|rfl
      · have h0:=hmul 0;have hw0:=hw_mul 0
        have h0R : (y 0 : ℝ) - (x 0 : ℝ)=(r : ℝ)*(g : ℝ)*(w 0 : ℝ):=by
          have : y 0 - x 0=(r : ℤ)*(g : ℤ)*w 0:=by rw [← h0,← hw0];ring
          exact_mod_cast this
        simp only [ps,Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
        field_simp [ne_of_gt (show (0 : ℝ)<(r : ℝ) by exact_mod_cast hr),
          ne_of_gt (show (0 : ℝ)<(g : ℝ) by exact_mod_cast hg_pos)]
        linear_combination -(s : ℝ)*h0R
      · have h1:=hmul 1;have hw1:=hw_mul 1
        have h1R : (y 1 : ℝ) - (x 1 : ℝ)=(r : ℝ)*(g : ℝ)*(w 1 : ℝ):=by
          have : y 1 - x 1=(r : ℤ)*(g : ℤ)*w 1:=by rw [← h1,← hw1];ring
          exact_mod_cast this
        simp only [ps,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
        field_simp [ne_of_gt (show (0 : ℝ)<(r : ℝ) by exact_mod_cast hr),
          ne_of_gt (show (0 : ℝ)<(g : ℝ) by exact_mod_cast hg_pos)]
        linear_combination -(s : ℝ)*h1R
    have heq:=hB'inj x hx ps hpsB' fun j=>by
      rcases fin2_cases j with rfl|rfl
      · exact ⟨-w 0,by simp [ps]⟩
      · exact ⟨-w 1,by simp [ps]⟩
    apply hne;ext j
    have hj:=congrFun heq j
    have hs0 : (s : ℤ)≠0:=by exact_mod_cast (ne_of_gt hs)
    have hwj : w j=0:=by
      rcases fin2_cases j with rfl|rfl
      · simp only [ps,Matrix.cons_val_zero,left_eq_add,mul_eq_zero] at hj
        exact hj.resolve_left hs0
      · simp only [ps,Matrix.cons_val_one,Matrix.cons_val_zero,left_eq_add,mul_eq_zero] at hj
        exact hj.resolve_left hs0
    have h1:=hw_mul j;have h2:=hmul j;rw [hwj,mul_zero] at h1;rw [← h1,mul_zero] at h2;linarith
  have hfib_segs : ∀ c∈B'.image modr,
      ∃ S : Finset ((Fin 2→ ℤ)×(Fin 2→ ℤ)),
        S.card+1=(B'.filter (fun z=>modr z= c)).card ∧
        (∀ p∈S,p.1∈B'∧modr p.1= c ∧
          (![p.1 0+(r : ℤ)*p.2 0,p.1 1+(r : ℤ)*p.2 1] : Fin 2→ ℤ)∈B' ∧
          Nat.gcd (p.2 0).natAbs (p.2 1).natAbs=1) ∧
        (∀ p₁∈S,∀ p₂∈S,p₁≠p₂ → det2 p₁.2 p₂.2≠0):=by
    intro c hc
    set F:=B'.filter (fun z=>modr z= c)
    have hF_pos : 0< F.card:=by
      rcases Finset.mem_image.1 hc with ⟨x,hx,rfl⟩
      exact Finset.card_pos.2 ⟨x,Finset.mem_filter.2 ⟨hx,rfl⟩⟩
    have hF_le3 : F.card≤3:=Nat.lt_succ_iff.1 (hfib4 c hc)
    by_cases h1 : F.card=1
    · exact ⟨∅,by simp [h1],by simp,by simp⟩
    · rcases Finset.card_pos.1 hF_pos with ⟨x,hxF⟩
      have hxB : x∈B':=(Finset.mem_filter.1 hxF).1
      have hxc : modr x= c:=(Finset.mem_filter.1 hxF).2
      have hF1 : 1≤(F.erase x).card:=by rw [Finset.card_erase_of_mem hxF];omega
      rcases Finset.card_pos.1 (by omega : 0<(F.erase x).card) with ⟨y,hy⟩
      rcases Finset.mem_erase.1 hy with ⟨hyx,hyF⟩
      have hyB : y∈B':=(Finset.mem_filter.1 hyF).1
      have hyc : modr y= c:=(Finset.mem_filter.1 hyF).2
      have ⟨hvy_mul,hvy_prim⟩:=hprim_seg x hxB y hyB (hxc.trans hyc.symm) hyx.symm
      let v₁ : Fin 2→ ℤ:=fun j=>(y j - x j)/(r : ℤ)
      have hxv1 : (![x 0+(r : ℤ)*v₁ 0,x 1+(r : ℤ)*v₁ 1] : Fin 2→ ℤ)∈B':=by
        convert hyB;ext j;rcases fin2_cases j with rfl|rfl
        · have := hvy_mul 0;simp [v₁];linarith
        · have := hvy_mul 1;simp [v₁];linarith
      by_cases h2 : F.card=2
      · refine ⟨{(x,v₁)},by simp [h2],?_,?_⟩
        · intro p hp;rw [Finset.mem_singleton] at hp;subst hp
          exact ⟨hxB,hxc,hxv1,hvy_prim⟩
        · intro p₁ h1 p₂ h2 hne;rw [Finset.mem_singleton] at h1 h2;exact absurd (h1.trans h2.symm) hne
      · have h3 : F.card=3:=by omega
        have hF2 : 1≤((F.erase x).erase y).card:=by
          rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hxF];omega
        rcases Finset.card_pos.1 (by omega : 0<((F.erase x).erase y).card) with ⟨z,hz⟩
        rcases Finset.mem_erase.1 hz with ⟨hzy,hz'⟩
        rcases Finset.mem_erase.1 hz' with ⟨hzx,hzF⟩
        have hzB : z∈B':=(Finset.mem_filter.1 hzF).1
        have hzc : modr z= c:=(Finset.mem_filter.1 hzF).2
        have ⟨hvz_mul,hvz_prim⟩:=hprim_seg x hxB z hzB (hxc.trans hzc.symm) hzx.symm
        let v₂ : Fin 2→ ℤ:=fun j=>(z j - x j)/(r : ℤ)
        have hxv2 : (![x 0+(r : ℤ)*v₂ 0,x 1+(r : ℤ)*v₂ 1] : Fin 2→ ℤ)∈B':=by
          convert hzB;ext j;rcases fin2_cases j with rfl|rfl
          · have := hvz_mul 0;simp [v₂];linarith
          · have := hvz_mul 1;simp [v₂];linarith
        have hdet12 : det2 v₁ v₂≠0:=by
          intro hdet0
          have hpm : v₂ = v₁∨v₂ = -v₁ := by
            have heq : v₁ 0*v₂ 1= v₁ 1*v₂ 0:=by dsimp [det2] at hdet0;linarith
            have hcop1 : IsCoprime (v₁ 0) (v₁ 1):=Int.isCoprime_iff_gcd_eq_one.2 hvy_prim
            have hcop2 : IsCoprime (v₂ 0) (v₂ 1):=Int.isCoprime_iff_gcd_eq_one.2 hvz_prim
            have hd1 : v₁ 0∣v₂ 0:=hcop1.dvd_of_dvd_mul_left ⟨v₂ 1,by linarith⟩
            have hd2 : v₂ 0∣v₁ 0:=hcop2.dvd_of_dvd_mul_left ⟨v₁ 1,by linarith⟩
            have hd1' : v₁ 1∣v₂ 1:=hcop1.symm.dvd_of_dvd_mul_left ⟨v₂ 0,by linarith⟩
            have hd2' : v₂ 1∣v₁ 1:=hcop2.symm.dvd_of_dvd_mul_left ⟨v₁ 0,by linarith⟩
            have habs0 : v₂ 0= v₁ 0∨v₂ 0 = -v₁ 0:=Int.associated_iff.1 (associated_of_dvd_dvd hd2 hd1)
            have habs1 : v₂ 1= v₁ 1∨v₂ 1 = -v₁ 1:=Int.associated_iff.1 (associated_of_dvd_dvd hd2' hd1')
            rcases habs0 with h0|h0 <;> rcases habs1 with h1|h1
            · left;ext j;rcases fin2_cases j with rfl|rfl <;> assumption
            · by_cases hv10 : v₁ 0=0
              · right;ext j;fin_cases j;simp [hv10,h0];exact h1
              · by_cases hv11 : v₁ 1=0
                · left;ext j;fin_cases j;exact h0;simp [hv11,h1]
                · rw [h0,h1] at heq
                  rcases mul_eq_zero.1 (by linarith : v₁ 0*v₁ 1=0) with h|h
                  · exact absurd h hv10
                  · exact absurd h hv11
            · by_cases hv10 : v₁ 0=0
              · left;ext j;fin_cases j;simp [hv10,h0];exact h1
              · by_cases hv11 : v₁ 1=0
                · right;ext j;fin_cases j;exact h0;simp [hv11,h1]
                · rw [h0,h1] at heq
                  rcases mul_eq_zero.1 (by linarith : v₁ 0*v₁ 1=0) with h|h
                  · exact absurd h hv10
                  · exact absurd h hv11
            · right;ext j;rcases fin2_cases j with rfl|rfl <;> assumption
          rcases hpm with hpos|hneg
          · apply hzy;ext j
            have h1 : (r : ℤ)*v₁ j= y j - x j:=hvy_mul j
            have h2 : (r : ℤ)*v₂ j= z j - x j:=hvz_mul j
            have h3:=congrFun hpos j;rw [h3] at h2;linarith
          · let ps : Fin 2→ ℤ := ![z 0+(s : ℤ)*v₁ 0,z 1+(s : ℤ)*v₁ 1]
            have hpsB' : ps∈B':=by
              have hrR : (0 : ℝ)<(r : ℝ):=by exact_mod_cast hr
              apply hB'conv.mem_segment hzB hyB (t:=(s : ℝ)/(2*(r : ℝ)))
                (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast le_of_lt h2r))
              intro j;rcases fin2_cases j with rfl|rfl
              · have h1 : (r : ℤ)*v₁ 0= y 0 - x 0:=hvy_mul 0
                have h2 : (r : ℤ)*v₂ 0= z 0 - x 0:=hvz_mul 0
                have h3:=congrFun hneg 0
                have hyz : (y 0 : ℝ) - (z 0 : ℝ)=2*(r : ℝ)*(v₁ 0 : ℝ):=by
                  have : y 0 - z 0=2*(r : ℤ)*v₁ 0:=by simp at h3;rw [h3] at h2;linarith
                  exact_mod_cast this
                simp only [ps,Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast]
                field_simp [ne_of_gt hrR];linear_combination -(s : ℝ)*hyz
              · have h1 : (r : ℤ)*v₁ 1= y 1 - x 1:=hvy_mul 1
                have h2 : (r : ℤ)*v₂ 1= z 1 - x 1:=hvz_mul 1
                have h3:=congrFun hneg 1
                have hyz : (y 1 : ℝ) - (z 1 : ℝ)=2*(r : ℝ)*(v₁ 1 : ℝ):=by
                  have : y 1 - z 1=2*(r : ℤ)*v₁ 1:=by simp at h3;rw [h3] at h2;linarith
                  exact_mod_cast this
                simp only [ps,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast]
                field_simp [ne_of_gt hrR];linear_combination -(s : ℝ)*hyz
            have heq:=hB'inj z hzB ps hpsB' fun j=>by
              rcases fin2_cases j with rfl|rfl
              · exact ⟨-v₁ 0,by simp [ps]⟩
              · exact ⟨-v₁ 1,by simp [ps]⟩
            apply hyx;ext j
            have hj:=congrFun heq j
            have hs0 : (s : ℤ)≠0:=by exact_mod_cast (ne_of_gt hs)
            have hv0 : v₁ j=0:=by
              rcases fin2_cases j with rfl|rfl
              · simp only [ps,Matrix.cons_val_zero,left_eq_add,mul_eq_zero] at hj
                exact hj.resolve_left hs0
              · simp only [ps,Matrix.cons_val_one,Matrix.cons_val_zero,left_eq_add,mul_eq_zero] at hj
                exact hj.resolve_left hs0
            have h1 : (r : ℤ)*v₁ j= y j - x j:=hvy_mul j
            rw [hv0,mul_zero] at h1;linarith
        have hv12_ne : v₁≠v₂ := fun h=>hdet12 (by rw [h,det2_self])
        refine ⟨{(x,v₁),(x,v₂)},?_,?_,?_⟩
        · rw [Finset.card_pair (by intro h;exact hv12_ne (congrArg Prod.snd h))];omega
        · intro p hp;simp only [Finset.mem_insert,Finset.mem_singleton] at hp
          rcases hp with rfl|rfl
          · exact ⟨hxB,hxc,hxv1,hvy_prim⟩
          · exact ⟨hxB,hxc,hxv2,hvz_prim⟩
        · intro p₁ hp1 p₂ hp2 hne
          simp only [Finset.mem_insert,Finset.mem_singleton] at hp1 hp2
          rcases hp1 with rfl|rfl <;> rcases hp2 with rfl|rfl
          · exact absurd rfl hne
          · exact hdet12
          · rw [det2_antisymm];exact neg_ne_zero.2 hdet12
          · exact absurd rfl hne
  choose segf hsegf using hfib_segs
  let Seg:=(B'.image modr).attach.biUnion (fun c=>segf c.1 c.2)
  have hdisj : Set.PairwiseDisjoint
      ((B'.image modr).attach : Set {x // x∈B'.image modr}) (fun c=>segf c.1 c.2):=by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1:=(hsegf c₁.1 c₁.2).2.1 p hp1
    have h2:=(hsegf c₂.1 c₂.2).2.1 p hp2
    exact hne (Subtype.ext (h1.2.1.symm.trans h2.2.1))
  refine ⟨Seg,?_,?_,?_⟩
  · rw [Finset.card_biUnion hdisj]
    have hsum:=Finset.card_eq_sum_card_image modr B'
    dsimp [N2]
    have h1 : (∑ c∈(B'.image modr).attach,(segf c.1 c.2).card)+(B'.image modr).card =
        ∑ c∈(B'.image modr).attach,((segf c.1 c.2).card+1):=by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_attach,smul_eq_mul,mul_one]
    rw [h1,hsum]
    have h2 : ∑ c∈(B'.image modr).attach,((segf c.1 c.2).card+1) =
        ∑ c∈(B'.image modr).attach,(B'.filter (fun z=>modr z= c.1)).card:=
      Finset.sum_congr rfl fun c _=>(hsegf c.1 c.2).1
    rw [h2,Finset.sum_attach (B'.image modr) (fun c=>(B'.filter (fun z=>modr z= c)).card)]
  · intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨c,_,hpc⟩
    have h:=(hsegf c.1 c.2).2.1 p hpc
    exact ⟨h.1,h.2.2.1,h.2.2.2⟩
  · intro p₁ hp1 p₂ hp2 hne hmod
    rcases Finset.mem_biUnion.1 hp1 with ⟨c₁,_,hpc1⟩
    rcases Finset.mem_biUnion.1 hp2 with ⟨c₂,_,hpc2⟩
    have h1:=(hsegf c₁.1 c₁.2).2.1 p₁ hpc1
    have h2:=(hsegf c₂.1 c₂.2).2.1 p₂ hpc2
    have hc : c₁ = c₂ := Subtype.ext (h1.2.1.symm.trans (hmod.trans h2.2.1))
    subst hc
    exact (hsegf c₁.1 c₁.2).2.2 p₁ hpc1 p₂ hpc2 hne
lemma dir3_bas
    (Seg : Finset ((Fin 2→ ℤ)×(Fin 2→ ℤ)))
    {x₀ e₁ : Fin 2→ ℤ} (hp0 : (x₀,e₁)∈Seg)
    (hprim : ∀ p∈Seg,Nat.gcd (p.2 0).natAbs (p.2 1).natAbs=1)
    (hdet2 : ∀ p₁∈Seg,∀ p₂∈Seg,(det2 p₁.2 p₂.2).natAbs<2) :
    ∃ e₂ : Fin 2→ ℤ,(det2 e₁ e₂ = 1∨det2 e₁ e₂ = -1) ∧
      ∀ p∈Seg,
        (det2 e₁ p.2=0)∨(det2 e₂ p.2=0)∨(det2 (fun j=>e₁ j+e₂ j) p.2=0):=by
  by_cases hpar : ∀ p∈Seg,det2 e₁ p.2=0
  · rcases exists_unimodular_partner e₁ (hprim (x₀,e₁) hp0) with ⟨e₂,hdet1⟩
    exact ⟨e₂,Or.inl hdet1,fun p hp=>Or.inl (hpar p hp)⟩
  · push Not at hpar
    rcases hpar with ⟨⟨x₁,e₂₀⟩,hp1,hdet_ne0⟩
    have hd1 : det2 e₁ e₂₀ = 1∨det2 e₁ e₂₀ = -1:=by
      have hlt:=hdet2 (x₀,e₁) hp0 (x₁,e₂₀) hp1
      dsimp only at hdet_ne0 hlt;omega
    by_cases hex_minus : ∃ p∈Seg,det2 (fun j=>e₁ j - e₂₀ j) p.2=0
    · refine ⟨-e₂₀,?_,fun p hp => ?_⟩
      · dsimp [det2] at hd1 ⊢;rcases hd1 with h|h
        · right;simp;linarith
        · left;simp;linarith
      have ha:=hdet2 (x₀,e₁) hp0 p hp
      have hb:=hdet2 (x₁,e₂₀) hp1 p hp
      dsimp only at ha hb
      rcases hex_minus with ⟨pM,hpM,hpM0⟩
      have hc:=hdet2 pM hpM p hp
      let d:=det2 e₁ e₂₀
      have hd2 : d*d=1:=by rcases hd1 with h|h <;> simp [d,h]
      have hd_ne : d≠0:=by rcases hd1 with h|h <;> (dsimp [d];omega)
      let u:=d*det2 p.2 e₂₀
      let v:=d*det2 e₁ p.2
      have hp2_repr : ∀ j : Fin 2,p.2 j= u*e₁ j+v*e₂₀ j:=fun j=>by
        rcases fin2_cases j with rfl|rfl
        · dsimp [u,v,d,det2] at hd2 ⊢;linear_combination -p.2 0*hd2
        · dsimp [u,v,d,det2] at hd2 ⊢;linear_combination -p.2 1*hd2
      have hu_le : u.natAbs≤1:=by
        have : u.natAbs=(det2 p.2 e₂₀).natAbs:=by
          dsimp [u];rw [Int.natAbs_mul];rcases hd1 with h|h <;> simp [d,h]
        rw [this,det2_antisymm,Int.natAbs_neg];omega
      have hv_le : v.natAbs≤1:=by
        have : v.natAbs=(det2 e₁ p.2).natAbs:=by
          dsimp [v];rw [Int.natAbs_mul];rcases hd1 with h|h <;> simp [d,h]
        omega
      by_cases hv0 : v=0
      · left;exact (mul_eq_zero.1 hv0).resolve_left hd_ne
      · by_cases hu0 : u=0
        · right;left
          have h0 : det2 p.2 e₂₀ = 0:=(mul_eq_zero.1 hu0).resolve_left hd_ne
          dsimp [det2] at h0 ⊢;simp;linarith
        · right;right
          have huv : u = -v:=by
            by_contra hne_neg
            have huv_eq : u= v:=by omega
            let uM:=d*det2 pM.2 e₂₀
            let vM:=d*det2 e₁ pM.2
            have hpM_repr : ∀ j : Fin 2,pM.2 j= uM*e₁ j+vM*e₂₀ j:=fun j=>by
              rcases fin2_cases j with rfl|rfl
              · dsimp [uM,vM,d,det2] at hd2 ⊢;linear_combination -pM.2 0*hd2
              · dsimp [uM,vM,d,det2] at hd2 ⊢;linear_combination -pM.2 1*hd2
            have hdet_m : det2 (fun j=>e₁ j - e₂₀ j) pM.2=(vM+uM)*d:=by
              have h0:=hpM_repr 0;have h1:=hpM_repr 1
              dsimp [det2,d];rw [h0,h1];ring
            have hvuM : vM+uM=0:=by
              rw [hpM0] at hdet_m
              exact (mul_eq_zero.1 hdet_m.symm).resolve_right hd_ne
            have huM_ne0 : uM≠0:=by
              intro h0;have hvM0 : vM=0:=by omega
              have hpM_prim:=hprim pM hpM
              have h00 : pM.2 0=0:=by rw [hpM_repr 0,h0,hvM0];ring
              have h01 : pM.2 1=0:=by rw [hpM_repr 1,h0,hvM0];ring
              simp [h00,h01] at hpM_prim
            have hdet_mp : det2 pM.2 p.2=(uM*v - vM*u)*d:=by
              have a0:=hpM_repr 0;have a1:=hpM_repr 1
              have b0:=hp2_repr 0;have b1:=hp2_repr 1
              dsimp [det2,d];rw [a0,a1,b0,b1];ring
            have h2val : det2 pM.2 p.2=2*uM*u*d:=by rw [hdet_mp,← huv_eq];linear_combination -u*d*hvuM
            have habs2 : (det2 pM.2 p.2).natAbs=2*uM.natAbs*u.natAbs:=by
              rw [h2val,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
              rcases hd1 with h|h <;> simp [d,h]
            have huM1 : 1≤ uM.natAbs:=Int.natAbs_pos.2 huM_ne0
            have hu1 : 1≤ u.natAbs:=Int.natAbs_pos.2 hu0
            nlinarith
          have h0:=hp2_repr 0;have h1:=hp2_repr 1
          dsimp [det2];rw [h0,h1,huv];simp;ring
    · push Not at hex_minus
      refine ⟨e₂₀,hd1,fun p hp => ?_⟩
      have ha:=hdet2 (x₀,e₁) hp0 p hp
      have hb:=hdet2 (x₁,e₂₀) hp1 p hp
      dsimp only at ha hb
      let d:=det2 e₁ e₂₀
      have hd2 : d*d=1:=by rcases hd1 with h|h <;> simp [d,h]
      have hd_ne : d≠0:=by rcases hd1 with h|h <;> (dsimp [d];omega)
      let u:=d*det2 p.2 e₂₀
      let v:=d*det2 e₁ p.2
      have hp2_repr : ∀ j : Fin 2,p.2 j= u*e₁ j+v*e₂₀ j:=fun j=>by
        rcases fin2_cases j with rfl|rfl
        · dsimp [u,v,d,det2] at hd2 ⊢;linear_combination -p.2 0*hd2
        · dsimp [u,v,d,det2] at hd2 ⊢;linear_combination -p.2 1*hd2
      have hu_le : u.natAbs≤1:=by
        have : u.natAbs=(det2 p.2 e₂₀).natAbs:=by
          dsimp [u];rw [Int.natAbs_mul];rcases hd1 with h|h <;> simp [d,h]
        rw [this,det2_antisymm,Int.natAbs_neg];omega
      have hv_le : v.natAbs≤1:=by
        have : v.natAbs=(det2 e₁ p.2).natAbs:=by
          dsimp [v];rw [Int.natAbs_mul];rcases hd1 with h|h <;> simp [d,h]
        omega
      by_cases hv0 : v=0
      · left;exact (mul_eq_zero.1 hv0).resolve_left hd_ne
      · by_cases hu0 : u=0
        · right;left
          have h0 : det2 p.2 e₂₀ = 0:=(mul_eq_zero.1 hu0).resolve_left hd_ne
          rw [det2_antisymm];linarith
        · right;right
          have huv : u= v:=by
            by_contra hne_eq
            have huv_neg : u = -v:=by omega
            have hdet_m : det2 (fun j=>e₁ j - e₂₀ j) p.2=0:=by
              have h0:=hp2_repr 0;have h1:=hp2_repr 1
              dsimp [det2];rw [h0,h1,huv_neg];ring
            exact hex_minus p hp hdet_m
          have h0:=hp2_repr 0;have h1:=hp2_repr 1
          dsimp [det2];rw [h0,h1,huv];ring
lemma bonf3_concl {r s : ℕ} (hr : 0< r) (hrs : r< s)
    (H V D : Finset (ZMod r)) (U : Finset (Fin 2→ ZMod r))
    (hH : ∀ g : Fin 2→ ZMod r,g 1∈H→ g∈U)
    (hV : ∀ g : Fin 2→ ZMod r,g 0∈V→ g∈U)
    (hD : ∀ g : Fin 2→ ZMod r,g 0 - g 1∈D→ g∈U)
    {segCard bCard : ℕ} (hsum : segCard+U.card= bCard) (hb_le : bCard≤ s^2)
    (ht_le : segCard≤(s - r)*(H.card+V.card+D.card)) :
    r*bCard≤(2*s - r)*U.card∨3*r^2*bCard≤4*s^2*U.card:=by
  have hquad_fn : ∀ a b c : ℕ,3*(a*b+b*c+c*a)≤(a+b+c)^2:=fun a b c=>by
    have h1 : 3*((a : ℤ)*b+b*c+c*a)≤((a : ℤ)+b+c)^2:=by
      nlinarith [sq_nonneg ((a : ℤ) - b),sq_nonneg ((b : ℤ) - c),sq_nonneg ((c : ℤ) - a)]
    exact_mod_cast h1
  set M:=H.card+V.card+D.card
  by_cases hM : 2*M≤3*r
  · left
    have hbon : M*r≤ U.card+(H.card*V.card+V.card*D.card+D.card*H.card):=
      bonf3 hr H V D U hH hV hD
    have hquad : 3*(H.card*V.card+V.card*D.card+D.card*H.card)≤ M^2:=
      hquad_fn H.card V.card D.card
    have hM2 : 2*M^2≤3*r*M:=by nlinarith
    have h2N : r*M≤2*U.card:=by nlinarith
    have hrt : r*segCard≤2*(s - r)*U.card:=by
      calc r*segCard≤ r*((s - r)*M):=Nat.mul_le_mul_left r ht_le
        _=(s - r)*(r*M):=by ring
        _≤(s - r)*(2*U.card):=Nat.mul_le_mul_left _ h2N
        _=2*(s - r)*U.card:=by ring
    rw [← hsum,mul_add]
    have h2sr : 2*s - r=2*(s - r)+r:=by omega
    rw [h2sr,add_mul]
    omega
  · right
    let M':=(3*r)/2
    have hM'_le : M'≤ H.card+V.card+D.card:=by omega
    let m1:=min H.card M'
    let m2:=min V.card (M' - m1)
    let m3:=M' - m1 - m2
    have hm1 : m1≤ H.card:=min_le_left _ _
    have hm2 : m2≤ V.card:=min_le_left _ _
    have hm3 : m3≤ D.card:=by dsimp [m1,m2,m3];omega
    have hmsum : m1+m2+m3= M':=by dsimp [m1,m2,m3];omega
    rcases Finset.exists_subset_card_eq hm1 with ⟨H',hH'sub,hH'c⟩
    rcases Finset.exists_subset_card_eq hm2 with ⟨V',hV'sub,hV'c⟩
    rcases Finset.exists_subset_card_eq hm3 with ⟨D',hD'sub,hD'c⟩
    have hbon:=bonf3 hr H' V' D' U
      (fun g hg=>hH g (hH'sub hg))
      (fun g hg=>hV g (hV'sub hg))
      (fun g hg=>hD g (hD'sub hg))
    rw [hH'c,hV'c,hD'c,hmsum] at hbon
    have hquad : 3*(m1*m2+m2*m3+m3*m1)≤ M'^2:=by
      rw [← hmsum];exact hquad_fn m1 m2 m3
    have h3N : 3*M'*r≤3*U.card+M'^2:=by nlinarith
    have h4N : 3*r^2≤4*U.card:=by
      rcases Nat.even_or_odd r with ⟨k,rfl⟩|⟨k,rfl⟩
      · have hM'_eq : M'=3*k:=by dsimp [M'];omega
        rw [hM'_eq] at h3N;nlinarith
      · have hM'_eq : M'=3*k+1:=by dsimp [M'];omega
        rw [hM'_eq] at h3N
        have hN_ge : 3*k^2+3*k+1≤ U.card:=by nlinarith
        nlinarith
    calc 3*r^2*bCard≤3*r^2*s^2:=Nat.mul_le_mul_left _ hb_le
      _= s^2*(3*r^2):=by ring
      _≤ s^2*(4*U.card):=Nat.mul_le_mul_left _ h4N
      _=4*s^2*U.card:=by ring
lemma pl_sharp {r s : ℕ} (hr : 0< r) (hrs : r< s) (h2r : s<2*r)
    {B : Finset (Fin 2→ ℤ)} (hB : LatConv2 B) :
    r*N2 s B≤(2*s - r)*N2 r B ∨
    3*r^2*N2 s B≤4*s^2*N2 r B ∨
    nDet r*N2 s B≤ s^2*N2 r B:=by
  have hs : 0< s:=by omega
  rcases planar_peeling hs B.card B rfl hB with ⟨B',hB'sub,hB'conv,hB'inj,hB'card⟩
  have hN2_le : N2 r B'≤ N2 r B:=N2_mono hB'sub
  suffices h : r*B'.card≤(2*s - r)*N2 r B' ∨
      3*r^2*B'.card≤4*s^2*N2 r B' ∨
      nDet r*B'.card≤ s^2*N2 r B' by
    rw [← hB'card]
    rcases h with h1|h2|h3
    · exact Or.inl (le_trans h1 (Nat.mul_le_mul_left _ hN2_le))
    · exact Or.inr (Or.inl (le_trans h2 (Nat.mul_le_mul_left _ hN2_le)))
    · exact Or.inr (Or.inr (le_trans h3 (Nat.mul_le_mul_left _ hN2_le)))
  have hB'_le_s2 : B'.card≤ s^2:=by
    have hcard_eq : B'.card= N2 s B':=by
      dsimp [N2];symm;apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      exact hB'inj x hx y hy fun j=>(dvd_zmod s (x j) (y j)).2 (congrFun hxy j)
    rw [hcard_eq];exact N2_le_sq hs B'
  let modr : (Fin 2→ ℤ)→(Fin 2→ ZMod r):=fun z j=>(z j : ZMod r)
  have hN2_full_done : N2 r B'= r^2→3*r^2*B'.card≤4*s^2*N2 r B':=by
    intro hfull;rw [hfull];nlinarith
  by_cases hfib4 : ∃ c∈B'.image modr,4≤(B'.filter (fun z=>modr z= c)).card
  · rcases hfib4 with ⟨c,_,hc4⟩
    exact Or.inr (Or.inl (hN2_full_done (pl_fib4 hr hs (by omega) hB'conv hB'inj hc4)))
  · push Not at hfib4
    rcases ext_segs hr hs h2r hB'conv hB'inj hfib4 with ⟨Seg,hSeg_card,hSeg_prop,hSeg_fib⟩
    by_cases hdet2 : ∃ p₁∈Seg,∃ p₂∈Seg,2≤(det2 p₁.2 p₂.2).natAbs
    · rcases hdet2 with ⟨⟨x₁,v₁⟩,hp1,⟨x₂,v₂⟩,hp2,hge2⟩
      have h1:=hSeg_prop (x₁,v₁) hp1
      have h2:=hSeg_prop (x₂,v₂) hp2
      rcases exists_unimodular_partner v₁ h1.2.2 with ⟨e₂,hdet1⟩
      have ⟨_,_,hB1_conv,_,hB1_N2,_⟩:=unimodular_transform hB'conv v₁ e₂ x₁ (Or.inl hdet1)
      set φ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
        fun z => ![det2 v₁ e₂ * (e₂ 1*(z 0 - x₁ 0) - e₂ 0*(z 1 - x₁ 1)),
                   det2 v₁ e₂ * (-v₁ 1*(z 0 - x₁ 0)+v₁ 0*(z 1 - x₁ 1))]
      have h00 : (![0,0] : Fin 2→ ℤ)∈B'.image φ :=
        Finset.mem_image.2 ⟨x₁,h1.1,by ext j;rcases fin2_cases j with rfl|rfl <;> simp [φ]⟩
      have hr0 : (![(r : ℤ),0] : Fin 2→ ℤ)∈B'.image φ := by
        refine Finset.mem_image.2 ⟨![x₁ 0+(r : ℤ)*v₁ 0,x₁ 1+(r : ℤ)*v₁ 1],h1.2.1,?_⟩
        ext j;rcases fin2_cases j with rfl|rfl
        · dsimp [φ];rw [hdet1,one_mul];dsimp [det2] at hdet1;linear_combination (r : ℤ)*hdet1
        · dsimp [φ];ring
      let q₁ := φ x₂
      let q₂ := φ ![x₂ 0+(r : ℤ)*v₂ 0,x₂ 1+(r : ℤ)*v₂ 1]
      have hq1_mem : (![q₁ 0,q₁ 1] : Fin 2→ ℤ)∈B'.image φ := by
        have hq1_eq : (![q₁ 0,q₁ 1] : Fin 2→ ℤ) = φ x₂ := by ext j;rcases fin2_cases j with rfl|rfl <;> rfl
        rw [hq1_eq];exact Finset.mem_image_of_mem φ h2.1
      have hq2_mem : (![q₂ 0,q₂ 1] : Fin 2→ ℤ)∈B'.image φ := by
        have hq2_eq : (![q₂ 0,q₂ 1] : Fin 2→ ℤ) = φ ![x₂ 0+(r : ℤ)*v₂ 0,x₂ 1+(r : ℤ)*v₂ 1]:=by
          ext j;rcases fin2_cases j with rfl|rfl <;> rfl
        rw [hq2_eq];exact Finset.mem_image_of_mem φ h2.2.1
      have hdiff_y : q₂ 1 - q₁ 1=(r : ℤ)*det2 v₁ v₂ := by
        dsimp [q₁,q₂,φ];rw [hdet1];dsimp [det2];ring
      have hspan : 2*r≤(q₂ 1 - q₁ 1).natAbs:=by
        rw [hdiff_y,Int.natAbs_mul];simp only [Int.natAbs_natCast];nlinarith
      have hndet : nDet r≤ N2 r B':=by
        rw [← hB1_N2 r]
        exact N2_nDet hr hB1_conv h00 hr0 hq1_mem hq2_mem hspan
      exact Or.inr (Or.inr (by nlinarith))
    ·
      push Not at hdet2
      by_cases hSeg_empty : Seg = ∅
      · left;rw [hSeg_empty,Finset.card_empty,zero_add] at hSeg_card
        have hr_le : r≤2*s - r:=by omega
        rw [← hSeg_card];exact Nat.mul_le_mul_right _ hr_le
      · rcases Finset.nonempty_iff_ne_empty.2 hSeg_empty with ⟨⟨x₀,e₁⟩,hp0⟩
        rcases dir3_bas Seg hp0 (fun p hp=>(hSeg_prop p hp).2.2) hdet2 with ⟨e₂,hdet_e12,h3dir⟩
        have ⟨hψφ,hφψ,hB1_conv,hB1_card,hB1_N2,hB1_inj_fn⟩:=
          unimodular_transform hB'conv e₁ e₂ 0 hdet_e12
        have hB1_inj:=hB1_inj_fn s hB'inj
        set d : ℤ:=det2 e₁ e₂
        set φ : (Fin 2→ ℤ)→(Fin 2→ ℤ):=
          fun z => ![d*(e₂ 1*(z 0 - 0) - e₂ 0*(z 1 - 0)),
                     d*(-e₁ 1*(z 0 - 0)+e₁ 0*(z 1 - 0))]
        set B₁ := B'.image φ
        have hd2 : d*d=1:=by rcases hdet_e12 with h|h <;> simp [d,h]
        have hψ_eq : ∀ z : Fin 2→ ℤ,
            ![φ z 0*e₁ 0 + φ z 1*e₂ 0,φ z 0*e₁ 1 + φ z 1*e₂ 1]= z:=fun z=>by
          simpa [φ,d] using hψφ z
        have hφ_add : ∀ (x v : Fin 2→ ℤ),
            φ ![x 0+(r : ℤ)*v 0,x 1+(r : ℤ)*v 1] =
            ![φ x 0+(r : ℤ) * φ v 0,φ x 1+(r : ℤ) * φ v 1]:=fun x v=>by
          ext j;rcases fin2_cases j with rfl|rfl <;> (dsimp [φ];ring)
        let Seg1:=Seg.filter (fun p=>det2 e₁ p.2=0)
        let Seg2:=Seg.filter (fun p=>det2 e₁ p.2≠0∧det2 e₂ p.2=0)
        let Seg3:=Seg.filter (fun p=>det2 e₁ p.2≠0∧det2 e₂ p.2≠0)
        have hSeg_union : Seg.card≤ Seg1.card+Seg2.card+Seg3.card:=by
          have hsub : Seg⊆Seg1∪(Seg2∪Seg3):=by
            intro p hp
            by_cases h1 : det2 e₁ p.2=0
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp,h1⟩)
            · by_cases h2 : det2 e₂ p.2=0
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp,h1,h2⟩))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp,h1,h2⟩))
          calc Seg.card≤(Seg1∪(Seg2∪Seg3)).card:=Finset.card_le_card hsub
            _≤ Seg1.card+(Seg2∪Seg3).card:=Finset.card_union_le _ _
            _≤ Seg1.card+(Seg2.card+Seg3.card):=Nat.add_le_add_left (Finset.card_union_le _ _) _
            _= Seg1.card+Seg2.card+Seg3.card:=by omega
        have hφ_dir1 : ∀ p∈Seg1,φ p.2 = ![1,0]∨φ p.2 = ![-1,0]:=by
          intro p hp
          have h0:=(Finset.mem_filter.1 hp).2
          have hp_prim:=(hSeg_prop p (Finset.mem_filter.1 hp).1).2.2
          have hφ1 : φ p.2 1=0:=by dsimp [φ];dsimp [det2] at h0;linear_combination d*h0
          have hψ_p:=hψ_eq p.2
          have hdiv0 : φ p.2 0∣p.2 0:=⟨e₁ 0,by have := congrFun hψ_p 0;simp [hφ1] at this;linarith⟩
          have hdiv1 : φ p.2 0∣p.2 1:=⟨e₁ 1,by have := congrFun hψ_p 1;simp [hφ1] at this;linarith⟩
          have hgcd_dvd : (φ p.2 0).natAbs∣Nat.gcd (p.2 0).natAbs (p.2 1).natAbs:=
            Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 hdiv0) (Int.natAbs_dvd_natAbs.2 hdiv1)
          rw [hp_prim] at hgcd_dvd
          have habs1 : (φ p.2 0).natAbs=1:=Nat.eq_one_of_dvd_one hgcd_dvd
          have hpm : φ p.2 0=1∨φ p.2 0 = -1:=by omega
          rcases hpm with h|h
          · left;ext j;rcases fin2_cases j with rfl|rfl;exact h;exact hφ1
          · right;ext j;rcases fin2_cases j with rfl|rfl;exact h;exact hφ1
        have hφ_dir2 : ∀ p∈Seg2,φ p.2 = ![0,1]∨φ p.2 = ![0,-1]:=by
          intro p hp
          have h0:=(Finset.mem_filter.1 hp).2.2
          have hp_prim:=(hSeg_prop p (Finset.mem_filter.1 hp).1).2.2
          have hφ0 : φ p.2 0=0:=by dsimp [φ];dsimp [det2] at h0;linear_combination -d*h0
          have hψ_p:=hψ_eq p.2
          have hdiv0 : φ p.2 1∣p.2 0:=⟨e₂ 0,by have := congrFun hψ_p 0;simp [hφ0] at this;linarith⟩
          have hdiv1 : φ p.2 1∣p.2 1:=⟨e₂ 1,by have := congrFun hψ_p 1;simp [hφ0] at this;linarith⟩
          have hgcd_dvd : (φ p.2 1).natAbs∣Nat.gcd (p.2 0).natAbs (p.2 1).natAbs:=
            Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 hdiv0) (Int.natAbs_dvd_natAbs.2 hdiv1)
          rw [hp_prim] at hgcd_dvd
          have habs1 : (φ p.2 1).natAbs=1:=Nat.eq_one_of_dvd_one hgcd_dvd
          have hpm : φ p.2 1=1∨φ p.2 1 = -1:=by omega
          rcases hpm with h|h
          · left;ext j;rcases fin2_cases j with rfl|rfl;exact hφ0;exact h
          · right;ext j;rcases fin2_cases j with rfl|rfl;exact hφ0;exact h
        have hφ_dir3 : ∀ p∈Seg3,φ p.2 = ![1,1]∨φ p.2 = ![-1,-1]:=by
          intro p hp
          have hpS:=(Finset.mem_filter.1 hp).1
          have h1:=(Finset.mem_filter.1 hp).2.1
          have h2:=(Finset.mem_filter.1 hp).2.2
          have h0 : det2 (fun j=>e₁ j+e₂ j) p.2=0:=
            ((h3dir p hpS).resolve_left h1).resolve_left h2
          have hp_prim:=(hSeg_prop p hpS).2.2
          have heq01 : φ p.2 0 = φ p.2 1:=by
            dsimp [φ];dsimp [det2] at h0;linear_combination -d*h0
          have hψ_p:=hψ_eq p.2
          have hdiv0 : φ p.2 0∣p.2 0:=⟨e₁ 0+e₂ 0,by
            have h0':=congrFun hψ_p 0
            simp only [Matrix.cons_val_zero] at h0'
            rw [← heq01] at h0';linarith⟩
          have hdiv1 : φ p.2 0∣p.2 1:=⟨e₁ 1+e₂ 1,by
            have h1':=congrFun hψ_p 1
            simp only [Matrix.cons_val_one,Matrix.cons_val_zero] at h1'
            rw [← heq01] at h1';linarith⟩
          have hgcd_dvd : (φ p.2 0).natAbs∣Nat.gcd (p.2 0).natAbs (p.2 1).natAbs:=
            Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 hdiv0) (Int.natAbs_dvd_natAbs.2 hdiv1)
          rw [hp_prim] at hgcd_dvd
          have habs1 : (φ p.2 0).natAbs=1:=Nat.eq_one_of_dvd_one hgcd_dvd
          have hpm : φ p.2 0=1∨φ p.2 0 = -1:=by omega
          rcases hpm with h|h
          · left;ext j;rcases fin2_cases j with rfl|rfl;exact h;rw [← heq01,h];rfl
          · right;ext j;rcases fin2_cases j with rfl|rfl;exact h;rw [← heq01,h];rfl
        have hmodr_φ_inj : ∀ x y : Fin 2→ ℤ,modr (φ x)= modr (φ y)→ modr x= modr y:=by
          intro x y hxy;ext j
          rw [← dvd_zmod r]
          have hd0 : (r : ℤ)∣φ x 0 - φ y 0:=(dvd_zmod r _ _).2 (congrFun hxy 0)
          have hd1 : (r : ℤ)∣φ x 1 - φ y 1:=(dvd_zmod r _ _).2 (congrFun hxy 1)
          rcases hd0 with ⟨k0,hk0⟩;rcases hd1 with ⟨k1,hk1⟩
          have hx_eq:=congrFun (hψ_eq x) j;have hy_eq:=congrFun (hψ_eq y) j
          rcases fin2_cases j with rfl|rfl
          · exact ⟨k0*e₁ 0+k1*e₂ 0,by simp at hx_eq hy_eq;linear_combination e₁ 0*hk0+e₂ 0*hk1 - hx_eq+hy_eq⟩
          · exact ⟨k0*e₁ 1+k1*e₂ 1,by simp at hx_eq hy_eq;linear_combination e₁ 1*hk0+e₂ 1*hk1 - hx_eq+hy_eq⟩
        let S1:=Seg1.image (fun p => φ p.1)
        let S2:=Seg2.image (fun p => φ p.1)
        let S3:=Seg3.image (fun p => φ p.1)
        have hS1_inj_all : Set.InjOn (fun p : (Fin 2→ ℤ)×(Fin 2→ ℤ)=>modr (φ p.1)) (Seg1 : Set _):=by
          intro p₁ hp1 p₂ hp2 heq
          by_contra hne
          have hdet:=hSeg_fib p₁ (Finset.mem_filter.1 hp1).1 p₂ (Finset.mem_filter.1 hp2).1 hne
            (hmodr_φ_inj p₁.1 p₂.1 heq)
          have hdir1:=hφ_dir1 p₁ hp1;have hdir2:=hφ_dir1 p₂ hp2
          have hdet_φ : det2 (φ p₁.2) (φ p₂.2)= d*det2 p₁.2 p₂.2:=by
            dsimp only [φ,det2,Matrix.cons_val_zero,Matrix.cons_val_one]
            have : (d*(e₂ 1*(p₁.2 0 - 0) - e₂ 0*(p₁.2 1 - 0)))*(d*(-e₁ 1*(p₂.2 0 - 0)+e₁ 0*(p₂.2 1 - 0))) -
                (d*(-e₁ 1*(p₁.2 0 - 0)+e₁ 0*(p₁.2 1 - 0)))*(d*(e₂ 1*(p₂.2 0 - 0) - e₂ 0*(p₂.2 1 - 0))) =
                (d*d)*((e₁ 0*e₂ 1 - e₁ 1*e₂ 0)*(p₁.2 0*p₂.2 1 - p₁.2 1*p₂.2 0)):=by ring
            rw [this,hd2,one_mul];rfl
          have h0 : det2 (φ p₁.2) (φ p₂.2)=0:=by rcases hdir1 with h1|h1 <;> rcases hdir2 with h2|h2 <;> simp [h1,h2,det2]
          rw [h0] at hdet_φ
          rcases mul_eq_zero.1 hdet_φ.symm with hd0|hdet0
          · rcases hdet_e12 with h|h <;> (rw [h] at hd0;norm_num at hd0)
          · exact hdet hdet0
        have hS2_inj_all : Set.InjOn (fun p : (Fin 2→ ℤ)×(Fin 2→ ℤ)=>modr (φ p.1)) (Seg2 : Set _):=by
          intro p₁ hp1 p₂ hp2 heq
          by_contra hne
          have hdet:=hSeg_fib p₁ (Finset.mem_filter.1 hp1).1 p₂ (Finset.mem_filter.1 hp2).1 hne
            (hmodr_φ_inj p₁.1 p₂.1 heq)
          have hdir1:=hφ_dir2 p₁ hp1;have hdir2:=hφ_dir2 p₂ hp2
          have hdet_φ : det2 (φ p₁.2) (φ p₂.2)= d*det2 p₁.2 p₂.2:=by
            dsimp only [φ,det2,Matrix.cons_val_zero,Matrix.cons_val_one]
            have : (d*(e₂ 1*(p₁.2 0 - 0) - e₂ 0*(p₁.2 1 - 0)))*(d*(-e₁ 1*(p₂.2 0 - 0)+e₁ 0*(p₂.2 1 - 0))) -
                (d*(-e₁ 1*(p₁.2 0 - 0)+e₁ 0*(p₁.2 1 - 0)))*(d*(e₂ 1*(p₂.2 0 - 0) - e₂ 0*(p₂.2 1 - 0))) =
                (d*d)*((e₁ 0*e₂ 1 - e₁ 1*e₂ 0)*(p₁.2 0*p₂.2 1 - p₁.2 1*p₂.2 0)):=by ring
            rw [this,hd2,one_mul];rfl
          have h0 : det2 (φ p₁.2) (φ p₂.2)=0:=by rcases hdir1 with h1|h1 <;> rcases hdir2 with h2|h2 <;> simp [h1,h2,det2]
          rw [h0] at hdet_φ
          rcases mul_eq_zero.1 hdet_φ.symm with hd0|hdet0
          · rcases hdet_e12 with h|h <;> (rw [h] at hd0;norm_num at hd0)
          · exact hdet hdet0
        have hS3_inj_all : Set.InjOn (fun p : (Fin 2→ ℤ)×(Fin 2→ ℤ)=>modr (φ p.1)) (Seg3 : Set _):=by
          intro p₁ hp1 p₂ hp2 heq
          by_contra hne
          have hdet:=hSeg_fib p₁ (Finset.mem_filter.1 hp1).1 p₂ (Finset.mem_filter.1 hp2).1 hne
            (hmodr_φ_inj p₁.1 p₂.1 heq)
          have hdir1:=hφ_dir3 p₁ hp1;have hdir2:=hφ_dir3 p₂ hp2
          have hdet_φ : det2 (φ p₁.2) (φ p₂.2)= d*det2 p₁.2 p₂.2:=by
            dsimp only [φ,det2,Matrix.cons_val_zero,Matrix.cons_val_one]
            have : (d*(e₂ 1*(p₁.2 0 - 0) - e₂ 0*(p₁.2 1 - 0)))*(d*(-e₁ 1*(p₂.2 0 - 0)+e₁ 0*(p₂.2 1 - 0))) -
                (d*(-e₁ 1*(p₁.2 0 - 0)+e₁ 0*(p₁.2 1 - 0)))*(d*(e₂ 1*(p₂.2 0 - 0) - e₂ 0*(p₂.2 1 - 0))) =
                (d*d)*((e₁ 0*e₂ 1 - e₁ 1*e₂ 0)*(p₁.2 0*p₂.2 1 - p₁.2 1*p₂.2 0)):=by ring
            rw [this,hd2,one_mul];rfl
          have h0 : det2 (φ p₁.2) (φ p₂.2)=0:=by rcases hdir1 with h1|h1 <;> rcases hdir2 with h2|h2 <;> simp [h1,h2,det2]
          rw [h0] at hdet_φ
          rcases mul_eq_zero.1 hdet_φ.symm with hd0|hdet0
          · rcases hdet_e12 with h|h <;> (rw [h] at hd0;norm_num at hd0)
          · exact hdet hdet0
        have hS1_card : S1.card= Seg1.card:=
          Finset.card_image_of_injOn (fun a ha b hb hab=>hS1_inj_all ha hb (congrArg modr hab))
        have hS2_card : S2.card= Seg2.card:=
          Finset.card_image_of_injOn (fun a ha b hb hab=>hS2_inj_all ha hb (congrArg modr hab))
        have hS3_card : S3.card= Seg3.card:=
          Finset.card_image_of_injOn (fun a ha b hb hab=>hS3_inj_all ha hb (congrArg modr hab))
        have ⟨hH_cov,hH_bd⟩:=horiz1 hr hrs hB1_conv hB1_inj
          (S_dir:=S1)
          (fun x hx=>by rcases Finset.mem_image.1 hx with ⟨p,hp,rfl⟩;exact Finset.mem_image_of_mem _ (hSeg_prop p (Finset.mem_filter.1 hp).1).1)
          (fun x hx y hy hxy=>by
            rcases Finset.mem_image.1 hx with ⟨p₁,hp1,rfl⟩
            rcases Finset.mem_image.1 hy with ⟨p₂,hp2,rfl⟩
            rw [hS1_inj_all hp1 hp2 hxy])
          (fun x hx=>by
            rcases Finset.mem_image.1 hx with ⟨p,hp,rfl⟩
            have hmem:=Finset.mem_image_of_mem φ (hSeg_prop p (Finset.mem_filter.1 hp).1).2.1
            rw [hφ_add] at hmem
            rcases hφ_dir1 p hp with h1|h1
            · left
              have heq : (![φ p.1 0+(r : ℤ),φ p.1 1] : Fin 2→ ℤ) = ![φ p.1 0+(r : ℤ) * φ p.2 0,φ p.1 1+(r : ℤ) * φ p.2 1]:=by
                ext j;rcases fin2_cases j with rfl|rfl <;> simp [h1]
              rwa [heq]
            · right
              have heq : (![φ p.1 0 - (r : ℤ),φ p.1 1] : Fin 2→ ℤ) = ![φ p.1 0+(r : ℤ) * φ p.2 0,φ p.1 1+(r : ℤ) * φ p.2 1]:=by
                ext j;rcases fin2_cases j with rfl|rfl <;> simp [h1,sub_eq_add_neg]
              rwa [heq])
        have ⟨_,_,hB2_conv,_,hB2_N2,hB2_inj_fn⟩:=
          unimodular_transform hB1_conv ![0,1] ![1,0] 0 (Or.inr (by decide))
        let sw : (Fin 2→ ℤ)→(Fin 2→ ℤ):=fun z => ![z 1,z 0]
        have hsw_eq : (fun z : Fin 2→ ℤ=>
            ![det2 ![0,1] ![1,0]*((![1,0] : Fin 2→ ℤ) 1*(z 0 - (0 : Fin 2→ ℤ) 0) - (![1,0] : Fin 2→ ℤ) 0*(z 1 - (0 : Fin 2→ ℤ) 1)),
              det2 ![0,1] ![1,0]*(-(![0,1] : Fin 2→ ℤ) 1*(z 0 - (0 : Fin 2→ ℤ) 0)+(![0,1] : Fin 2→ ℤ) 0*(z 1 - (0 : Fin 2→ ℤ) 1))])= sw:=by
          funext z;ext j;rcases fin2_cases j with rfl|rfl <;> simp [sw,det2]
        rw [hsw_eq] at hB2_conv hB2_N2 hB2_inj_fn
        have ⟨hV_cov',hV_bd⟩:=horiz1 hr hrs hB2_conv (hB2_inj_fn s hB1_inj)
          (S_dir:=S2.image sw)
          (fun x hx=>by
            rcases Finset.mem_image.1 hx with ⟨y,hy,rfl⟩
            rcases Finset.mem_image.1 hy with ⟨p,hp,rfl⟩
            exact Finset.mem_image_of_mem sw (Finset.mem_image_of_mem φ (hSeg_prop p (Finset.mem_filter.1 hp).1).1))
          (fun x hx y hy hxy=>by
            rcases Finset.mem_image.1 hx with ⟨a,ha,rfl⟩
            rcases Finset.mem_image.1 hy with ⟨b,hb,rfl⟩
            rcases Finset.mem_image.1 ha with ⟨p₁,hp1,rfl⟩
            rcases Finset.mem_image.1 hb with ⟨p₂,hp2,rfl⟩
            have hmod' : modr (φ p₁.1)= modr (φ p₂.1):=by
              ext j;rcases fin2_cases j with rfl|rfl
              · exact congrFun hxy 1
              · exact congrFun hxy 0
            rw [hS2_inj_all hp1 hp2 hmod'])
          (fun x hx=>by
            rcases Finset.mem_image.1 hx with ⟨y,hy,rfl⟩
            rcases Finset.mem_image.1 hy with ⟨p,hp,rfl⟩
            have hmem:=Finset.mem_image_of_mem sw (Finset.mem_image_of_mem φ (hSeg_prop p (Finset.mem_filter.1 hp).1).2.1)
            rw [hφ_add] at hmem
            rcases hφ_dir2 p hp with h2|h2
            · left
              have heq : (![sw (φ p.1) 0+(r : ℤ),sw (φ p.1) 1] : Fin 2→ ℤ)= sw ![φ p.1 0+(r : ℤ) * φ p.2 0,φ p.1 1+(r : ℤ) * φ p.2 1]:=by
                ext j;rcases fin2_cases j with rfl|rfl <;> simp [sw,h2]
              rwa [heq]
            · right
              have heq : (![sw (φ p.1) 0 - (r : ℤ),sw (φ p.1) 1] : Fin 2→ ℤ)= sw ![φ p.1 0+(r : ℤ) * φ p.2 0,φ p.1 1+(r : ℤ) * φ p.2 1]:=by
                ext j;rcases fin2_cases j with rfl|rfl <;> simp [sw,h2,sub_eq_add_neg]
              rwa [heq])
        have ⟨_,_,hB3_conv,_,hB3_N2,hB3_inj_fn⟩:=
          unimodular_transform hB1_conv ![1,1] ![1,0] 0 (Or.inr (by decide))
        let sh : (Fin 2→ ℤ)→(Fin 2→ ℤ):=fun z => ![z 1,z 0 - z 1]
        have hsh_eq : (fun z : Fin 2→ ℤ=>
            ![det2 ![1,1] ![1,0]*((![1,0] : Fin 2→ ℤ) 1*(z 0 - (0 : Fin 2→ ℤ) 0) - (![1,0] : Fin 2→ ℤ) 0*(z 1 - (0 : Fin 2→ ℤ) 1)),
              det2 ![1,1] ![1,0]*(-(![1,1] : Fin 2→ ℤ) 1*(z 0 - (0 : Fin 2→ ℤ) 0)+(![1,1] : Fin 2→ ℤ) 0*(z 1 - (0 : Fin 2→ ℤ) 1))])= sh:=by
          funext z;ext j;rcases fin2_cases j with rfl|rfl <;> (simp [sh,det2];try ring)
        rw [hsh_eq] at hB3_conv hB3_N2 hB3_inj_fn
        have ⟨hD_cov',hD_bd⟩:=horiz1 hr hrs hB3_conv (hB3_inj_fn s hB1_inj)
          (S_dir:=S3.image sh)
          (fun x hx=>by
            rcases Finset.mem_image.1 hx with ⟨y,hy,rfl⟩
            rcases Finset.mem_image.1 hy with ⟨p,hp,rfl⟩
            exact Finset.mem_image_of_mem sh (Finset.mem_image_of_mem φ (hSeg_prop p (Finset.mem_filter.1 hp).1).1))
          (fun x hx y hy hxy=>by
            rcases Finset.mem_image.1 hx with ⟨a,ha,rfl⟩
            rcases Finset.mem_image.1 hy with ⟨b,hb,rfl⟩
            rcases Finset.mem_image.1 ha with ⟨p₁,hp1,rfl⟩
            rcases Finset.mem_image.1 hb with ⟨p₂,hp2,rfl⟩
            have hmod' : modr (φ p₁.1)= modr (φ p₂.1):=by
              have h0:=congrFun hxy 0;have h1:=congrFun hxy 1
              simp only [sh,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_sub] at h0 h1
              ext j;rcases fin2_cases j with rfl|rfl
              · dsimp [modr];linear_combination h1+h0
              · exact h0
            rw [hS3_inj_all hp1 hp2 hmod'])
          (fun x hx=>by
            rcases Finset.mem_image.1 hx with ⟨y,hy,rfl⟩
            rcases Finset.mem_image.1 hy with ⟨p,hp,rfl⟩
            have hmem:=Finset.mem_image_of_mem sh (Finset.mem_image_of_mem φ (hSeg_prop p (Finset.mem_filter.1 hp).1).2.1)
            rw [hφ_add] at hmem
            rcases hφ_dir3 p hp with h3|h3
            · left
              have heq : (![sh (φ p.1) 0+(r : ℤ),sh (φ p.1) 1] : Fin 2→ ℤ)= sh ![φ p.1 0+(r : ℤ) * φ p.2 0,φ p.1 1+(r : ℤ) * φ p.2 1]:=by
                ext j;rcases fin2_cases j with rfl|rfl <;> (simp [sh,h3];try ring)
              rwa [heq]
            · right
              have heq : (![sh (φ p.1) 0 - (r : ℤ),sh (φ p.1) 1] : Fin 2→ ℤ)= sh ![φ p.1 0+(r : ℤ) * φ p.2 0,φ p.1 1+(r : ℤ) * φ p.2 1]:=by
                ext j;rcases fin2_cases j with rfl|rfl <;> (simp [sh,h3];try ring)
              rwa [heq])
        rcases hH_bd with hfull1|hbd1
        · exact Or.inr (Or.inl (hN2_full_done (by rw [← hB1_N2 r,hfull1])))
        rcases hV_bd with hfull2|hbd2
        · exact Or.inr (Or.inl (hN2_full_done (by rw [← hB1_N2 r,← hB2_N2 r,hfull2])))
        rcases hD_bd with hfull3|hbd3
        · exact Or.inr (Or.inl (hN2_full_done (by rw [← hB1_N2 r,← hB3_N2 r,hfull3])))
        let H:=S1.image (fun x=>(x 1 : ZMod r))
        let V:=(S2.image sw).image (fun x=>(x 1 : ZMod r))
        let D:=(S3.image sh).image (fun x=>(x 1 : ZMod r))
        let U:=B₁.image modr
        have hU_card : U.card= N2 r B':=by rw [← hB1_N2 r];rfl
        have hV_cov : ∀ g : Fin 2→ ZMod r,g 0∈V→ g∈U:=by
          intro g hgV
          rcases Finset.mem_image.1 (hV_cov' ![g 1,g 0] hgV) with ⟨w,hwB2,hwg⟩
          rcases Finset.mem_image.1 hwB2 with ⟨z,hzB1,rfl⟩
          refine Finset.mem_image.2 ⟨z,hzB1,?_⟩
          ext j;rcases fin2_cases j with rfl|rfl
          · exact congrFun hwg 1
          · exact congrFun hwg 0
        have hD_cov : ∀ g : Fin 2→ ZMod r,g 0 - g 1∈D→ g∈U:=by
          intro g hgD
          rcases Finset.mem_image.1 (hD_cov' ![g 1,g 0 - g 1] hgD) with ⟨w,hwB3,hwg⟩
          rcases Finset.mem_image.1 hwB3 with ⟨z,hzB1,rfl⟩
          refine Finset.mem_image.2 ⟨z,hzB1,?_⟩
          have h0:=congrFun hwg 0;have h1:=congrFun hwg 1
          simp only [sh,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_sub] at h0 h1
          ext j;rcases fin2_cases j with rfl|rfl
          · dsimp [modr];linear_combination h1+h0
          · exact h0
        have hsw_inj : Function.Injective sw:=fun a b h=>by
          ext j;rcases fin2_cases j with rfl|rfl;exact congrFun h 1;exact congrFun h 0
        have hsh_inj : Function.Injective sh:=fun a b h=>by
          have h0:=congrFun h 0;have h1:=congrFun h 1
          simp only [sh,Matrix.cons_val_zero,Matrix.cons_val_one] at h0 h1
          ext j;rcases fin2_cases j with rfl|rfl;linarith;exact h0
        rw [Finset.card_image_of_injective _ hsw_inj,hS2_card] at hbd2
        rw [Finset.card_image_of_injective _ hsh_inj,hS3_card] at hbd3
        rw [hS1_card] at hbd1
        have ht_le : Seg.card≤(s - r)*(H.card+V.card+D.card):=by
          calc Seg.card≤ Seg1.card+Seg2.card+Seg3.card:=hSeg_union
            _≤(s - r)*H.card+(s - r)*V.card+(s - r)*D.card:=
              add_le_add (add_le_add hbd1 hbd2) hbd3
            _=(s - r)*(H.card+V.card+D.card):=by ring
        have hconcl:=bonf3_concl hr hrs H V D U hH_cov hV_cov hD_cov
          (by rw [hU_card];exact hSeg_card) hB'_le_s2 ht_le
        rw [hU_card] at hconcl
        rcases hconcl with h1|h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
end OMA.P.Planar
namespace OMA.P
open scoped BigOperators Pointwise
open Set MeasureTheory OMA.S_arxiv_2603_00007 OMA.R_arxiv_2603_00007_R1 OMA.R_arxiv_2603_00007_R1_H2_R1
lemma sum_odd_Ico (m : ℕ) : ∑ j∈Finset.Ico 1 (m+1),(2*j - 1)= m^2:=by
  induction m with
  | zero=>simp
  | succ k ih=>
    have hsplit : Finset.Ico 1 (k+1+1)= insert (k+1) (Finset.Ico 1 (k+1)):=by
      ext j;simp only [Finset.mem_Ico,Finset.mem_insert];omega
    rw [hsplit,Finset.sum_insert (by simp),ih]
    have : 2*(k+1) - 1=2*k+1:=by omega
    rw [this];ring
lemma nDet_2_3 {r : ℕ} (hr : 0< r) : 2*r^2≤3*Planar.nDet r:=by
  dsimp [Planar.nDet]
  let m:=r/2
  have hm_le : m+1≤ r∨r=1:=by omega
  rcases hm_le with hmr|rfl
  · have hsplit : Finset.Ico 1 r= Finset.Ico 1 (m+1)∪Finset.Ico (m+1) r:=by
      ext j;simp only [Finset.mem_Ico,Finset.mem_union];omega
    have hdisj : Disjoint (Finset.Ico 1 (m+1)) (Finset.Ico (m+1) r):=by
      rw [Finset.disjoint_left];intro j h1 h2;simp only [Finset.mem_Ico] at h1 h2;omega
    rw [hsplit,Finset.sum_union hdisj]
    have h1 : ∑ j∈Finset.Ico 1 (m+1),min (r - 1) (2*j - 1)= m^2:=by
      rw [← sum_odd_Ico m]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact min_eq_right (by omega)
    have h2 : ∑ j∈Finset.Ico (m+1) r,min (r - 1) (2*j - 1)=(r - 1 - m)*(r - 1):=by
      calc ∑ j∈Finset.Ico (m+1) r,min (r - 1) (2*j - 1)
          = ∑ _j∈Finset.Ico (m+1) r,(r - 1):=by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_Ico] at hj
            exact min_eq_left (by omega)
        _=(Finset.Ico (m+1) r).card*(r - 1):=by simp [Finset.sum_const]
        _=(r - 1 - m)*(r - 1):=by simp only [Nat.card_Ico];congr 1;omega
    rw [h1,h2]
    rcases Nat.even_or_odd r with ⟨k,rfl⟩|⟨k,rfl⟩
    · have hm : m= k:=by dsimp [m];omega
      have hsub1 : k+k - 1 - k= k - 1:=by omega
      have hsub2 : k+k - 1=2*k - 1:=by omega
      rw [hm,hsub1,hsub2]
      have hk1 : 1≤ k:=by omega
      have hk21 : 1≤2*k:=by omega
      zify [hk1,hk21]
      nlinarith [sq_nonneg (2*(k : ℤ) - 3)]
    · have hm : m= k:=by dsimp [m];omega
      have hsub1 : 2*k+1 - 1 - k= k:=by omega
      have hsub2 : 2*k+1 - 1=2*k:=by omega
      rw [hm,hsub1,hsub2]
      nlinarith
  · decide
lemma nDet_pos {r : ℕ} (hr : 0< r) : 0< Planar.nDet r:=by
  have := nDet_2_3 hr;nlinarith
lemma nDet_le_sq {r : ℕ} (hr : 0< r) : Planar.nDet r≤ r^2:=by
  dsimp [Planar.nDet]
  calc r + ∑ j∈Finset.Ico 1 r,min (r - 1) (2*j - 1)
      ≤ r + ∑ _j∈Finset.Ico 1 r,(r - 1):=
        Nat.add_le_add_left (Finset.sum_le_sum fun _ _=>min_le_left _ _) r
    _= r+(r - 1)*(r - 1):=by simp [Finset.sum_const,Nat.card_Ico]
    _≤ r^2:=by
        have h1 : 1≤ r:=hr
        zify [h1];nlinarith
lemma pl_3_2 {r s : ℕ} (hr : 0< r) (hrs : r≤ s)
    {B : Finset (Fin 2→ ℤ)} (hB : Planar.LatConv2 B) :
    2*r^2*Planar.N2 s B≤3*s^2*Planar.N2 r B:=by
  by_cases hEq : s= r
  · subst hEq;nlinarith
  · by_cases hlt2 : s<2*r
    · rcases Planar.pl_sharp hr (by omega) hlt2 hB with h1|h2|h3
      · have hsr : r*(2*s - r)≤ s^2:=by
          have : (r : ℤ)*(2*(s : ℤ) - (r : ℤ))≤(s : ℤ)^2:=by nlinarith [sq_nonneg ((s : ℤ) - r)]
          have hcast : ((2*s - r : ℕ) : ℤ)=2*(s : ℤ) - (r : ℤ):=by omega
          zify;rw [hcast];exact this
        have hmul : 2*r^2*Planar.N2 s B≤2*r*(2*s - r)*Planar.N2 r B:=by
          calc 2*r^2*Planar.N2 s B=2*r*(r*Planar.N2 s B):=by ring
            _≤2*r*((2*s - r)*Planar.N2 r B):=Nat.mul_le_mul_left _ h1
            _=2*r*(2*s - r)*Planar.N2 r B:=by ring
        nlinarith
      · nlinarith
      · have hnd:=nDet_2_3 hr
        have hmul : 2*r^2*Planar.N2 s B≤3*Planar.nDet r*Planar.N2 s B:=
          Nat.mul_le_mul_right _ hnd
        have hmul2 : 3*(Planar.nDet r*Planar.N2 s B)≤3*(s^2*Planar.N2 r B):=
          Nat.mul_le_mul_left 3 h3
        linarith
    · by_cases h34 : 3*r< s∧s<4*r
      · have h1:=Planar.pl_34 hr h34.1 h34.2 hB
        have hmax : max (12*r^2) (s^2)*2≤3*s^2:=by
          rcases max_choice (12*r^2) (s^2) with h|h <;> rw [h] <;> nlinarith
        have hmul : 2*(r^2*Planar.N2 s B)≤(max (12*r^2) (s^2)*2)*Planar.N2 r B:=by
          nlinarith
        nlinarith
      · have hchain:=Planar.pl_ge2r hr hB s (by omega)
        nlinarith
def maxFrac (p q : ℕ×ℕ) : ℕ×ℕ:=
  if q.1*p.2≤ p.1*q.2 then p else q
def pMult (r s : ℕ) : ℕ×ℕ:=
  if s= r then (1,1)
  else if s%r=0 then ((s/r)^2,1)
  else if (2*r≤ s∧s≤3*r)∨4*r≤ s then (s^2,r^2)
  else if 3*r< s∧s<4*r then
    if s^2≤12*r^2 then (12,1) else (s^2,r^2)
  else
    let c1 : ℕ×ℕ:=if s^2≤3*r^2 then (3,1) else (s^2,r^2)
    let c2 : ℕ×ℕ:=maxFrac (maxFrac (2*s - r,r) (4*s^2,3*r^2)) (s^2,Planar.nDet r)
    if c1.1*c2.2≤ c2.1*c1.2 then c1 else c2
lemma maxFrac_pos {p q : ℕ×ℕ} (hp : 0< p.2) (hq : 0< q.2) : 0<(maxFrac p q).2:=by
  dsimp [maxFrac];split_ifs <;> assumption
lemma maxFrac_le {p q : ℕ×ℕ} (hp : p.2≤ p.1) (hq : q.2≤ q.1) : (maxFrac p q).2≤(maxFrac p q).1:=by
  dsimp [maxFrac];split_ifs <;> assumption
lemma maxFrac_bound_left {p q : ℕ×ℕ} {a b : ℕ} (hp : 0< p.2) (hq : 0< q.2)
    (h : p.2*a≤ p.1*b) : (maxFrac p q).2*a≤(maxFrac p q).1*b:=by
  dsimp [maxFrac];split_ifs with hcmp
  · exact h
  · have hlt : p.1*q.2< q.1*p.2:=by omega
    have hmul : p.2*(q.2*a)≤ p.2*(q.1*b):=by
      calc p.2*(q.2*a)= q.2*(p.2*a):=by ring
        _≤ q.2*(p.1*b):=Nat.mul_le_mul_left _ h
        _=(p.1*q.2)*b:=by ring
        _≤(q.1*p.2)*b:=Nat.mul_le_mul_right _ (le_of_lt hlt)
        _= p.2*(q.1*b):=by ring
    exact Nat.le_of_mul_le_mul_left hmul hp
lemma maxFrac_bound_right {p q : ℕ×ℕ} {a b : ℕ} (hp : 0< p.2) (hq : 0< q.2)
    (h : q.2*a≤ q.1*b) : (maxFrac p q).2*a≤(maxFrac p q).1*b:=by
  dsimp [maxFrac];split_ifs with hcmp
  · have hmul : q.2*(p.2*a)≤ q.2*(p.1*b):=by
      calc q.2*(p.2*a)= p.2*(q.2*a):=by ring
        _≤ p.2*(q.1*b):=Nat.mul_le_mul_left _ h
        _=(q.1*p.2)*b:=by ring
        _≤(p.1*q.2)*b:=Nat.mul_le_mul_right _ hcmp
        _= q.2*(p.1*b):=by ring
    exact Nat.le_of_mul_le_mul_left hmul hq
  · exact h
lemma pm_pos {r s : ℕ} (hr : 0< r) (hrs : r≤ s) : 0<(pMult r s).2:=by
  unfold pMult
  by_cases h1 : s= r;· rw [if_pos h1];norm_num
  rw [if_neg h1]
  by_cases h2 : s%r=0;· rw [if_pos h2];norm_num
  rw [if_neg h2]
  by_cases h3 : (2*r≤ s∧s≤3*r)∨4*r≤ s
  · rw [if_pos h3];positivity
  rw [if_neg h3]
  by_cases h4 : 3*r< s∧s<4*r
  · rw [if_pos h4];split_ifs <;> positivity
  rw [if_neg h4]
  set c1 : ℕ×ℕ:=if s^2≤3*r^2 then (3,1) else (s^2,r^2)
  set c2 : ℕ×ℕ:=maxFrac (maxFrac (2*s - r,r) (4*s^2,3*r^2)) (s^2,Planar.nDet r)
  have hc1 : 0< c1.2:=by dsimp [c1];split_ifs <;> positivity
  have hc2 : 0< c2.2:=maxFrac_pos (maxFrac_pos hr (by positivity)) (nDet_pos hr)
  by_cases hcmp : c1.1*c2.2≤ c2.1*c1.2
  · rw [if_pos hcmp];exact hc1
  · rw [if_neg hcmp];exact hc2
lemma pm_le {r s : ℕ} (hr : 0< r) (hrs : r≤ s) : (pMult r s).2≤(pMult r s).1:=by
  unfold pMult
  have hsq : r^2≤ s^2:=Nat.pow_le_pow_left hrs 2
  have hq1 : 1≤ s/r:=Nat.div_pos hrs hr
  by_cases h1 : s= r;· rw [if_pos h1]
  rw [if_neg h1]
  by_cases h2 : s%r=0;· rw [if_pos h2];dsimp;nlinarith
  rw [if_neg h2]
  by_cases h3 : (2*r≤ s∧s≤3*r)∨4*r≤ s
  · rw [if_pos h3];exact hsq
  rw [if_neg h3]
  by_cases h4 : 3*r< s∧s<4*r
  · rw [if_pos h4]
    split_ifs
    · norm_num
    · exact hsq
  rw [if_neg h4]
  set c1 : ℕ×ℕ:=if s^2≤3*r^2 then (3,1) else (s^2,r^2)
  set c2 : ℕ×ℕ:=maxFrac (maxFrac (2*s - r,r) (4*s^2,3*r^2)) (s^2,Planar.nDet r)
  have hc1 : c1.2≤ c1.1:=by
    dsimp [c1]
    split_ifs
    · norm_num
    · exact hsq
  have hc2 : c2.2≤ c2.1:=maxFrac_le (maxFrac_le (by omega) (by nlinarith)) (le_trans (nDet_le_sq hr) hsq)
  by_cases hcmp : c1.1*c2.2≤ c2.1*c1.2
  · rw [if_pos hcmp];exact hc1
  · rw [if_neg hcmp];exact hc2
lemma pm_N2 {r s : ℕ} (hr : 0< r) (hrs : r≤ s)
    {B : Finset (Fin 2→ ℤ)} (hB : Planar.LatConv2 B) :
    (pMult r s).2*Planar.N2 s B≤(pMult r s).1*Planar.N2 r B:=by
  unfold pMult
  by_cases h1 : s= r
  · rw [if_pos h1];subst h1;simp
  rw [if_neg h1]
  by_cases h2 : s%r=0
  · rw [if_pos h2]
    have hdvd : r∣s:=Nat.dvd_of_mod_eq_zero h2
    simpa using Planar.N2_dvd_le hr (lt_of_lt_of_le hr hrs) hdvd B
  rw [if_neg h2]
  by_cases h3 : (2*r≤ s∧s≤3*r)∨4*r≤ s
  · rw [if_pos h3]
    exact Planar.pl_ge2r hr hB s h3
  rw [if_neg h3]
  by_cases h4 : 3*r< s∧s<4*r
  · rw [if_pos h4]
    have h34:=Planar.pl_34 hr h4.1 h4.2 hB
    by_cases h5 : s^2≤12*r^2
    · rw [if_pos h5]
      rw [max_eq_left h5] at h34
      have : r^2*Planar.N2 s B≤ r^2*(12*Planar.N2 r B):=by linarith
      simpa using Nat.le_of_mul_le_mul_left this (by positivity : 0< r^2)
    · rw [if_neg h5]
      rw [max_eq_right (by omega : 12*r^2≤ s^2)] at h34
      exact h34
  rw [if_neg h4]
  have hlt : r< s:=by omega
  have hlt2 : s<2*r:=by omega
  set c1 : ℕ×ℕ:=if s^2≤3*r^2 then (3,1) else (s^2,r^2)
  set c2 : ℕ×ℕ:=maxFrac (maxFrac (2*s - r,r) (4*s^2,3*r^2)) (s^2,Planar.nDet r)
  have hc1 : c1.2*Planar.N2 s B≤ c1.1*Planar.N2 r B:=by
    have hle3:=Planar.pl_le3 hr hrs (le_of_lt hlt2) hB
    dsimp [c1]
    by_cases hs3 : s^2≤3*r^2
    · rw [if_pos hs3]
      rw [max_eq_left hs3] at hle3
      have : r^2*Planar.N2 s B≤ r^2*(3*Planar.N2 r B):=by linarith
      simpa using Nat.le_of_mul_le_mul_left this (by positivity : 0< r^2)
    · rw [if_neg hs3]
      rw [max_eq_right (by omega : 3*r^2≤ s^2)] at hle3
      exact hle3
  have hc2 : c2.2*Planar.N2 s B≤ c2.1*Planar.N2 r B:=by
    rcases Planar.pl_sharp hr hlt hlt2 hB with ha|hb|hc
    · exact maxFrac_bound_left (maxFrac_pos hr (by positivity)) (nDet_pos hr)
        (maxFrac_bound_left hr (by positivity) ha)
    · exact maxFrac_bound_left (maxFrac_pos hr (by positivity)) (nDet_pos hr)
        (maxFrac_bound_right hr (by positivity) hb)
    · exact maxFrac_bound_right (maxFrac_pos hr (by positivity)) (nDet_pos hr) hc
  by_cases hcmp : c1.1*c2.2≤ c2.1*c1.2
  · rw [if_pos hcmp];exact hc1
  · rw [if_neg hcmp];exact hc2
lemma slice2_dec {A : Finset (Fin 4→ ℤ)} (hA : LatConv A) (q : ℕ) :
    let tail : (Fin 4→ ℤ)→(Fin 2→ ℤ):=fun z => ![z 2,z 3]
    let head : (Fin 4→ ℤ)→(Fin 2→ ℤ):=fun z => ![z 0,z 1]
    (∀ t∈A.image tail,Planar.LatConv2 ((A.filter (fun z=>tail z= t)).image head)) ∧
    Dcount 2 q A = ∑ t∈A.image tail,Planar.N2 q ((A.filter (fun z=>tail z= t)).image head):=by
  intro tail head
  have hconv : ∀ t∈A.image tail,Planar.LatConv2 ((A.filter (fun z=>tail z= t)).image head):=by
    intro t _ u hu
    let z : Fin 4→ ℤ := ![u 0,u 1,t 0,t 1]
    have hzA : z∈A:=by
      apply hA
      rw [convexHull_eq] at hu ⊢
      rcases hu with ⟨ι,idx,f,p,hf0,hf1,hp,hcm⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hf1] at hcm
      refine ⟨ι,idx,f,fun a => ![p a 0,p a 1,(t 0 : ℝ),(t 1 : ℝ)],
        hf0,hf1,fun a ha => ?_,?_⟩
      · rcases hp a ha with ⟨u₀,hu₀,hpa⟩
        rcases Finset.mem_image.1 hu₀ with ⟨x,hxF,rfl⟩
        rcases Finset.mem_filter.1 hxF with ⟨hxA,hxt⟩
        refine ⟨x,hxA,?_⟩
        dsimp only;rw [← hpa]
        ext i;fin_cases i
        · simp [Planar.castZ2,head]
        · simp [Planar.castZ2,head]
        · have := congrFun hxt 0;simp [tail] at this;simp [this]
        · have := congrFun hxt 1;simp [tail] at this;simp [this]
      · rw [Finset.centerMass_eq_of_sum_1 _ _ hf1]
        ext i;rw [Finset.sum_apply];fin_cases i
        · have h0:=congrFun hcm 0;rw [Finset.sum_apply] at h0
          simpa [Planar.castZ2,z,Pi.smul_apply,smul_eq_mul] using h0
        · have h1:=congrFun hcm 1;rw [Finset.sum_apply] at h1
          simpa [Planar.castZ2,z,Pi.smul_apply,smul_eq_mul] using h1
        · change ∑ a∈idx,f a*(t 0 : ℝ)=(t 0 : ℝ)
          rw [← Finset.sum_mul,hf1,one_mul]
        · change ∑ a∈idx,f a*(t 1 : ℝ)=(t 1 : ℝ)
          rw [← Finset.sum_mul,hf1,one_mul]
    refine Finset.mem_image.2 ⟨z,Finset.mem_filter.2 ⟨hzA,?_⟩,?_⟩
    · ext j;rcases Planar.fin2_cases j with rfl|rfl <;> simp [tail,z]
    · ext j;rcases Planar.fin2_cases j with rfl|rfl <;> simp [head,z]
  refine ⟨hconv,?_⟩
  dsimp [Dcount,Planar.N2]
  let modq : (Fin 2→ ℤ)→(Fin 2→ ZMod q):=fun u j=>(u j : ZMod q)
  let proj : (Fin 4→ ZMod q ⊕ ℤ)→(Fin 2→ ℤ):=fun k=>
    ![match k 2 with|Sum.inr v=>v|Sum.inl _=>0,
      match k 3 with|Sum.inr v=>v|Sum.inl _=>0]
  have hproj_res : ∀ z : Fin 4→ ℤ,proj (resKey 2 q z)= tail z:=fun z=>by
    ext j;rcases Planar.fin2_cases j with rfl|rfl <;> simp [proj,resKey,tail]
  have himg_proj : (A.image (resKey 2 q)).image proj= A.image tail:=by
    rw [Finset.image_image]
    exact Finset.image_congr fun z _=>hproj_res z
  rw [Finset.card_eq_sum_card_image proj (A.image (resKey 2 q)),himg_proj]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.card_bij (fun k _ => ![match k 0 with|Sum.inl v=>v|Sum.inr _=>0,
      match k 1 with|Sum.inl v=>v|Sum.inr _=>0]) ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.1 hk with ⟨hkA,hkt⟩
    rcases Finset.mem_image.1 hkA with ⟨z,hzA,rfl⟩
    rw [hproj_res] at hkt
    refine Finset.mem_image.2 ⟨head z,Finset.mem_image.2 ⟨z,Finset.mem_filter.2 ⟨hzA,hkt⟩,rfl⟩,?_⟩
    ext j;rcases Planar.fin2_cases j with rfl|rfl <;> simp [modq,head,resKey]
  · intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_filter.1 hk₁ with ⟨hk1A,hk1t⟩
    rcases Finset.mem_filter.1 hk₂ with ⟨hk2A,hk2t⟩
    rcases Finset.mem_image.1 hk1A with ⟨z₁,_,rfl⟩
    rcases Finset.mem_image.1 hk2A with ⟨z₂,_,rfl⟩
    rw [hproj_res] at hk1t hk2t
    have h0 : (z₁ 0 : ZMod q)=(z₂ 0 : ZMod q):=by simpa [resKey] using congrFun heq 0
    have h1 : (z₁ 1 : ZMod q)=(z₂ 1 : ZMod q):=by simpa [resKey] using congrFun heq 1
    have h2 : z₁ 2= z₂ 2:=by simpa [tail] using congrFun (hk1t.trans hk2t.symm) 0
    have h3 : z₁ 3= z₂ 3:=by simpa [tail] using congrFun (hk1t.trans hk2t.symm) 1
    ext i;fin_cases i
    · change Sum.inl (z₁ 0 : ZMod q)= Sum.inl (z₂ 0 : ZMod q);rw [h0]
    · change Sum.inl (z₁ 1 : ZMod q)= Sum.inl (z₂ 1 : ZMod q);rw [h1]
    · change Sum.inr (z₁ 2)= Sum.inr (z₂ 2);rw [h2]
    · change Sum.inr (z₁ 3)= Sum.inr (z₂ 3);rw [h3]
  · intro g hg
    rcases Finset.mem_image.1 hg with ⟨u,hu,rfl⟩
    rcases Finset.mem_image.1 hu with ⟨z,hzF,rfl⟩
    rcases Finset.mem_filter.1 hzF with ⟨hzA,hzt⟩
    refine ⟨resKey 2 q z,Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hzA,by rw [hproj_res,hzt]⟩,?_⟩
    ext j;rcases Planar.fin2_cases j with rfl|rfl <;> simp [modq,head,resKey]
lemma rk2_slice {r s : ℕ} (hr : 0< r) (hrs : r≤ s)
    {A : Finset (Fin 4→ ℤ)} (hA : LatConv A) :
    (pMult r s).2*Dcount 2 s A≤(pMult r s).1*Dcount 2 r A:=by
  have ⟨hconv,hDs⟩:=slice2_dec hA s
  have ⟨_,hDr⟩:=slice2_dec hA r
  rw [hDs,hDr,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht=>pm_N2 hr hrs (hconv t ht)
lemma rk2_univ {r s : ℕ} (hr : 0< r) (hrs : r≤ s)
    {A : Finset (Fin 4→ ℤ)} (hA : LatConv A) :
    2*r^2*Dcount 2 s A≤3*s^2*Dcount 2 r A:=by
  have ⟨hconv,hDs⟩:=slice2_dec hA s
  have ⟨_,hDr⟩:=slice2_dec hA r
  rw [hDs,hDr,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht=>pl_3_2 hr hrs (hconv t ht)
lemma poly3_2 {n : ℕ} (hn : 4≤ n) : (n+1)*(n+1)*2+9≤4*(n*n):=by nlinarith
lemma poly3_3 {n : ℕ} (hn : 6≤ n) : (n+2)*(n+2)*3+9≤6*(n*n):=by nlinarith
lemma poly4_sq {n : ℕ} (hn : 16≤ n) : (n+4)^2+53≤2*n^2:=by nlinarith
lemma poly4_cu {n : ℕ} (hn : 16≤ n) : (n+4)^3+27≤2*n^3:=by
  have : 16*n^2≤ n^3:=by
    calc 16*n^2≤ n*n^2:=Nat.mul_le_mul_right _ hn
      _= n^3:=by ring
  nlinarith
lemma cmul_bd {a b : ℕ} (hb : 0< b) :
    a≤((a+b - 1)/b)*b∧((a+b - 1)/b)*b≤ a+b - 1:=by
  constructor
  · have hlt:=Nat.lt_mul_div_succ (a+b - 1) hb
    rw [mul_comm] at hlt
    have hmul : (((a+b - 1)/b)+1)*b=((a+b - 1)/b)*b+b:=by ring
    omega
  · rw [mul_comm];exact Nat.mul_div_le (a+b - 1) b
lemma k_ge2 {x : ℝ} (hx0 : 0< x) (hx1 : x≤1) :
    2≤ Int.toNat (Int.ceil (2/x)):=by
  have h2 : (2 : ℝ)≤2/x:=by rw [le_div_iff₀ hx0];linarith
  have hc : (2 : ℤ)≤ Int.ceil (2/x):=Int.le_ceil_iff.2 (by norm_num;linarith)
  omega
lemma two_div_k {x : ℝ} (hx0 : 0< x) :
    2/((Int.toNat (Int.ceil (2/x)) : ℕ) : ℝ)≤ x:=by
  have hc1 : (1 : ℤ)≤ Int.ceil (2/x):=by
    have : (0 : ℝ)<2/x:=by positivity
    exact Int.ceil_pos.2 this
  have hcast : ((Int.toNat (Int.ceil (2/x)) : ℕ) : ℝ)=(Int.ceil (2/x) : ℝ):=by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hcR_pos : (0 : ℝ)<(Int.ceil (2/x) : ℝ):=by
    have : (1 : ℝ)≤(Int.ceil (2/x) : ℝ):=by exact_mod_cast hc1
    linarith
  rw [hcast,div_le_iff₀ hcR_pos]
  have hle:=Int.le_ceil (2/x)
  rw [div_le_iff₀ hx0] at hle
  linarith
lemma lt_two_div_k1 {x : ℝ} (hx0 : 0< x) (hx1 : x≤1) :
    x<2/(((Int.toNat (Int.ceil (2/x)) - 1 : ℕ) : ℝ)):=by
  have hk2:=k_ge2 hx0 hx1
  set k:=Int.toNat (Int.ceil (2/x))
  have hc_pos : (1 : ℤ)≤ Int.ceil (2/x):=Int.ceil_pos.2 (by positivity)
  have hk_cast : (k : ℤ)= Int.ceil (2/x):=Int.toNat_of_nonneg (by omega)
  have hlt : (k : ℝ) - 1<2/x:=by
    have h1:=Int.ceil_lt_add_one (2/x)
    have h2 : (k : ℝ)=(Int.ceil (2/x) : ℝ):=by exact_mod_cast hk_cast
    linarith
  have hsub : ((k - 1 : ℕ) : ℝ)=(k : ℝ) - 1:=by exact_mod_cast Nat.cast_sub (by omega : 1≤ k)
  have hk_sub_pos : (0 : ℝ)<(k : ℝ) - 1:=by
    have : (2 : ℝ)≤(k : ℝ):=by exact_mod_cast hk2
    linarith
  rw [hsub,lt_div_iff₀ hk_sub_pos]
  rw [lt_div_iff₀ hx0] at hlt
  linarith
lemma anti_k {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K) {i j : Fin d} (hij : i≤ j) :
    Int.toNat (Int.ceil (2/successiveMin K (stdLat d) j)) ≤
      Int.toNat (Int.ceil (2/successiveMin K (stdLat d) i)):=by
  have hi:=successiveMin_pos hK hconv hne hsym i
  have hj:=successiveMin_pos hK hconv hne hsym j
  have hmono : successiveMin K (stdLat d) i≤ successiveMin K (stdLat d) j:=
    successiveMin_mono hK hconv hne hsym hij
  have hdiv : 2/successiveMin K (stdLat d) j≤2/successiveMin K (stdLat d) i:=
    div_le_div_of_nonneg_left (by norm_num) hi hmono
  have hceil : Int.ceil (2/successiveMin K (stdLat d) j)≤ Int.ceil (2/successiveMin K (stdLat d) i):=
    Int.ceil_mono hdiv
  omega
lemma lt_sm_of_k {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K) {i j : Fin d}
    (hlt : Int.toNat (Int.ceil (2/successiveMin K (stdLat d) j)) <
      Int.toNat (Int.ceil (2/successiveMin K (stdLat d) i))) :
    successiveMin K (stdLat d) i< successiveMin K (stdLat d) j:=by
  by_contra hle;push Not at hle
  have hi:=successiveMin_pos hK hconv hne hsym i
  have hj:=successiveMin_pos hK hconv hne hsym j
  have hdiv : 2/successiveMin K (stdLat d) i≤2/successiveMin K (stdLat d) j:=
    div_le_div_of_nonneg_left (by norm_num) hj hle
  have hceil : Int.ceil (2/successiveMin K (stdLat d) i)≤ Int.ceil (2/successiveMin K (stdLat d) j):=
    Int.ceil_mono hdiv
  omega
lemma d3_flag {K : Set (Space 3)}
    (hK : IsCompact K) (hsc : StrictConvex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hlam1 : ∀ i : Fin 3,successiveMin K (stdLat 3) i≤1)
    (hflag : ∀ i : Fin 3,∀ z : Fin 3→ ℤ,
      castZ z∈interior (successiveMin K (stdLat 3) i•K) →
      ∀ j : Fin 3,i≤ j→ z j=0)
    (hstrict : Int.ceil (2/successiveMin K (stdLat 3) 2) <
      Int.ceil (2/successiveMin K (stdLat 3) 0)) :
    ((K∩stdLat 3).ncard : ℤ) ≤
      2*(∏ i : Fin 3,Int.ceil (2/successiveMin K (stdLat 3) i)) - 1:=by
  have hconv : Convex ℝ K:=hsc.convex
  let lam : Fin 3→ ℝ:=fun i=>successiveMin K (stdLat 3) i
  have hlam_pos : ∀ i : Fin 3,0< lam i:=fun i=>successiveMin_pos hK hconv hne hsym i
  let k : Fin 3→ ℕ:=fun i=>Int.toNat (Int.ceil (2/lam i))
  have hk_ge2 : ∀ i : Fin 3,2≤ k i:=fun i=>k_ge2 (hlam_pos i) (hlam1 i)
  have hceil_pos : ∀ i : Fin 3,(1 : ℤ)≤ Int.ceil (2/lam i):=fun i=>
    Int.ceil_pos.2 (div_pos (by norm_num) (hlam_pos i))
  have hk_cast : ∀ i : Fin 3,(k i : ℤ)= Int.ceil (2/lam i):=fun i=>
    Int.toNat_of_nonneg (by have := hceil_pos i;omega)
  have hkR_pos : ∀ i : Fin 3,(0 : ℝ)<(k i : ℝ):=fun i=>by
    exact_mod_cast (by have := hk_ge2 i;omega : 0< k i)
  have hk01 : k 1≤ k 0:=anti_k hK hconv hne hsym (by decide : (0 : Fin 3)≤1)
  have hk12 : k 2≤ k 1:=anti_k hK hconv hne hsym (by decide : (1 : Fin 3)≤2)
  change Int.ceil (2/lam 2)< Int.ceil (2/lam 0) at hstrict
  have hk_strict : k 2< k 0:=by have h2:=hk_cast 2;have h0:=hk_cast 0;omega
  have hprod_eq : (∏ i : Fin 3,Int.ceil (2/lam i))=((k 0*k 1*k 2 : ℕ) : ℤ):=by
    rw [Fin.prod_univ_three,← hk_cast 0,← hk_cast 1,← hk_cast 2];push_cast;ring
  change ((K∩stdLat 3).ncard : ℤ)≤2*(∏ i : Fin 3,Int.ceil (2/lam i)) - 1
  rw [hprod_eq]
  suffices hnat : (K∩stdLat 3).ncard≤2*(k 0*k 1*k 2) - 1 by
    have hge1 : 1≤2*(k 0*k 1*k 2):=by
      have h01 : 4≤ k 0*k 1:=Nat.mul_le_mul (hk_ge2 0) (hk_ge2 1)
      have h012 : 8≤(k 0*k 1)*k 2:=Nat.mul_le_mul h01 (hk_ge2 2)
      omega
    zify [hge1] at hnat;exact hnat
  by_cases hk2_ge4 : 4≤ k 2
  · have htoin:=toin_iso (d:=3) (by decide) hK hconv hne hsym hflag lam
      hlam_pos (fun i j hij=>successiveMin_mono hK hconv hne hsym hij) (fun _=>le_rfl)
    have h0 : 2/(k 0 : ℝ)≤ lam 0:=two_div_k (hlam_pos 0)
    have h1 : 2/(k 1 : ℝ)≤ lam 1:=two_div_k (hlam_pos 1)
    have h2 : 2/(k 2 : ℝ)≤ lam 2:=two_div_k (hlam_pos 2)
    have h2lt : lam 2<2/3:=by
      have hlt:=lt_two_div_k1 (hlam_pos 2) (hlam1 2)
      have hsub : (3 : ℝ)≤((k 2 - 1 : ℕ) : ℝ):=by exact_mod_cast (show 3≤ k 2 - 1 by omega)
      exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsub)
    set a : ℝ:=2/(k 2 : ℝ)
    set x : ℝ:=lam 2
    have ha_pos : 0< a:=div_pos (by norm_num) (hkR_pos 2)
    have hx_pos : 0< x:=hlam_pos 2
    have hmon : (1+x/2)^3/x≤(1+a/2)^3/a:=by
      rw [div_le_div_iff₀ hx_pos ha_pos]
      have hdiff : a*(1+x/2)^3 - x*(1+a/2)^3 =
          -(x - a)*(1 - 3/4*a*x - 1/8*a*x*(a+x)):=by ring
      have hax : a*x≤4/9:=by nlinarith
      have hax2 : a*x*(a+x)≤16/27:=by nlinarith
      nlinarith
    have hprod_lam : ∏ i : Fin 3,lam i= lam 0*lam 1*x:=by rw [Fin.prod_univ_three]
    have hreal : ((K∩stdLat 3).ncard : ℝ)≤(125/64 : ℝ)*((k 0*k 1*k 2 : ℕ) : ℝ):=by
      have hstep1 : (2 : ℝ)^3*(1+x/2)^3/(lam 0*lam 1*x) =
          (2/lam 0)*(2/lam 1)*(2*((1+x/2)^3/x)):=by
        field_simp [ne_of_gt (hlam_pos 0),ne_of_gt (hlam_pos 1),ne_of_gt hx_pos]
      have h0' : 2/lam 0≤(k 0 : ℝ):=by rw [div_le_iff₀ (hlam_pos 0)];rw [div_le_iff₀ (hkR_pos 0)] at h0;linarith
      have h1' : 2/lam 1≤(k 1 : ℝ):=by rw [div_le_iff₀ (hlam_pos 1)];rw [div_le_iff₀ (hkR_pos 1)] at h1;linarith
      have h2' : 2*((1+a/2)^3/a)=(k 2 : ℝ)*(1+1/(k 2 : ℝ))^3:=by
        dsimp [a];have hk2R : (k 2 : ℝ)≠0:=ne_of_gt (hkR_pos 2)
        field_simp [hk2R]
      have hk2_cube : (1+1/(k 2 : ℝ))^3≤125/64:=by
        have hinv : 1/(k 2 : ℝ)≤1/4:=by
          rw [div_le_div_iff₀ (hkR_pos 2) (by norm_num)]
          have : (4 : ℝ)≤(k 2 : ℝ):=by exact_mod_cast hk2_ge4
          linarith
        have hpos1 : (0 : ℝ)≤1+1/(k 2 : ℝ):=by have := hkR_pos 2;positivity
        have hsq : (1+1/(k 2 : ℝ))^2≤25/16:=by nlinarith
        nlinarith
      change ((K∩stdLat 3).ncard : ℝ)≤(2 : ℝ)^3*(1+x/2)^3/(∏ i : Fin 3,lam i) at htoin
      rw [hprod_lam,hstep1] at htoin
      have h2m : 2*((1+x/2)^3/x)≤(125/64 : ℝ)*(k 2 : ℝ):=by
        have : 2*((1+x/2)^3/x)≤(k 2 : ℝ)*(1+1/(k 2 : ℝ))^3:=by rw [← h2'];linarith
        nlinarith [hkR_pos 2]
      have hmul01 : (2/lam 0)*(2/lam 1)≤(k 0 : ℝ)*(k 1 : ℝ):=
        mul_le_mul h0' h1' (div_nonneg (by norm_num) (le_of_lt (hlam_pos 1))) (le_of_lt (hkR_pos 0))
      have hfin : (2/lam 0)*(2/lam 1)*(2*((1+x/2)^3/x)) ≤
          ((k 0 : ℝ)*(k 1 : ℝ))*((125/64 : ℝ)*(k 2 : ℝ)):=
        mul_le_mul hmul01 h2m (by positivity) (mul_nonneg (le_of_lt (hkR_pos 0)) (le_of_lt (hkR_pos 1)))
      push_cast;linarith
    have hkprod : 80≤ k 0*k 1*k 2:=by
      have h01 : 20≤ k 0*k 1:=Nat.mul_le_mul (by omega : 5≤ k 0) (by omega : 4≤ k 1)
      exact Nat.mul_le_mul h01 hk2_ge4
    have hreal2 : ((K∩stdLat 3).ncard : ℝ)≤(2*(k 0*k 1*k 2) - 1 : ℕ):=by
      have hP : (80 : ℝ)≤((k 0*k 1*k 2 : ℕ) : ℝ):=by exact_mod_cast hkprod
      have hsub : ((2*(k 0*k 1*k 2) - 1 : ℕ) : ℝ)=2*((k 0*k 1*k 2 : ℕ) : ℝ) - 1:=by
        rw [Nat.cast_sub (by omega : 1≤2*(k 0*k 1*k 2))];push_cast;rfl
      rw [hsub];linarith
    exact_mod_cast hreal2
  ·
    have hk2_23 : k 2=2∨k 2=3:=by have := hk_ge2 2;omega
    by_cases hk1_eq : k 1= k 2
    ·
      rcases split_cos hK hsc hne hsym hflag (2 : Fin 3) (fun l hl=>by omega) with
        ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,hcoset⟩
      change ∀ i : Fin 3,i≤2→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
      change ∀ i : Fin 3,i≤2 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
        (∀ j : Fin 3,(q : ℤ)∣x j - y j) → ∀ j : Fin 3,i≤ j→ x j= y j at hnocoll
      change (A.image (fun z (j : Fin 3)=>(z j : ZMod (k 2)))).card +
        ∑ i∈Finset.univ.filter (fun i : Fin 3=>i≤2∧k i= k 2),p i≤(k 2)^3 at hcoset
      have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
        rw [← Dcount_zero (k 0) A]
        exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
          hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
      have hA_eq2 : Dcount 1 (k 2) A= Dcount 3 (k 2) A:=
        Dcount_full (by omega : 1≤3) fun x hx y hy hdvd j hj=>by
          have := hnocoll 1 (by decide) (k 2) (by omega : k 1≤ k 2) x hx y hy hdvd j (by omega)
          exact this
      have hdm:=rank1_dm (by decide : 0<3) (by omega : 0< k 2) (by omega : k 2≤ k 0) hA_conv
      rw [← hA_eq0,hA_eq2,Dcount_img] at hdm
      have hsum_all : ∑ i∈Finset.univ.filter (fun i : Fin 3=>i≤2),2*p i =
          2*p 0+2*p 1+2*p 2:=by
        have hfilt : Finset.univ.filter (fun i : Fin 3=>i≤2)= Finset.univ:=by
          ext i;simp;fin_cases i <;> decide
        rw [hfilt,Fin.sum_univ_three]
      rw [hsum_all] at hcard
      have hp0_bd:=hp_bd 0 (by decide)
      have hp1_bd:=hp_bd 1 (by decide)
      have hp2_bd:=hp_bd 2 (by decide)
      have hcoset_sum : (A.image (fun z (j : Fin 3)=>(z j : ZMod (k 2)))).card+(p 1+p 2)≤(k 2)^3:=by
        have hfilt : Finset.univ.filter (fun i : Fin 3=>i≤2∧k i= k 2)=({1,2} : Finset (Fin 3)):=by
          ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
          fin_cases i
          · constructor
            · intro h;change _∧k 0= k 2 at h;omega
            · rintro (h|h) <;> exact absurd h (by decide)
          · simp [hk1_eq]
          · simp
        rw [hfilt,Finset.sum_pair (by decide : (1 : Fin 3)≠2)] at hcoset
        exact hcoset
      rcases hk2_23 with hk2|hk2
      ·
        rw [hk1_eq]
        rw [hk2] at hdm hcoset_sum ⊢
        have hp0_le : p 0≤1:=by simpa using hp0_bd.2
        have hmul : 2*A.card≤ k 0*(8 - (p 1+p 2)):=by
          have : (A.image (fun z (j : Fin 3)=>(z j : ZMod 2))).card≤8 - (p 1+p 2):=by omega
          exact le_trans hdm (Nat.mul_le_mul_left _ this)
        by_cases hk03 : k 0=3
        · have hp0_0 : p 0=0:=hp0_bd.1 (by rw [hk03];decide)
          rw [hk03] at hmul ⊢
          omega
        · have hk04 : 4≤ k 0:=by omega
          have hmul_p : 4*(p 1+p 2)≤ k 0*(p 1+p 2):=Nat.mul_le_mul_right _ hk04
          have hmul2 : 2*A.card+k 0*(p 1+p 2)≤8*k 0:=by
            calc 2*A.card+k 0*(p 1+p 2)
                ≤ k 0*(A.image (fun z (j : Fin 3)=>(z j : ZMod 2))).card+k 0*(p 1+p 2):=
                  Nat.add_le_add_right hdm _
              _= k 0*((A.image (fun z (j : Fin 3)=>(z j : ZMod 2))).card+(p 1+p 2)):=by ring
              _≤ k 0*8:=Nat.mul_le_mul_left _ hcoset_sum
              _=8*k 0:=by ring
          omega
      ·
        have hp0_le : p 0≤1:=by simpa using hp0_bd.2
        have hp1_0 : p 1=0:=hp1_bd.1 (by rw [hk1_eq,hk2];decide)
        have hp2_0 : p 2=0:=hp2_bd.1 (by rw [hk2];decide)
        rw [hk1_eq]
        rw [hk2] at hdm hcoset_sum ⊢
        have hA_le : 3*A.card≤27*k 0:=by
          calc 3*A.card≤ k 0*(A.image (fun z (j : Fin 3)=>(z j : ZMod 3))).card:=hdm
            _≤ k 0*27:=Nat.mul_le_mul_left _ (by omega)
            _=27*k 0:=by ring
        omega
    · by_cases hk1_lt : k 1<2*k 2
      ·
        have hm1_top : ∀ l : Fin 3,(1 : Fin 3)< l→ lam 1< lam l:=by
          intro l hl
          have hl2 : l=2:=by fin_cases l <;> simp at hl ⊢
          subst hl2
          exact lt_sm_of_k hK hconv hne hsym (show k 2< k 1 by omega)
        rcases split_cos hK hsc hne hsym hflag (1 : Fin 3) hm1_top with
          ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,_⟩
        change ∀ i : Fin 3,i≤1→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
        change ∀ i : Fin 3,i≤1 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
          (∀ j : Fin 3,(q : ℤ)∣x j - y j) → ∀ j : Fin 3,i≤ j→ x j= y j at hnocoll
        have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
          rw [← Dcount_zero (k 0) A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
        have hA_eq1 : Dcount 1 (k 1) A= Dcount 3 (k 1) A:=
          Dcount_full (by omega : 1≤3) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) (k 1) le_rfl x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<3) (by omega : 0< k 1) hk01 hA_conv
        rw [← hA_eq0,hA_eq1] at hdm
        have hle1 : Dcount 3 (k 1) A≤(k 1)^3:=Dcount_full_le_pow (by omega) A
        have hA_le : A.card≤ k 0*(k 1)^2:=by
          have : k 1*A.card≤ k 1*(k 0*(k 1)^2):=by
            calc k 1*A.card≤ k 0*Dcount 3 (k 1) A:=hdm
              _≤ k 0*(k 1)^3:=Nat.mul_le_mul_left _ hle1
              _= k 1*(k 0*(k 1)^2):=by ring
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have hsum1 : ∑ i∈Finset.univ.filter (fun i : Fin 3=>i≤1),2*p i=2*p 0+2*p 1:=by
          have hfilt : Finset.univ.filter (fun i : Fin 3=>i≤1)=({0,1} : Finset (Fin 3)):=by
            ext i;fin_cases i <;> decide
          rw [hfilt,Finset.sum_pair (by decide : (0 : Fin 3)≠1)]
        rw [hsum1] at hcard
        have hp0_bd:=hp_bd 0 (by decide)
        have hp1_bd:=hp_bd 1 (by decide)
        have hp0_le : p 0≤1:=by simpa using hp0_bd.2
        have hp1_le : p 1≤3:=by simpa using hp1_bd.2
        rcases hk2_23 with hk2|hk2
        · have hk1 : k 1=3:=by omega
          have hp1_0 : p 1=0:=hp1_bd.1 (by rw [hk1];decide)
          rw [hk1] at hA_le ⊢;rw [hk2];omega
        · have hk1_45 : k 1=4∨k 1=5:=by omega
          rcases hk1_45 with hk1|hk1
          · rw [hk1] at hA_le ⊢;rw [hk2];omega
          · have hp1_0 : p 1=0:=hp1_bd.1 (by rw [hk1];decide)
            rw [hk1] at hA_le ⊢;rw [hk2];omega
      ·
        rcases split_cos hK hsc hne hsym hflag (2 : Fin 3) (fun l hl=>by omega) with
          ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,hcoset⟩
        change ∀ i : Fin 3,i≤2→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
        change ∀ i : Fin 3,i≤2 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
          (∀ j : Fin 3,(q : ℤ)∣x j - y j) → ∀ j : Fin 3,i≤ j→ x j= y j at hnocoll
        change (A.image (fun z (j : Fin 3)=>(z j : ZMod (k 2)))).card +
          ∑ i∈Finset.univ.filter (fun i : Fin 3=>i≤2∧k i= k 2),p i≤(k 2)^3 at hcoset
        let q:=(k 1+k 2 - 1)/k 2
        let n1:=q*k 2
        have hk2_pos : 0< k 2:=by omega
        have hn1_bds:=cmul_bd (a:=k 1) hk2_pos
        have hn1_ge : k 1≤ n1:=hn1_bds.1
        have hn1_le : n1≤ k 1+k 2 - 1:=hn1_bds.2
        have hq2 : 2≤ q:=(Nat.le_div_iff_mul_le hk2_pos).2 (by omega)
        let s0:=max (k 0) n1
        have hs0_ge0 : k 0≤ s0:=le_max_left _ _
        have hs0_gen1 : n1≤ s0:=le_max_right _ _
        have hA_eq0 : A.card= Dcount 1 s0 A:=by
          rw [← Dcount_zero s0 A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) s0 hs0_ge0 x hx y hy hdvd j (by omega)
        have hA_eq1 : Dcount 1 n1 A= Dcount 2 n1 A:=
          Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) n1 hn1_ge x hx y hy hdvd j (by omega)
        have hA_eq2 : Dcount 2 (k 2) A= Dcount 3 (k 2) A:=
          Dcount_full (by omega : 2≤3) fun x hx y hy hdvd j hj=>
            hnocoll 2 (by decide) (k 2) le_rfl x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<3) (by omega : 0< n1) hs0_gen1 hA_conv
        have hdvd:=Dcount_dvd_le (by decide : 2≤3) hk2_pos (by omega : 0< n1) ⟨q,mul_comm q (k 2)⟩ A
        rw [show n1/k 2= q from Nat.mul_div_cancel q hk2_pos] at hdvd
        rw [← hA_eq0,hA_eq1] at hdm
        rw [hA_eq2,Dcount_img] at hdvd
        have hsum_all : ∑ i∈Finset.univ.filter (fun i : Fin 3=>i≤2),2*p i =
            2*p 0+2*p 1+2*p 2:=by
          have hfilt : Finset.univ.filter (fun i : Fin 3=>i≤2)= Finset.univ:=by
            ext i;simp;fin_cases i <;> decide
          rw [hfilt,Fin.sum_univ_three]
        rw [hsum_all] at hcard
        have hp2_in : p 2 ≤ ∑ i∈Finset.univ.filter (fun i : Fin 3=>i≤2∧k i= k 2),p i:=
          Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ _,le_rfl,rfl⟩)
        have hcos2 : (A.image (fun z (j : Fin 3)=>(z j : ZMod (k 2)))).card+p 2≤(k 2)^3:=by omega
        have hA_p2 : A.card+2*p 2≤ s0*n1*k 2:=by
          have h1 : n1*A.card+s0*q^2*p 2≤ s0*q^2*(k 2)^3:=by
            calc n1*A.card+s0*q^2*p 2
                ≤ s0*Dcount 2 n1 A+s0*q^2*p 2:=Nat.add_le_add_right hdm _
              _≤ s0*(q^2*(A.image (fun z (j : Fin 3)=>(z j : ZMod (k 2)))).card)+s0*q^2*p 2:=
                  Nat.add_le_add_right (Nat.mul_le_mul_left s0 hdvd) _
              _= s0*q^2*((A.image (fun z (j : Fin 3)=>(z j : ZMod (k 2)))).card+p 2):=by ring
              _≤ s0*q^2*(k 2)^3:=Nat.mul_le_mul_left _ hcos2
          have hcancel : n1*(2*p 2)≤ s0*q^2*p 2:=by
            have hqsq : 2≤ q^2:=by
              calc 2≤ q:=hq2
                _≤ q*q:=Nat.le_mul_self q
                _= q^2:=by ring
            have h2n : 2*n1≤ s0*q^2:=by
              calc 2*n1= n1*2:=by ring
                _≤ s0*q^2:=Nat.mul_le_mul hs0_gen1 hqsq
            calc n1*(2*p 2)=(2*n1)*p 2:=by ring
              _≤(s0*q^2)*p 2:=Nat.mul_le_mul_right _ h2n
          have hrhs : s0*q^2*(k 2)^3= n1*(s0*n1*k 2):=by dsimp [n1];ring
          have h2 : n1*(A.card+2*p 2)≤ n1*(s0*n1*k 2):=by
            calc n1*(A.card+2*p 2)= n1*A.card+n1*(2*p 2):=by ring
              _≤ n1*A.card+s0*q^2*p 2:=Nat.add_le_add_left hcancel _
              _≤ s0*q^2*(k 2)^3:=h1
              _= n1*(s0*n1*k 2):=hrhs
          exact Nat.le_of_mul_le_mul_left h2 (by omega)
        have hp0_le : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
        have hp1_le : p 1≤3:=by simpa using (hp_bd 1 (by decide)).2
        by_cases hcmp : n1≤ k 0
        · have hs0_eq : s0= k 0:=max_eq_left hcmp
          rw [hs0_eq] at hA_p2
          have hdiff_le : n1+k 2+1≤2*k 1:=by omega
          have htot : k 0*n1*k 2+k 0*(k 2+1)*k 2≤2*(k 0*k 1*k 2):=by
            calc k 0*n1*k 2+k 0*(k 2+1)*k 2
                = k 0*(n1+k 2+1)*k 2:=by ring
              _≤ k 0*(2*k 1)*k 2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiff_le)
              _=2*(k 0*k 1*k 2):=by ring
          have hbig : 9≤ k 0*(k 2+1)*k 2:=by
            have h1 : 12≤ k 0*(k 2+1):=Nat.mul_le_mul (by omega : 4≤ k 0) (by omega : 3≤ k 2+1)
            have h2 : 24≤(k 0*(k 2+1))*k 2:=Nat.mul_le_mul h1 (hk_ge2 2)
            omega
          omega
        · have hs0_eq : s0= n1:=max_eq_right (by omega)
          rw [hs0_eq] at hA_p2
          rcases hk2_23 with hk2|hk2
          · rw [hk2] at hA_p2 hn1_le ⊢
            have hn1_sq : n1*n1≤(k 1+1)*(k 1+1):=Nat.mul_le_mul (by omega) (by omega)
            have hk1_sq : (k 1)*(k 1)≤ k 0*k 1:=Nat.mul_le_mul_right _ hk01
            have hk1_ge4 : 4≤ k 1:=by omega
            have hpoly : (k 1+1)*(k 1+1)*2+9≤4*(k 1*k 1):=poly3_2 hk1_ge4
            have hfin : 4*(k 1*k 1)≤2*(k 0*k 1*2):=by
              calc 4*(k 1*k 1)≤4*(k 0*k 1):=Nat.mul_le_mul_left 4 hk1_sq
                _=2*(k 0*k 1*2):=by ring
            omega
          · rw [hk2] at hA_p2 hn1_le ⊢
            have hn1_sq : n1*n1≤(k 1+2)*(k 1+2):=Nat.mul_le_mul (by omega) (by omega)
            have hk1_sq : (k 1)*(k 1)≤ k 0*k 1:=Nat.mul_le_mul_right _ hk01
            have hk1_ge6 : 6≤ k 1:=by omega
            have hpoly : (k 1+2)*(k 1+2)*3+9≤6*(k 1*k 1):=poly3_3 hk1_ge6
            have hfin : 6*(k 1*k 1)≤2*(k 0*k 1*3):=by
              calc 6*(k 1*k 1)≤6*(k 0*k 1):=Nat.mul_le_mul_left 6 hk1_sq
                _=2*(k 0*k 1*3):=by ring
            omega
def pAdd (k1 k2 k3 m_level : ℕ) (cancelP3 : Bool) : ℕ:=
  2
  + (if m_level≥1∧k1%2=0 then 6 else 0)
  + (if m_level≥2∧k2%2=0 then 14 else 0)
  + (if m_level≥3∧k3%2=0∧!cancelP3 then 30 else 0)
def checkD2 (k1 k2 k3 : ℕ) : Bool:=
  if k2> k3 then
    let k0min:=max k1 (k3+1)
    let pm:=pMult k2 k1
    let add:=pAdd k1 k2 k3 2 false
    let lhs:=pm.1*k2^4
    let rhs:=2*pm.2*k1^2*k2*k3
    decide (lhs≤ rhs∧k0min*lhs+pm.2*k1*(add+1)≤ k0min*rhs)
  else false
def checkD4 (k1 k2 k3 : ℕ) : Bool:=
  if k1> k2 then
    let k0min:=max k1 (k3+1)
    let add:=pAdd k1 k2 k3 1 false
    decide (k1^3≤2*k1*k2*k3∧k0min*k1^3+(add+1)≤ k0min*(2*k1*k2*k3))
  else false
def checkD5One (k1 k2 k3 q : ℕ) : Bool:=
  let m:=q*k3
  if k2≤ m then
    let k0min:=max k1 (k3+1)
    let cancel:=decide (2≤ q)
    let add:=pAdd k1 k2 k3 3 cancel
    if k1≤ m then
      let okHi:=decide (m^2*k3≤2*k1*k2*k3 ∧
        max k0min m*(m^2*k3)+(add+1)≤ max k0min m*(2*k1*k2*k3))
      let okLo:=if k0min< m then decide (m^3*k3+(add+1)≤ k0min*(2*k1*k2*k3)) else true
      okHi && okLo
    else
      let pm:=pMult m k1
      let lhs:=pm.1*m^3*k3
      let rhs:=2*pm.2*k1^2*k2*k3
      decide (lhs≤ rhs∧k0min*lhs+pm.2*k1*(add+1)≤ k0min*rhs)
  else false
def chk3 (k1 k2 k3 : ℕ) : Bool:=
  let q0:=(k2+k3 - 1)/k3
  checkD2 k1 k2 k3 || checkD4 k1 k2 k3 || checkD5One k1 k2 k3 q0 || checkD5One k1 k2 k3 (q0+1)
def isExc3 (k1 k2 k3 : ℕ) : Bool:=
  decide ((k1=2∧k2=2∧k3=2)∨(k1=3∧k2=2∧k3=2) ∨
          (k1=7∧k2=7∧k3=3)∨(k1=9∧k2=9∧k3=4) ∨
          (k1=11∧k2=11∧k3=5)∨(k1=12∧k2=11∧k3=5))
def chkBox3 (k3 : ℕ) : Bool:=
  (List.range 16).all fun k2=>
    if k3≤ k2 then
      let m:=((k2+k3 - 1)/k3)*k3
      (List.range (4*m)).all fun k1=>
        if k2≤ k1 then
          isExc3 k1 k2 k3 || chk3 k1 k2 k3
        else true
    else true
lemma checkBox_k3_2 : chkBox3 2= true:=by decide
lemma checkBox_k3_3 : chkBox3 3= true:=by decide
lemma checkBox_k3_4 : chkBox3 4= true:=by decide
lemma checkBox_k3_5 : chkBox3 5= true:=by decide
lemma checkBox_sound {k1 k2 k3 : ℕ} (hk3 : k3=2∨k3=3∨k3=4∨k3=5)
    (hk2_lo : k3≤ k2) (hk2_hi : k2≤15)
    (hk1_lo : k2≤ k1) (hk1_hi : k1<4*(((k2+k3 - 1)/k3)*k3)) :
    isExc3 k1 k2 k3= true∨chk3 k1 k2 k3= true:=by
  have hbox : chkBox3 k3= true:=by
    rcases hk3 with rfl|rfl|rfl|rfl
    · exact checkBox_k3_2
    · exact checkBox_k3_3
    · exact checkBox_k3_4
    · exact checkBox_k3_5
  dsimp [chkBox3] at hbox
  rw [List.all_eq_true] at hbox
  have h1:=hbox k2 (List.mem_range.2 (by omega))
  simp only [hk2_lo,↓reduceIte,List.all_eq_true] at h1
  have h2:=h1 k1 (List.mem_range.2 hk1_hi)
  simp only [hk1_lo,↓reduceIte,Bool.or_eq_true] at h2
  exact h2
lemma of_chk3 {K : Set (Space 4)}
    (hK : IsCompact K) (hsc : StrictConvex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hflag : ∀ i : Fin 4,∀ z : Fin 4→ ℤ,
      castZ z∈interior (successiveMin K (stdLat 4) i•K) →
      ∀ j : Fin 4,i≤ j→ z j=0)
    (hlam1 : ∀ i : Fin 4,successiveMin K (stdLat 4) i≤1)
    (hstrict : Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 3)) <
      Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 0)))
    (hcheck : chk3
      (Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 1)))
      (Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 2)))
      (Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 3)))= true) :
    (K∩stdLat 4).ncard ≤
      2*(Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 0)) *
           Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 1)) *
           Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 2)) *
           Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 3))) - 1:=by
  have hconv : Convex ℝ K:=hsc.convex
  let lam : Fin 4→ ℝ:=fun i=>successiveMin K (stdLat 4) i
  have hlam_pos : ∀ i : Fin 4,0< lam i:=fun i=>successiveMin_pos hK hconv hne hsym i
  let k : Fin 4→ ℕ:=fun i=>Int.toNat (Int.ceil (2/lam i))
  change k 3< k 0 at hstrict
  change chk3 (k 1) (k 2) (k 3)= true at hcheck
  change (K∩stdLat 4).ncard≤2*(k 0*k 1*k 2*k 3) - 1
  have hk_ge2 : ∀ i : Fin 4,2≤ k i:=fun i=>k_ge2 (hlam_pos i) (hlam1 i)
  have hk01 : k 1≤ k 0:=anti_k hK hconv hne hsym (by decide : (0 : Fin 4)≤1)
  have hk12 : k 2≤ k 1:=anti_k hK hconv hne hsym (by decide : (1 : Fin 4)≤2)
  have hk23 : k 3≤ k 2:=anti_k hK hconv hne hsym (by decide : (2 : Fin 4)≤3)
  have hk0_min : max (k 1) (k 3+1)≤ k 0:=max_le hk01 (by omega)
  have h0_pos : 0< k 0:=by have := hk_ge2 0;omega
  have h1_pos : 0< k 1:=by have := hk_ge2 1;omega
  have h2_pos : 0< k 2:=by have := hk_ge2 2;omega
  have h3_pos : 0< k 3:=by have := hk_ge2 3;omega
  have hp_even_bd : ∀ (p : Fin 4→ ℕ) (m : Fin 4)
      (hp : ∀ i : Fin 4,i≤ m→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1)
      (i : Fin 4) (hi : i≤ m),
      2*p i≤ if k i%2=0 then 2*(2^(i.val+1) - 1) else 0:=by
    intro p m hp i hi
    rcases hp i hi with ⟨hodd,hle⟩
    split_ifs with hev
    · omega
    · have : Odd (k i):=Nat.odd_iff.2 (by omega)
      simp [hodd this]
  dsimp [chk3] at hcheck
  simp only [Bool.or_eq_true] at hcheck
  have hD5_sound : ∀ q : ℕ,checkD5One (k 1) (k 2) (k 3) q= true →
      (K∩stdLat 4).ncard≤2*(k 0*k 1*k 2*k 3) - 1:=by
    intro q hq
    dsimp [checkD5One] at hq
    set m:=q*k 3
    by_cases hkm : k 2≤ m
    · simp only [hkm,↓reduceIte] at hq
      have hm_pos : 0< m:=lt_of_lt_of_le h2_pos hkm
      rcases split_cos hK hsc hne hsym hflag (3 : Fin 4) (fun l hl=>by omega) with
        ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,hcoset⟩
      change ∀ i : Fin 4,i≤3→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
      change ∀ i : Fin 4,i≤3 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
        (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
      change (A.image (fun z (j : Fin 4)=>(z j : ZMod (k 3)))).card +
        ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3),p i≤(k 3)^4 at hcoset
      have hsum3 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3),2*p i =
          2*p 0+2*p 1+2*p 2+2*p 3:=by
        have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤3)= Finset.univ:=by
          ext i;simp;fin_cases i <;> decide
        rw [hfilt,Fin.sum_univ_four]
      rw [hsum3] at hcard
      have hp3_in : p 3 ≤ ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3),p i:=
        Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ _,le_rfl,rfl⟩)
      have hcos3 : Dcount 4 (k 3) A+p 3≤(k 3)^4:=by
        rw [Dcount_img];omega
      have hD34 : Dcount 3 (k 3) A= Dcount 4 (k 3) A:=
        Dcount_full (by omega : 3≤4) fun x hx y hy hdvd j hj=>
          hnocoll 3 (by decide) (k 3) le_rfl x hx y hy hdvd j (by omega)
      have hD23 : Dcount 2 m A= Dcount 3 m A:=
        Dcount_btw (by omega : 2≤3) fun x hx y hy hdvd j hj=>
          hnocoll 2 (by decide) m hkm x hx y hy hdvd j (by omega)
      have hdvd3:=Dcount_dvd_le (by decide : 3≤4) h3_pos hm_pos ⟨q,mul_comm q (k 3)⟩ A
      rw [show m/k 3= q from Nat.mul_div_cancel q h3_pos,hD34] at hdvd3
      have hD2_le : Dcount 2 m A+q^3*p 3≤ m^3*k 3:=by
        have hm3 : q^3*(k 3)^4= m^3*k 3:=by dsimp [m];ring
        rw [hD23]
        calc Dcount 3 m A+q^3*p 3
            ≤ q^3*Dcount 4 (k 3) A+q^3*p 3:=Nat.add_le_add_right hdvd3 _
          _= q^3*(Dcount 4 (k 3) A+p 3):=by ring
          _≤ q^3*(k 3)^4:=Nat.mul_le_mul_left _ hcos3
          _= m^3*k 3:=hm3
      have hadd_le_cancel : 2≤ q→2*p 0+2*p 1+2*p 2≤ pAdd (k 1) (k 2) (k 3) 3 true:=by
        intro _
        have h0 : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
        have h1 : 2*p 1≤ if k 1%2=0 then 6 else 0:=by simpa using hp_even_bd p 3 hp_bd 1 (by decide)
        have h2 : 2*p 2≤ if k 2%2=0 then 14 else 0:=by simpa using hp_even_bd p 3 hp_bd 2 (by decide)
        by_cases c1 : k 1%2=0 <;> by_cases c2 : k 2%2=0 <;>
          simp [pAdd,c1,c2] at h1 h2 ⊢ <;> omega
      have hadd_le_nocancel : 2*p 0+2*p 1+2*p 2+2*p 3≤ pAdd (k 1) (k 2) (k 3) 3 false:=by
        have h0 : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
        have h1 : 2*p 1≤ if k 1%2=0 then 6 else 0:=by simpa using hp_even_bd p 3 hp_bd 1 (by decide)
        have h2 : 2*p 2≤ if k 2%2=0 then 14 else 0:=by simpa using hp_even_bd p 3 hp_bd 2 (by decide)
        have h3 : 2*p 3≤ if k 3%2=0 then 30 else 0:=by simpa using hp_even_bd p 3 hp_bd 3 (by decide)
        by_cases c1 : k 1%2=0 <;> by_cases c2 : k 2%2=0 <;> by_cases c3 : k 3%2=0 <;>
          simp [pAdd,c1,c2,c3] at h1 h2 h3 ⊢ <;> omega
      by_cases hk1m : k 1≤ m
      · simp only [hk1m,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hq
        let s0:=max (k 0) m
        have hA_eq0 : A.card= Dcount 1 s0 A:=by
          rw [← Dcount_zero s0 A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) s0 (le_max_left _ _) x hx y hy hdvd j (by omega)
        have hD12 : Dcount 1 m A= Dcount 2 m A:=
          Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) m hk1m x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<4) hm_pos (le_max_right (k 0) m) hA_conv
        rw [← hA_eq0,hD12] at hdm
        have hA_bound : (K∩stdLat 4).ncard≤ s0*m^2*k 3+pAdd (k 1) (k 2) (k 3) 3 (decide (2≤ q)):=by
          by_cases hq2 : 2≤ q
          · have hq3 : 2≤ q^3:=by
              have hqsq : 2≤ q*q:=le_trans hq2 (Nat.le_mul_self q)
              calc 2≤ q*q:=hqsq
                _≤(q*q)*q:=Nat.le_mul_of_pos_right _ (by omega)
                _= q^3:=by ring
            have hcancel : m*(2*p 3)≤ s0*(q^3*p 3):=by
              have hs0m : m≤ s0:=le_max_right _ _
              have h2m : 2*m≤ s0*q^3:=by
                calc 2*m= m*2:=by ring
                  _≤ s0*q^3:=Nat.mul_le_mul hs0m hq3
              calc m*(2*p 3)=(2*m)*p 3:=by ring
                _≤(s0*q^3)*p 3:=Nat.mul_le_mul_right _ h2m
                _= s0*(q^3*p 3):=by ring
            have h1 : m*(A.card+2*p 3)≤ m*(s0*m^2*k 3):=by
              calc m*(A.card+2*p 3)= m*A.card+m*(2*p 3):=by ring
                _≤ s0*Dcount 2 m A+s0*(q^3*p 3):=Nat.add_le_add hdm hcancel
                _= s0*(Dcount 2 m A+q^3*p 3):=by ring
                _≤ s0*(m^3*k 3):=Nat.mul_le_mul_left _ hD2_le
                _= m*(s0*m^2*k 3):=by ring
            have h2:=Nat.le_of_mul_le_mul_left h1 hm_pos
            have h3:=hadd_le_cancel hq2
            simp only [hq2,decide_true];omega
          · have h1 : m*A.card≤ m*(s0*m^2*k 3):=by
              calc m*A.card≤ s0*Dcount 2 m A:=hdm
                _≤ s0*(m^3*k 3):=Nat.mul_le_mul_left _ (by omega)
                _= m*(s0*m^2*k 3):=by ring
            have h2:=Nat.le_of_mul_le_mul_left h1 hm_pos
            simp only [hq2,decide_false];omega
        by_cases hk0m : m≤ k 0
        · have hs0_eq : s0= k 0:=max_eq_left hk0m
          rw [hs0_eq] at hA_bound
          have hslope : m^2*k 3≤2*k 1*k 2*k 3:=hq.1.1
          have hbase : max (max (k 1) (k 3+1)) m*(m^2*k 3) +
              (pAdd (k 1) (k 2) (k 3) 3 (decide (2≤ q))+1) ≤
              max (max (k 1) (k 3+1)) m*(2*k 1*k 2*k 3):=hq.1.2
          have hge : max (max (k 1) (k 3+1)) m≤ k 0:=max_le hk0_min hk0m
          have hdiff : (k 0 - max (max (k 1) (k 3+1)) m)*(m^2*k 3) ≤
              (k 0 - max (max (k 1) (k 3+1)) m)*(2*k 1*k 2*k 3):=
            Nat.mul_le_mul_left _ hslope
          have hsplit_k0 : k 0= max (max (k 1) (k 3+1)) m+(k 0 - max (max (k 1) (k 3+1)) m):=
            (Nat.add_sub_of_le hge).symm
          have hlin : k 0*(m^2*k 3)+(pAdd (k 1) (k 2) (k 3) 3 (decide (2≤ q))+1) ≤
              k 0*(2*k 1*k 2*k 3):=by
            rw [hsplit_k0,add_mul,add_mul];linarith
          have heq1 : k 0*m^2*k 3= k 0*(m^2*k 3):=by ring
          have heq2 : k 0*(2*k 1*k 2*k 3)=2*(k 0*k 1*k 2*k 3):=by ring
          omega
        · have hs0_eq : s0= m:=max_eq_right (by omega)
          rw [hs0_eq] at hA_bound
          have hlt_min : max (k 1) (k 3+1)< m:=by omega
          have hlo:=hq.2
          simp only [hlt_min,↓reduceIte,decide_eq_true_eq] at hlo
          have hmul : max (k 1) (k 3+1)*(2*k 1*k 2*k 3)≤ k 0*(2*k 1*k 2*k 3):=
            Nat.mul_le_mul_right _ hk0_min
          have heq1 : m*m^2*k 3= m^3*k 3:=by ring
          have heq2 : k 0*(2*k 1*k 2*k 3)=2*(k 0*k 1*k 2*k 3):=by ring
          omega
      · simp only [hk1m,↓reduceIte,decide_eq_true_eq] at hq
        have hmk1 : m≤ k 1:=by omega
        set pm:=pMult m (k 1)
        have hpm_pos : 0< pm.2:=pm_pos hm_pos hmk1
        have hpm_le : pm.2≤ pm.1:=pm_le hm_pos hmk1
        have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
          rw [← Dcount_zero (k 0) A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
        have hD12 : Dcount 1 (k 1) A= Dcount 2 (k 1) A:=
          Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) (k 1) le_rfl x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<4) h1_pos hk01 hA_conv
        have hrk2:=rk2_slice hm_pos hmk1 hA_conv
        rw [← hA_eq0,hD12] at hdm
        have hcomb : pm.2*k 1*A.card+k 0*pm.1*(q^3*p 3)≤ k 0*(pm.1*m^3*k 3):=by
          calc pm.2*k 1*A.card+k 0*pm.1*(q^3*p 3)
              = pm.2*(k 1*A.card)+k 0*pm.1*(q^3*p 3):=by ring
            _≤ pm.2*(k 0*Dcount 2 (k 1) A)+k 0*pm.1*(q^3*p 3):=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hdm) _
            _= k 0*(pm.2*Dcount 2 (k 1) A)+k 0*pm.1*(q^3*p 3):=by ring
            _≤ k 0*(pm.1*Dcount 2 m A)+k 0*pm.1*(q^3*p 3):=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hrk2) _
            _= k 0*pm.1*(Dcount 2 m A+q^3*p 3):=by ring
            _≤ k 0*pm.1*(m^3*k 3):=Nat.mul_le_mul_left _ hD2_le
            _= k 0*(pm.1*m^3*k 3):=by ring
        have hfin_mul : pm.2*k 1*((K∩stdLat 4).ncard+1) ≤
            k 0*(pm.1*m^3*k 3)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 (decide (2≤ q))+1):=by
          by_cases hq2 : 2≤ q
          · have hq3 : 2≤ q^3:=by
              have hqsq : 2≤ q*q:=le_trans hq2 (Nat.le_mul_self q)
              calc 2≤ q*q:=hqsq
                _≤(q*q)*q:=Nat.le_mul_of_pos_right _ (by omega)
                _= q^3:=by ring
            have hcancel : pm.2*k 1*(2*p 3)≤ k 0*pm.1*(q^3*p 3):=by
              have hkpm : pm.2*k 1≤ pm.1*k 0:=Nat.mul_le_mul hpm_le hk01
              have h2pm : 2*(pm.2*k 1)≤ k 0*pm.1*q^3:=by
                calc 2*(pm.2*k 1)=(pm.2*k 1)*2:=by ring
                  _≤(pm.1*k 0)*q^3:=Nat.mul_le_mul hkpm hq3
                  _= k 0*pm.1*q^3:=by ring
              calc pm.2*k 1*(2*p 3)=(2*(pm.2*k 1))*p 3:=by ring
                _≤(k 0*pm.1*q^3)*p 3:=Nat.mul_le_mul_right _ h2pm
                _= k 0*pm.1*(q^3*p 3):=by ring
            have hadd:=hadd_le_cancel hq2
            simp only [hq2,decide_true]
            have hstepA : (K∩stdLat 4).ncard+1≤(A.card+2*p 3)+(pAdd (k 1) (k 2) (k 3) 3 true+1):=by omega
            calc pm.2*k 1*((K∩stdLat 4).ncard+1)
                ≤ pm.2*k 1*((A.card+2*p 3)+(pAdd (k 1) (k 2) (k 3) 3 true+1)):=
                  Nat.mul_le_mul_left _ hstepA
              _= pm.2*k 1*A.card+pm.2*k 1*(2*p 3)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 true+1):=by ring
              _≤ pm.2*k 1*A.card+k 0*pm.1*(q^3*p 3)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 true+1):=
                  Nat.add_le_add_right (Nat.add_le_add_left hcancel _) _
              _≤ k 0*(pm.1*m^3*k 3)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 true+1):=
                  Nat.add_le_add_right hcomb _
          · simp only [hq2,decide_false]
            have hstepA : (K∩stdLat 4).ncard+1≤ A.card+(pAdd (k 1) (k 2) (k 3) 3 false+1):=by omega
            have hcomb0 : pm.2*k 1*A.card≤ k 0*(pm.1*m^3*k 3):=le_trans (Nat.le_add_right _ _) hcomb
            calc pm.2*k 1*((K∩stdLat 4).ncard+1)
                ≤ pm.2*k 1*(A.card+(pAdd (k 1) (k 2) (k 3) 3 false+1)):=Nat.mul_le_mul_left _ hstepA
              _= pm.2*k 1*A.card+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 false+1):=by ring
              _≤ k 0*(pm.1*m^3*k 3)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 false+1):=
                  Nat.add_le_add_right hcomb0 _
        have hslope : pm.1*m^3*k 3≤2*pm.2*(k 1)^2*k 2*k 3:=hq.1
        have hbase : max (k 1) (k 3+1)*(pm.1*m^3*k 3) +
            pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 (decide (2≤ q))+1) ≤
            max (k 1) (k 3+1)*(2*pm.2*(k 1)^2*k 2*k 3):=hq.2
        have hsplit_k0 : k 0= max (k 1) (k 3+1)+(k 0 - max (k 1) (k 3+1)):=
          (Nat.add_sub_of_le hk0_min).symm
        have hdiff : (k 0 - max (k 1) (k 3+1))*(pm.1*m^3*k 3) ≤
            (k 0 - max (k 1) (k 3+1))*(2*pm.2*(k 1)^2*k 2*k 3):=
          Nat.mul_le_mul_left _ hslope
        have hlin : k 0*(pm.1*m^3*k 3) +
            pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 3 (decide (2≤ q))+1) ≤
            pm.2*k 1*(2*(k 0*k 1*k 2*k 3)):=by
          have hrhs_eq : k 0*(2*pm.2*(k 1)^2*k 2*k 3) =
              pm.2*k 1*(2*(k 0*k 1*k 2*k 3)):=by ring
          rw [← hrhs_eq,hsplit_k0,add_mul,add_mul];linarith
        have hle_succ : (K∩stdLat 4).ncard+1≤2*(k 0*k 1*k 2*k 3):=
          Nat.le_of_mul_le_mul_left (le_trans hfin_mul hlin) (Nat.mul_pos hpm_pos h1_pos)
        omega
    · rw [if_neg hkm] at hq;exact absurd hq Bool.false_ne_true
  rcases hcheck with ((hD2|hD4)|hD5a)|hD5b
  ·
    dsimp [checkD2] at hD2
    by_cases hk23_gt : k 2> k 3
    · simp only [hk23_gt,↓reduceIte,decide_eq_true_eq] at hD2
      have hm2_top : ∀ l : Fin 4,(2 : Fin 4)< l→ lam 2< lam l:=by
        intro l hl
        have hl3 : l=3:=by fin_cases l <;> simp at hl ⊢
        subst hl3;exact lt_sm_of_k hK hconv hne hsym hk23_gt
      rcases split_cos hK hsc hne hsym hflag (2 : Fin 4) hm2_top with
        ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,_⟩
      change ∀ i : Fin 4,i≤2→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
      change ∀ i : Fin 4,i≤2 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
        (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
      have hsum2 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤2),2*p i =
          2*p 0+2*p 1+2*p 2:=by
        have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤2)=({0,1,2} : Finset (Fin 4)):=by
          ext i;fin_cases i <;> decide
        rw [hfilt,Finset.sum_insert (by decide),Finset.sum_pair (by decide : (1 : Fin 4)≠2)];ring
      rw [hsum2] at hcard
      have hadd : 2*p 0+2*p 1+2*p 2≤ pAdd (k 1) (k 2) (k 3) 2 false:=by
        have h0 : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
        have h1 : 2*p 1≤ if k 1%2=0 then 6 else 0:=by simpa using hp_even_bd p 2 hp_bd 1 (by decide)
        have h2 : 2*p 2≤ if k 2%2=0 then 14 else 0:=by simpa using hp_even_bd p 2 hp_bd 2 (by decide)
        dsimp [pAdd];split_ifs at h1 h2 ⊢ <;> omega
      set pm:=pMult (k 2) (k 1)
      have hpm_pos : 0< pm.2:=pm_pos h2_pos hk12
      have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
        rw [← Dcount_zero (k 0) A]
        exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
          hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
      have hD12 : Dcount 1 (k 1) A= Dcount 2 (k 1) A:=
        Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
          hnocoll 1 (by decide) (k 1) le_rfl x hx y hy hdvd j (by omega)
      have hD24 : Dcount 2 (k 2) A= Dcount 4 (k 2) A:=
        Dcount_full (by omega : 2≤4) fun x hx y hy hdvd j hj=>
          hnocoll 2 (by decide) (k 2) le_rfl x hx y hy hdvd j (by omega)
      have hdm:=rank1_dm (by decide : 0<4) h1_pos hk01 hA_conv
      have hrk2:=rk2_slice h2_pos hk12 hA_conv
      have hpow:=Dcount_full_le_pow (d:=4) h2_pos A
      rw [← hA_eq0,hD12] at hdm
      rw [hD24] at hrk2
      have hcomb : pm.2*k 1*A.card≤ k 0*(pm.1*(k 2)^4):=by
        calc pm.2*k 1*A.card= pm.2*(k 1*A.card):=by ring
          _≤ pm.2*(k 0*Dcount 2 (k 1) A):=Nat.mul_le_mul_left _ hdm
          _= k 0*(pm.2*Dcount 2 (k 1) A):=by ring
          _≤ k 0*(pm.1*Dcount 4 (k 2) A):=Nat.mul_le_mul_left _ hrk2
          _≤ k 0*(pm.1*(k 2)^4):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
      have hfin_mul : pm.2*k 1*((K∩stdLat 4).ncard+1) ≤
          k 0*(pm.1*(k 2)^4)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 2 false+1):=by
        have hstepA : (K∩stdLat 4).ncard+1≤ A.card+(pAdd (k 1) (k 2) (k 3) 2 false+1):=by omega
        calc pm.2*k 1*((K∩stdLat 4).ncard+1)
            ≤ pm.2*k 1*(A.card+(pAdd (k 1) (k 2) (k 3) 2 false+1)):=Nat.mul_le_mul_left _ hstepA
          _= pm.2*k 1*A.card+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 2 false+1):=by ring
          _≤ k 0*(pm.1*(k 2)^4)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 2 false+1):=
              Nat.add_le_add_right hcomb _
      have hsplit_k0 : k 0= max (k 1) (k 3+1)+(k 0 - max (k 1) (k 3+1)):=
        (Nat.add_sub_of_le hk0_min).symm
      have hdiff : (k 0 - max (k 1) (k 3+1))*(pm.1*(k 2)^4) ≤
          (k 0 - max (k 1) (k 3+1))*(2*pm.2*(k 1)^2*k 2*k 3):=
        Nat.mul_le_mul_left _ hD2.1
      have hlin : k 0*(pm.1*(k 2)^4)+pm.2*k 1*(pAdd (k 1) (k 2) (k 3) 2 false+1) ≤
          pm.2*k 1*(2*(k 0*k 1*k 2*k 3)):=by
        have hrhs_eq : k 0*(2*pm.2*(k 1)^2*k 2*k 3) =
            pm.2*k 1*(2*(k 0*k 1*k 2*k 3)):=by ring
        rw [← hrhs_eq,hsplit_k0,add_mul,add_mul];linarith [hD2.2]
      have hle_succ : (K∩stdLat 4).ncard+1≤2*(k 0*k 1*k 2*k 3):=
        Nat.le_of_mul_le_mul_left (le_trans hfin_mul hlin) (Nat.mul_pos hpm_pos h1_pos)
      omega
    · rw [if_neg hk23_gt] at hD2;exact absurd hD2 Bool.false_ne_true
  ·
    dsimp [checkD4] at hD4
    by_cases hk12_gt : k 1> k 2
    · simp only [hk12_gt,↓reduceIte,decide_eq_true_eq] at hD4
      have hm1_top : ∀ l : Fin 4,(1 : Fin 4)< l→ lam 1< lam l:=by
        intro l hl
        have hlt : k l< k 1:=by
          have : k l≤ k 2:=anti_k hK hconv hne hsym (by fin_cases l <;> simp at hl ⊢ <;> decide)
          omega
        exact lt_sm_of_k hK hconv hne hsym hlt
      rcases split_cos hK hsc hne hsym hflag (1 : Fin 4) hm1_top with
        ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,_⟩
      change ∀ i : Fin 4,i≤1→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
      change ∀ i : Fin 4,i≤1 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
        (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
      have hsum1 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤1),2*p i=2*p 0+2*p 1:=by
        have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤1)=({0,1} : Finset (Fin 4)):=by
          ext i;fin_cases i <;> decide
        rw [hfilt,Finset.sum_pair (by decide : (0 : Fin 4)≠1)]
      rw [hsum1] at hcard
      have hadd : 2*p 0+2*p 1≤ pAdd (k 1) (k 2) (k 3) 1 false:=by
        have h0 : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
        have h1 : 2*p 1≤ if k 1%2=0 then 6 else 0:=by simpa using hp_even_bd p 1 hp_bd 1 (by decide)
        dsimp [pAdd];split_ifs at h1 ⊢ <;> omega
      have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
        rw [← Dcount_zero (k 0) A]
        exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
          hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
      have hD14 : Dcount 1 (k 1) A= Dcount 4 (k 1) A:=
        Dcount_full (by omega : 1≤4) fun x hx y hy hdvd j hj=>
          hnocoll 1 (by decide) (k 1) le_rfl x hx y hy hdvd j (by omega)
      have hdm:=rank1_dm (by decide : 0<4) h1_pos hk01 hA_conv
      have hpow:=Dcount_full_le_pow (d:=4) h1_pos A
      rw [← hA_eq0,hD14] at hdm
      have hA_le : A.card≤ k 0*(k 1)^3:=by
        have : k 1*A.card≤ k 1*(k 0*(k 1)^3):=by
          calc k 1*A.card≤ k 0*Dcount 4 (k 1) A:=hdm
            _≤ k 0*(k 1)^4:=Nat.mul_le_mul_left _ hpow
            _= k 1*(k 0*(k 1)^3):=by ring
        exact Nat.le_of_mul_le_mul_left this h1_pos
      have hsplit_k0 : k 0= max (k 1) (k 3+1)+(k 0 - max (k 1) (k 3+1)):=
        (Nat.add_sub_of_le hk0_min).symm
      have hdiff : (k 0 - max (k 1) (k 3+1))*(k 1)^3 ≤
          (k 0 - max (k 1) (k 3+1))*(2*k 1*k 2*k 3):=
        Nat.mul_le_mul_left _ hD4.1
      have hlin : k 0*(k 1)^3+(pAdd (k 1) (k 2) (k 3) 1 false+1) ≤
          2*(k 0*k 1*k 2*k 3):=by
        have hrhs : k 0*(2*k 1*k 2*k 3)=2*(k 0*k 1*k 2*k 3):=by ring
        rw [← hrhs,hsplit_k0,add_mul,add_mul];linarith [hD4.2]
      omega
    · rw [if_neg hk12_gt] at hD4;exact absurd hD4 Bool.false_ne_true
  · exact hD5_sound ((k 2+k 3 - 1)/k 3) hD5a
  · exact hD5_sound ((k 2+k 3 - 1)/k 3+1) hD5b
lemma aniso_11_5 {K : Set (Space 4)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hlam1 : ∀ i : Fin 4,successiveMin K (stdLat 4) i≤1)
    (hflag : ∀ i : Fin 4,∀ z : Fin 4→ ℤ,
      castZ z∈interior (successiveMin K (stdLat 4) i•K) →
      ∀ j : Fin 4,i≤ j→ z j=0)
    (hk2 : Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 2))=11)
    (hk3 : Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 3))=5) :
    (K∩stdLat 4).ncard ≤
      2*(Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 0)) *
           Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 1))*11*5) - 1:=by
  let lam : Fin 4→ ℝ:=fun i=>successiveMin K (stdLat 4) i
  have hlam_pos : ∀ i : Fin 4,0< lam i:=fun i=>successiveMin_pos hK hconv hne hsym i
  set k0:=Int.toNat (Int.ceil (2/lam 0))
  set k1:=Int.toNat (Int.ceil (2/lam 1))
  change Int.toNat (Int.ceil (2/lam 2))=11 at hk2
  change Int.toNat (Int.ceil (2/lam 3))=5 at hk3
  have hk1_ge11 : 11≤ k1:=by
    have h12 : Int.toNat (Int.ceil (2/lam 2))≤ k1:=
      anti_k hK hconv hne hsym (by decide : (1 : Fin 4)≤2)
    omega
  have hk0_ge11 : 11≤ k0:=by
    have h01 : k1≤ k0:=
      anti_k hK hconv hne hsym (by decide : (0 : Fin 4)≤1)
    omega
  have hk0R_pos : (0 : ℝ)<(k0 : ℝ):=by exact_mod_cast (by omega : 0< k0)
  have hk1R_pos : (0 : ℝ)<(k1 : ℝ):=by exact_mod_cast (by omega : 0< k1)
  have htoin:=toin_aniso4 hK hconv hne hsym hflag lam hlam_pos
    (fun i j hij=>successiveMin_mono hK hconv hne hsym hij) (fun _=>le_rfl)
  have h0 : 2/(k0 : ℝ)≤ lam 0:=two_div_k (hlam_pos 0)
  have h1 : 2/(k1 : ℝ)≤ lam 1:=two_div_k (hlam_pos 1)
  have h2_lo : (2/11 : ℝ)≤ lam 2:=by
    have := two_div_k (hlam_pos 2);rw [hk2] at this;norm_num at this ⊢;exact this
  have h2_hi : lam 2<(1/5 : ℝ):=by
    have := lt_two_div_k1 (hlam_pos 2) (hlam1 2);rw [hk2] at this;norm_num at this ⊢;exact this
  have h3_lo : (2/5 : ℝ)≤ lam 3:=by
    have := two_div_k (hlam_pos 3);rw [hk3] at this;norm_num at this ⊢;exact this
  have h0' : 2/lam 0≤(k0 : ℝ):=by
    rw [div_le_iff₀ (hlam_pos 0)];rw [div_le_iff₀ hk0R_pos] at h0;linarith
  have h1' : 2/lam 1≤(k1 : ℝ):=by
    rw [div_le_iff₀ (hlam_pos 1)];rw [div_le_iff₀ hk1R_pos] at h1;linarith
  have h3_fac : (1+2*lam 3 - 3/2*lam 2)/lam 3≤9/2 - 15/4*lam 2:=by
    rw [div_le_iff₀ (hlam_pos 3)]
    nlinarith
  have h2_fac : (1+lam 2/2)^3*(9/2 - 15/4*lam 2)/lam 2≤36288/1331:=by
    have hx:=hlam_pos 2
    have hexp : (1+lam 2/2)^3*(9/2 - 15/4*lam 2)/lam 2 =
        9/(2*lam 2)+3 - 9/4*lam 2 - 9/4*(lam 2)^2 - 15/32*(lam 2)^3:=by
      field_simp [ne_of_gt hx];ring
    rw [hexp]
    have hinv : 9/(2*lam 2)≤99/4:=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
    have hsq : (2/11 : ℝ)^2≤(lam 2)^2:=by nlinarith
    have hcu : (2/11 : ℝ)^3≤(lam 2)^3:=by nlinarith
    nlinarith
  have hreal : ((K∩stdLat 4).ncard : ℝ)≤(145152/1331 : ℝ)*((k0*k1 : ℕ) : ℝ):=by
    have hrew : 16*(1+lam 2/2)^3*(1+2*lam 3 - 3/2*lam 2) /
        (lam 0*lam 1*lam 2*lam 3) =
        4*((2/lam 0)*(2/lam 1)) *
          ((1+lam 2/2)^3/lam 2*((1+2*lam 3 - 3/2*lam 2)/lam 3)):=by
      field_simp [ne_of_gt (hlam_pos 0),ne_of_gt (hlam_pos 1),ne_of_gt (hlam_pos 2),ne_of_gt (hlam_pos 3)]
      ring
    change ((K∩stdLat 4).ncard : ℝ) ≤
      16*(1+lam 2/2)^3*(1+2*lam 3 - 3/2*lam 2)/(lam 0*lam 1*lam 2*lam 3) at htoin
    rw [hrew] at htoin
    have hcomb23 : (1+lam 2/2)^3/lam 2*((1+2*lam 3 - 3/2*lam 2)/lam 3) ≤
        36288/1331:=by
      calc (1+lam 2/2)^3/lam 2*((1+2*lam 3 - 3/2*lam 2)/lam 3)
          ≤ (1+lam 2/2)^3/lam 2*(9/2 - 15/4*lam 2):=
            mul_le_mul_of_nonneg_left h3_fac (by positivity)
        _=(1+lam 2/2)^3*(9/2 - 15/4*lam 2)/lam 2:=by ring
        _≤36288/1331:=h2_fac
    have h01 : (2/lam 0)*(2/lam 1)≤(k0 : ℝ)*(k1 : ℝ):=
      mul_le_mul h0' h1' (div_nonneg (by norm_num) (le_of_lt (hlam_pos 1))) (le_of_lt hk0R_pos)
    have hnonneg23 : 0≤(1+lam 2/2)^3/lam 2*((1+2*lam 3 - 3/2*lam 2)/lam 3):=by
      have : 0≤1+2*lam 3 - 3/2*lam 2:=by linarith
      positivity
    have hfin : 4*((2/lam 0)*(2/lam 1)) *
        ((1+lam 2/2)^3/lam 2*((1+2*lam 3 - 3/2*lam 2)/lam 3)) ≤
        4*((k0 : ℝ)*(k1 : ℝ))*(36288/1331):=by
      have := mul_le_mul h01 hcomb23 hnonneg23 (mul_nonneg (le_of_lt hk0R_pos) (le_of_lt hk1R_pos))
      linarith
    push_cast;linarith
  have hk01_ge : (121 : ℝ)≤((k0*k1 : ℕ) : ℝ):=by
    exact_mod_cast (show 121≤ k0*k1 by nlinarith)
  have hreal2 : ((K∩stdLat 4).ncard : ℝ)≤((2*(k0*k1*11*5) - 1 : ℕ) : ℝ):=by
    have hsub : ((2*(k0*k1*11*5) - 1 : ℕ) : ℝ)=110*((k0*k1 : ℕ) : ℝ) - 1:=by
      rw [Nat.cast_sub (by nlinarith : 1≤2*(k0*k1*11*5))];push_cast;ring
    rw [hsub];linarith
  exact_mod_cast hreal2
lemma exc4 {K : Set (Space 4)}
    (hK : IsCompact K) (hsc : StrictConvex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hlam1 : ∀ i : Fin 4,successiveMin K (stdLat 4) i≤1)
    (hflag : ∀ i : Fin 4,∀ z : Fin 4→ ℤ,
      castZ z∈interior (successiveMin K (stdLat 4) i•K) →
      ∀ j : Fin 4,i≤ j→ z j=0)
    (hstrict : Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 3)) <
      Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 0)))
    (hex : isExc3
      (Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 1)))
      (Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 2)))
      (Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 3)))= true) :
    (K∩stdLat 4).ncard ≤
      2*(Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 0)) *
           Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 1)) *
           Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 2)) *
           Int.toNat (Int.ceil (2/successiveMin K (stdLat 4) 3))) - 1:=by
  have hconv : Convex ℝ K:=hsc.convex
  let lam : Fin 4→ ℝ:=fun i=>successiveMin K (stdLat 4) i
  have hlam_pos : ∀ i : Fin 4,0< lam i:=fun i=>successiveMin_pos hK hconv hne hsym i
  let k : Fin 4→ ℕ:=fun i=>Int.toNat (Int.ceil (2/lam i))
  have hk_ge2 : ∀ i : Fin 4,2≤ k i:=fun i=>k_ge2 (hlam_pos i) (hlam1 i)
  have hk01 : k 1≤ k 0:=anti_k hK hconv hne hsym (by decide : (0 : Fin 4)≤1)
  have hk12 : k 2≤ k 1:=anti_k hK hconv hne hsym (by decide : (1 : Fin 4)≤2)
  have hk23 : k 3≤ k 2:=anti_k hK hconv hne hsym (by decide : (2 : Fin 4)≤3)
  change k 3< k 0 at hstrict
  have hk_strict : k 3< k 0:=hstrict
  change isExc3 (k 1) (k 2) (k 3)= true at hex
  change (K∩stdLat 4).ncard≤2*(k 0*k 1*k 2*k 3) - 1
  dsimp [isExc3] at hex
  rw [decide_eq_true_eq] at hex
  rcases hex with ⟨hk1,hk2,hk3⟩|⟨hk1,hk2,hk3⟩|⟨hk1,hk2,hk3⟩|⟨hk1,hk2,hk3⟩|⟨hk1,hk2,hk3⟩|⟨hk1,hk2,hk3⟩
  ·
    rcases split_cos hK hsc hne hsym hflag (3 : Fin 4) (fun l hl=>by omega) with
      ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,hcoset⟩
    change ∀ i : Fin 4,i≤3→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
    change ∀ i : Fin 4,i≤3 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
      (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
    change (A.image (fun z (j : Fin 4)=>(z j : ZMod (k 3)))).card +
      ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3),p i≤(k 3)^4 at hcoset
    have hsum3 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3),2*p i =
        2*p 0+2*p 1+2*p 2+2*p 3:=by
      have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤3)= Finset.univ:=by
        ext i;simp;fin_cases i <;> decide
      rw [hfilt,Fin.sum_univ_four]
    rw [hsum3] at hcard
    have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
      rw [← Dcount_zero (k 0) A]
      exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
        hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
    have hD14 : Dcount 1 2 A= Dcount 4 2 A:=
      Dcount_full (by omega : 1≤4) fun x hx y hy hdvd j hj=>
        hnocoll 1 (by decide) 2 (by omega) x hx y hy hdvd j (by omega)
    have hdm:=rank1_dm (by decide : 0<4) (by decide : 0<2) (by omega : 2≤ k 0) hA_conv
    rw [← hA_eq0,hD14,Dcount_img] at hdm
    have hfilt_eq : Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3)=({1,2,3} : Finset (Fin 4)):=by
      ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      fin_cases i
      · constructor
        · intro h;change _∧k 0= k 3 at h;omega
        · rintro (h|h|h) <;> exact absurd h (by decide)
      · simp [hk1,hk3]
      · simp [hk2,hk3]
      · simp
    rw [hfilt_eq,Finset.sum_insert (by decide),Finset.sum_pair (by decide : (2 : Fin 4)≠3),hk3] at hcoset
    have hp0_bd:=hp_bd 0 (by decide)
    have hp0_le : p 0≤1:=by simpa using hp0_bd.2
    have hmul : 2*A.card+k 0*(p 1+p 2+p 3)≤16*k 0:=by
      calc 2*A.card+k 0*(p 1+p 2+p 3)
          ≤ k 0*(A.image (fun z (j : Fin 4)=>(z j : ZMod 2))).card+k 0*(p 1+p 2+p 3):=
            Nat.add_le_add_right hdm _
        _= k 0*((A.image (fun z (j : Fin 4)=>(z j : ZMod 2))).card+(p 1+(p 2+p 3))):=by ring
        _≤ k 0*2^4:=Nat.mul_le_mul_left _ hcoset
        _=16*k 0:=by ring
    rw [hk1,hk2,hk3]
    by_cases hk03 : k 0=3
    · have hp0_0 : p 0=0:=hp0_bd.1 (by rw [hk03];decide)
      rw [hk03] at hmul ⊢;omega
    · have hk04 : 4≤ k 0:=by omega
      have h4p : 4*(p 1+p 2+p 3)≤ k 0*(p 1+p 2+p 3):=Nat.mul_le_mul_right _ hk04
      omega
  ·
    rcases split_cos hK hsc hne hsym hflag (3 : Fin 4) (fun l hl=>by omega) with
      ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,hcoset⟩
    change ∀ i : Fin 4,i≤3→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
    change ∀ i : Fin 4,i≤3 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
      (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
    change (A.image (fun z (j : Fin 4)=>(z j : ZMod (k 3)))).card +
      ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3),p i≤(k 3)^4 at hcoset
    have hsum3 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3),2*p i =
        2*p 0+2*p 1+2*p 2+2*p 3:=by
      have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤3)= Finset.univ:=by
        ext i;simp;fin_cases i <;> decide
      rw [hfilt,Fin.sum_univ_four]
    rw [hsum3] at hcard
    have hp0_le : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
    have hp1_0 : p 1=0:=(hp_bd 1 (by decide)).1 (by rw [hk1];decide)
    have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
      rw [← Dcount_zero (k 0) A]
      exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
        hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
    have hD12 : Dcount 1 3 A= Dcount 2 3 A:=
      Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
        hnocoll 1 (by decide) 3 (by omega) x hx y hy hdvd j (by omega)
    have hD24 : Dcount 2 2 A= Dcount 4 2 A:=
      Dcount_full (by omega : 2≤4) fun x hx y hy hdvd j hj=>
        hnocoll 2 (by decide) 2 (by omega) x hx y hy hdvd j (by omega)
    have hdm:=rank1_dm (by decide : 0<4) (by decide : 0<3) (by omega : 3≤ k 0) hA_conv
    have hrk2 : Dcount 2 3 A≤3*Dcount 2 2 A:=by
      have h:=rk2_slice (by decide : 0<2) (by decide : 2≤3) hA_conv
      have hpm : pMult 2 3=(3,1):=by decide
      rw [hpm] at h;simpa using h
    rw [← hA_eq0,hD12] at hdm
    rw [hD24,Dcount_img] at hrk2
    have hfilt_eq : Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3)=({2,3} : Finset (Fin 4)):=by
      ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      fin_cases i
      · constructor
        · intro h;change _∧k 0= k 3 at h;omega
        · rintro (h|h) <;> exact absurd h (by decide)
      · constructor
        · intro h;change _∧k 1= k 3 at h;omega
        · rintro (h|h) <;> exact absurd h (by decide)
      · simp [hk2,hk3]
      · simp
    rw [hfilt_eq,Finset.sum_pair (by decide : (2 : Fin 4)≠3),hk3] at hcoset
    have hA_le : A.card+k 0*(p 2+p 3)≤16*k 0:=by
      have hstep : 3*A.card≤3*(k 0*(A.image (fun z (j : Fin 4)=>(z j : ZMod 2))).card):=by
        calc 3*A.card≤ k 0*Dcount 2 3 A:=hdm
          _≤ k 0*(3*(A.image (fun z (j : Fin 4)=>(z j : ZMod 2))).card):=Nat.mul_le_mul_left _ hrk2
          _=3*(k 0*(A.image (fun z (j : Fin 4)=>(z j : ZMod 2))).card):=by ring
      have h1:=Nat.le_of_mul_le_mul_left hstep (by decide : 0<3)
      calc A.card+k 0*(p 2+p 3)
          ≤ k 0*(A.image (fun z (j : Fin 4)=>(z j : ZMod 2))).card+k 0*(p 2+p 3):=
            Nat.add_le_add_right h1 _
        _= k 0*((A.image (fun z (j : Fin 4)=>(z j : ZMod 2))).card+(p 2+p 3)):=by ring
        _≤ k 0*2^4:=Nat.mul_le_mul_left _ hcoset
        _=16*k 0:=by ring
    have h3p : 3*(p 2+p 3)≤ k 0*(p 2+p 3):=Nat.mul_le_mul_right _ (by omega : 3≤ k 0)
    rw [hk1,hk2,hk3];omega
  ·
    rcases split_cos hK hsc hne hsym hflag (3 : Fin 4) (fun l hl=>by omega) with
      ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,_⟩
    change ∀ i : Fin 4,i≤3→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
    change ∀ i : Fin 4,i≤3 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
      (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
    have hsum3 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3),2*p i =
        2*p 0+2*p 1+2*p 2+2*p 3:=by
      have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤3)= Finset.univ:=by
        ext i;simp;fin_cases i <;> decide
      rw [hfilt,Fin.sum_univ_four]
    rw [hsum3] at hcard
    have hp0_bd:=hp_bd 0 (by decide)
    have hp0_le : p 0≤1:=by simpa using hp0_bd.2
    have hp1_0 : p 1=0:=(hp_bd 1 (by decide)).1 (by rw [hk1];decide)
    have hp2_0 : p 2=0:=(hp_bd 2 (by decide)).1 (by rw [hk2];decide)
    have hp3_0 : p 3=0:=(hp_bd 3 (by decide)).1 (by rw [hk3];decide)
    have hD34 : Dcount 3 3 A= Dcount 4 3 A:=
      Dcount_full (by omega : 3≤4) fun x hx y hy hdvd j hj=>
        hnocoll 3 (by decide) 3 (by omega) x hx y hy hdvd j (by omega)
    rw [hk1,hk2,hk3]
    by_cases hk07 : k 0=7
    ·
      have hp0_0 : p 0=0:=hp0_bd.1 (by rw [hk07];decide)
      have h7 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(7 : ℤ)∣x j - y j)→ x= y:=fun x hx y hy hdvd=>by
        ext j;exact hnocoll 0 (by decide) 7 (by omega) x hx y hy hdvd j (Nat.zero_le _)
      have h9 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(9 : ℤ)∣x j - y j)→ x= y:=fun x hx y hy hdvd=>by
        ext j;exact hnocoll 0 (by decide) 9 (by omega) x hx y hy hdvd j (Nat.zero_le _)
      have hbd:=d4_m3 hA_conv h7 h9
      have hpow : Dcount 4 3 A≤81:=by simpa using Dcount_full_le_pow (d:=4) (q:=3) (by decide) A
      rw [hD34] at hbd;rw [hk07];omega
    ·
      have hk08 : 8≤ k 0:=by omega
      let s0:=max (k 0) 9
      have hA_eq0 : A.card= Dcount 1 s0 A:=by
        rw [← Dcount_zero s0 A]
        exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
          hnocoll 0 (by decide) s0 (le_max_left _ _) x hx y hy hdvd j (by omega)
      have hD13 : Dcount 1 9 A= Dcount 3 9 A:=
        Dcount_btw (by omega : 1≤3) fun x hx y hy hdvd j hj=>
          hnocoll 1 (by decide) 9 (by omega) x hx y hy hdvd j (by omega)
      have hdm:=rank1_dm (by decide : 0<4) (by decide : 0<9) (le_max_right (k 0) 9) hA_conv
      have hdvd:=Dcount_dvd_le (by decide : 3≤4) (by decide : 0<3) (by decide : 0<9) (by decide : 3∣9) A
      norm_num at hdvd
      have hpow : Dcount 4 3 A≤81:=by simpa using Dcount_full_le_pow (d:=4) (q:=3) (by decide) A
      rw [← hA_eq0,hD13] at hdm
      rw [hD34] at hdvd
      have hA_le : A.card≤243*s0:=by
        have h1 : 9*A.card≤9*(243*s0):=by
          calc 9*A.card≤ s0*Dcount 3 9 A:=hdm
            _≤ s0*(27*Dcount 4 3 A):=Nat.mul_le_mul_left _ hdvd
            _≤ s0*(27*81):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
            _=9*(243*s0):=by ring
        exact Nat.le_of_mul_le_mul_left h1 (by decide)
      by_cases h9 : 9≤ k 0
      · have : s0= k 0:=max_eq_left h9;rw [this] at hA_le;omega
      · have hk08' : k 0=8:=by omega
        have : s0=9:=max_eq_right (by omega);rw [this] at hA_le;rw [hk08'];omega
  ·
    rcases split_cos hK hsc hne hsym hflag (3 : Fin 4) (fun l hl=>by omega) with
      ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,hcoset⟩
    change ∀ i : Fin 4,i≤3→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
    change ∀ i : Fin 4,i≤3 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
      (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
    change (A.image (fun z (j : Fin 4)=>(z j : ZMod (k 3)))).card +
      ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3),p i≤(k 3)^4 at hcoset
    have hsum3 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3),2*p i =
        2*p 0+2*p 1+2*p 2+2*p 3:=by
      have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤3)= Finset.univ:=by
        ext i;simp;fin_cases i <;> decide
      rw [hfilt,Fin.sum_univ_four]
    rw [hsum3] at hcard
    have hp0_bd:=hp_bd 0 (by decide)
    have hp0_le : p 0≤1:=by simpa using hp0_bd.2
    have hp1_0 : p 1=0:=(hp_bd 1 (by decide)).1 (by rw [hk1];decide)
    have hp2_0 : p 2=0:=(hp_bd 2 (by decide)).1 (by rw [hk2];decide)
    have hp3_in : p 3 ≤ ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3∧k i= k 3),p i:=
      Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ _,le_rfl,rfl⟩)
    have hD34 : Dcount 3 4 A= Dcount 4 4 A:=
      Dcount_full (by omega : 3≤4) fun x hx y hy hdvd j hj=>
        hnocoll 3 (by decide) 4 (by omega) x hx y hy hdvd j (by omega)
    have hcos4 : Dcount 3 4 A+p 3≤256:=by
      rw [hD34,Dcount_img]
      rw [hk3] at hcoset hp3_in
      omega
    rw [hk1,hk2,hk3]
    by_cases hk09 : k 0=9
    · have hp0_0 : p 0=0:=hp0_bd.1 (by rw [hk09];decide)
      have h9 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(9 : ℤ)∣x j - y j)→ x= y:=fun x hx y hy hdvd=>by
        ext j;exact hnocoll 0 (by decide) 9 (by omega) x hx y hy hdvd j (Nat.zero_le _)
      have h16 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(16 : ℤ)∣x j - y j)→ x= y:=fun x hx y hy hdvd=>by
        ext j;exact hnocoll 0 (by decide) 16 (by omega) x hx y hy hdvd j (Nat.zero_le _)
      have hbd:=d4_9994 hA_conv h9 h16
      rw [hk09];omega
    · by_cases hk010 : k 0=10
      · have h10 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(10 : ℤ)∣x j - y j)→ x= y:=fun x hx y hy hdvd=>by
          ext j;exact hnocoll 0 (by decide) 10 (by omega) x hx y hy hdvd j (Nat.zero_le _)
        have h16 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(16 : ℤ)∣x j - y j)→ x= y:=fun x hx y hy hdvd=>by
          ext j;exact hnocoll 0 (by decide) 16 (by omega) x hx y hy hdvd j (Nat.zero_le _)
        have h9_1 : ∀ x∈A,∀ y∈A,(∀ j : Fin 4,(9 : ℤ)∣x j - y j) → ∀ j : Fin 4,1≤ j.val→ x j= y j:=
          fun x hx y hy hdvd j hj=>hnocoll 1 (by decide) 9 (by omega) x hx y hy hdvd j (by omega)
        have hbd:=d4_10994 hA_conv h10 h16 h9_1
        rw [hk010];omega
      ·
        have hk011 : 11≤ k 0:=by omega
        let s0:=max (k 0) 12
        have hA_eq0 : A.card= Dcount 1 s0 A:=by
          rw [← Dcount_zero s0 A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) s0 (le_max_left _ _) x hx y hy hdvd j (by omega)
        have hD13 : Dcount 1 12 A= Dcount 3 12 A:=
          Dcount_btw (by omega : 1≤3) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) 12 (by omega) x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<4) (by decide : 0<12) (le_max_right (k 0) 12) hA_conv
        have hdvd:=Dcount_dvd_le (by decide : 3≤4) (by decide : 0<4) (by decide : 0<12) (by decide : 4∣12) A
        norm_num at hdvd
        rw [← hA_eq0,hD13] at hdm
        have hA_p3 : A.card+2*p 3≤576*s0:=by
          have h1 : 12*A.card+s0*(27*p 3)≤ s0*(27*256):=by
            calc 12*A.card+s0*(27*p 3)
                ≤ s0*Dcount 3 12 A+s0*(27*p 3):=Nat.add_le_add_right hdm _
              _≤ s0*(27*Dcount 3 4 A)+s0*(27*p 3):=
                  Nat.add_le_add_right (Nat.mul_le_mul_left _ hdvd) _
              _= s0*(27*(Dcount 3 4 A+p 3)):=by ring
              _≤ s0*(27*256):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcos4)
          have h2 : 12*(2*p 3)≤ s0*(27*p 3):=by
            have hs12 : 12≤ s0:=le_max_right _ _
            have h24 : 24≤ s0*27:=by omega
            calc 12*(2*p 3)=24*p 3:=by ring
              _≤(s0*27)*p 3:=Nat.mul_le_mul_right _ h24
              _= s0*(27*p 3):=by ring
          have h3 : 12*(A.card+2*p 3)≤12*(576*s0):=by linarith
          exact Nat.le_of_mul_le_mul_left h3 (by decide)
        by_cases h12 : 12≤ k 0
        · have : s0= k 0:=max_eq_left h12;rw [this] at hA_p3;omega
        · have hk011' : k 0=11:=by omega
          have : s0=12:=max_eq_right (by omega);rw [this] at hA_p3;rw [hk011'];omega
  ·
    rw [hk1,hk2,hk3]
    have h:=aniso_11_5 hK hconv hne hsym hlam1 hflag hk2 hk3
    change (K∩stdLat 4).ncard≤2*(k 0*k 1*11*5) - 1 at h
    rw [hk1] at h;exact h
  ·
    rw [hk1,hk2,hk3]
    have h:=aniso_11_5 hK hconv hne hsym hlam1 hflag hk2 hk3
    change (K∩stdLat 4).ncard≤2*(k 0*k 1*11*5) - 1 at h
    rw [hk1] at h;exact h
lemma d4_flag {K : Set (Space 4)}
    (hK : IsCompact K) (hsc : StrictConvex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x∈K,-x∈K)
    (hlam1 : ∀ i : Fin 4,successiveMin K (stdLat 4) i≤1)
    (hflag : ∀ i : Fin 4,∀ z : Fin 4→ ℤ,
      castZ z∈interior (successiveMin K (stdLat 4) i•K) →
      ∀ j : Fin 4,i≤ j→ z j=0)
    (hstrict : Int.ceil (2/successiveMin K (stdLat 4) 3) <
      Int.ceil (2/successiveMin K (stdLat 4) 0)) :
    ((K∩stdLat 4).ncard : ℤ) ≤
      2*(∏ i : Fin 4,Int.ceil (2/successiveMin K (stdLat 4) i)) - 1:=by
  have hconv : Convex ℝ K:=hsc.convex
  let lam : Fin 4→ ℝ:=fun i=>successiveMin K (stdLat 4) i
  have hlam_pos : ∀ i : Fin 4,0< lam i:=fun i=>successiveMin_pos hK hconv hne hsym i
  let k : Fin 4→ ℕ:=fun i=>Int.toNat (Int.ceil (2/lam i))
  have hk_ge2 : ∀ i : Fin 4,2≤ k i:=fun i=>k_ge2 (hlam_pos i) (hlam1 i)
  have hceil_pos : ∀ i : Fin 4,(1 : ℤ)≤ Int.ceil (2/lam i):=fun i=>
    Int.ceil_pos.2 (div_pos (by norm_num) (hlam_pos i))
  have hk_cast : ∀ i : Fin 4,(k i : ℤ)= Int.ceil (2/lam i):=fun i=>
    Int.toNat_of_nonneg (by have := hceil_pos i;omega)
  have hkR_pos : ∀ i : Fin 4,(0 : ℝ)<(k i : ℝ):=fun i=>by
    exact_mod_cast (by have := hk_ge2 i;omega : 0< k i)
  have hk01 : k 1≤ k 0:=anti_k hK hconv hne hsym (by decide : (0 : Fin 4)≤1)
  have hk12 : k 2≤ k 1:=anti_k hK hconv hne hsym (by decide : (1 : Fin 4)≤2)
  have hk23 : k 3≤ k 2:=anti_k hK hconv hne hsym (by decide : (2 : Fin 4)≤3)
  change Int.ceil (2/lam 3)< Int.ceil (2/lam 0) at hstrict
  have hk_strict : k 3< k 0:=by have h3:=hk_cast 3;have h0:=hk_cast 0;omega
  have hprod_eq : (∏ i : Fin 4,Int.ceil (2/lam i))=((k 0*k 1*k 2*k 3 : ℕ) : ℤ):=by
    rw [Fin.prod_univ_four,← hk_cast 0,← hk_cast 1,← hk_cast 2,← hk_cast 3];push_cast;ring
  change ((K∩stdLat 4).ncard : ℤ)≤2*(∏ i : Fin 4,Int.ceil (2/lam i)) - 1
  rw [hprod_eq]
  have hge1 : 1≤2*(k 0*k 1*k 2*k 3):=by
    have h01 : 4≤ k 0*k 1:=Nat.mul_le_mul (hk_ge2 0) (hk_ge2 1)
    have h23 : 4≤ k 2*k 3:=Nat.mul_le_mul (hk_ge2 2) (hk_ge2 3)
    have h0123 : 16≤(k 0*k 1)*(k 2*k 3):=Nat.mul_le_mul h01 h23
    have heq : k 0*k 1*k 2*k 3=(k 0*k 1)*(k 2*k 3):=by ring
    omega
  suffices hnat : (K∩stdLat 4).ncard≤2*(k 0*k 1*k 2*k 3) - 1 by
    zify [hge1] at hnat;exact hnat
  by_cases hk3_ge6 : 6≤ k 3
  · have htoin:=toin_iso (d:=4) (by decide) hK hconv hne hsym hflag lam
      hlam_pos (fun i j hij=>successiveMin_mono hK hconv hne hsym hij) (fun _=>le_rfl)
    have h0 : 2/(k 0 : ℝ)≤ lam 0:=two_div_k (hlam_pos 0)
    have h1 : 2/(k 1 : ℝ)≤ lam 1:=two_div_k (hlam_pos 1)
    have h2 : 2/(k 2 : ℝ)≤ lam 2:=two_div_k (hlam_pos 2)
    have h3 : 2/(k 3 : ℝ)≤ lam 3:=two_div_k (hlam_pos 3)
    have h3lt : lam 3<2/5:=by
      have hlt:=lt_two_div_k1 (hlam_pos 3) (hlam1 3)
      have hsub : (5 : ℝ)≤((k 3 - 1 : ℕ) : ℝ):=by exact_mod_cast (show 5≤ k 3 - 1 by omega)
      exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsub)
    have h0' : 2/lam 0≤(k 0 : ℝ):=by rw [div_le_iff₀ (hlam_pos 0)];rw [div_le_iff₀ (hkR_pos 0)] at h0;linarith
    have h1' : 2/lam 1≤(k 1 : ℝ):=by rw [div_le_iff₀ (hlam_pos 1)];rw [div_le_iff₀ (hkR_pos 1)] at h1;linarith
    have h2' : 2/lam 2≤(k 2 : ℝ):=by rw [div_le_iff₀ (hlam_pos 2)];rw [div_le_iff₀ (hkR_pos 2)] at h2;linarith
    have h3' : 1/lam 3≤(k 3 : ℝ)/2:=by rw [div_le_div_iff₀ (hlam_pos 3) (by norm_num)];rw [div_le_iff₀ (hkR_pos 3)] at h3;linarith
    have h3_poly : (1+lam 3/2)^4/lam 3≤(k 3 : ℝ)/2+671/250:=by
      have hx:=hlam_pos 3
      have hexp : (1+lam 3/2)^4/lam 3 =
          1/lam 3+2+3/2*lam 3+1/2*(lam 3)^2+1/16*(lam 3)^3:=by
        field_simp [ne_of_gt hx];ring
      rw [hexp]
      have hsq : (lam 3)^2≤(2/5 : ℝ)^2:=by nlinarith
      have hcu : (lam 3)^3≤(2/5 : ℝ)^3:=by nlinarith
      nlinarith
    have hprod_lam : ∏ i : Fin 4,lam i= lam 0*lam 1*lam 2*lam 3:=by rw [Fin.prod_univ_four]
    have hstep : (2 : ℝ)^4*(1+lam 3/2)^4/(lam 0*lam 1*lam 2*lam 3) =
        2*((2/lam 0)*(2/lam 1)*(2/lam 2))*((1+lam 3/2)^4/lam 3):=by
      field_simp [ne_of_gt (hlam_pos 0),ne_of_gt (hlam_pos 1),ne_of_gt (hlam_pos 2),ne_of_gt (hlam_pos 3)]
    change ((K∩stdLat 4).ncard : ℝ)≤(2 : ℝ)^4*(1+lam 3/2)^4/(∏ i : Fin 4,lam i) at htoin
    rw [hprod_lam,hstep] at htoin
    have h012 : (2/lam 0)*(2/lam 1)*(2/lam 2)≤(k 0 : ℝ)*(k 1 : ℝ)*(k 2 : ℝ):=
      mul_le_mul (mul_le_mul h0' h1' (div_nonneg (by norm_num) (le_of_lt (hlam_pos 1))) (le_of_lt (hkR_pos 0)))
        h2' (div_nonneg (by norm_num) (le_of_lt (hlam_pos 2))) (mul_nonneg (le_of_lt (hkR_pos 0)) (le_of_lt (hkR_pos 1)))
    have hreal : ((K∩stdLat 4).ncard : ℝ) ≤
        ((k 3 : ℝ)+671/125)*((k 0*k 1*k 2 : ℕ) : ℝ):=by
      have h1:=mul_le_mul h012 h3_poly (div_nonneg (by have := hlam_pos 3;positivity) (le_of_lt (hlam_pos 3)))
        (mul_nonneg (mul_nonneg (le_of_lt (hkR_pos 0)) (le_of_lt (hkR_pos 1))) (le_of_lt (hkR_pos 2)))
      push_cast;linarith
    have hk012 : (252 : ℝ)≤((k 0*k 1*k 2 : ℕ) : ℝ):=by
      have h01 : 42≤ k 0*k 1:=Nat.mul_le_mul (by omega : 7≤ k 0) (by omega : 6≤ k 1)
      have h012N : 252≤(k 0*k 1)*k 2:=Nat.mul_le_mul h01 (by omega : 6≤ k 2)
      exact_mod_cast h012N
    have hk3R : (6 : ℝ)≤(k 3 : ℝ):=by exact_mod_cast hk3_ge6
    have hreal2 : ((K∩stdLat 4).ncard : ℝ)≤((2*(k 0*k 1*k 2*k 3) - 1 : ℕ) : ℝ):=by
      have hsub : ((2*(k 0*k 1*k 2*k 3) - 1 : ℕ) : ℝ) =
          2*(k 3 : ℝ)*((k 0*k 1*k 2 : ℕ) : ℝ) - 1:=by
        rw [Nat.cast_sub hge1];push_cast;ring
      rw [hsub];nlinarith
    exact_mod_cast hreal2
  ·
    have hk3_25 : k 3=2∨k 3=3∨k 3=4∨k 3=5:=by have := hk_ge2 3;omega
    by_cases hk2_ge16 : 16≤ k 2
    · rcases split_cos hK hsc hne hsym hflag (3 : Fin 4) (fun l hl=>by omega) with
        ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,_⟩
      change ∀ i : Fin 4,i≤3→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
      change ∀ i : Fin 4,i≤3 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
        (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
      have hsum3 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3),2*p i≤52:=by
        have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤3)= Finset.univ:=by
          ext i;simp;fin_cases i <;> decide
        rw [hfilt,Fin.sum_univ_four]
        have h0 : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
        have h1 : p 1≤3:=by simpa using (hp_bd 1 (by decide)).2
        have h2 : p 2≤7:=by simpa using (hp_bd 2 (by decide)).2
        have h3 : p 3≤15:=by simpa using (hp_bd 3 (by decide)).2
        omega
      let q:=(k 2+k 3 - 1)/k 3
      let m:=q*k 3
      have h3_pos : 0< k 3:=by omega
      have hm_bds:=cmul_bd (a:=k 2) h3_pos
      have hm_ge : k 2≤ m:=hm_bds.1
      have hm_le' : m≤ k 2+k 3 - 1:=hm_bds.2
      have hm_le : m≤ k 2+4:=by omega
      have hm_pos : 0< m:=by omega
      have hD34 : Dcount 3 (k 3) A= Dcount 4 (k 3) A:=
        Dcount_full (by omega : 3≤4) fun x hx y hy hdvd j hj=>
          hnocoll 3 (by decide) (k 3) le_rfl x hx y hy hdvd j (by omega)
      have hD23 : Dcount 2 m A= Dcount 3 m A:=
        Dcount_btw (by omega : 2≤3) fun x hx y hy hdvd j hj=>
          hnocoll 2 (by decide) m hm_ge x hx y hy hdvd j (by omega)
      have hdvd3:=Dcount_dvd_le (by decide : 3≤4) h3_pos hm_pos ⟨q,mul_comm q (k 3)⟩ A
      rw [show m/k 3= q from Nat.mul_div_cancel q h3_pos,hD34] at hdvd3
      have hD2m_le : Dcount 2 m A≤ m^3*k 3:=by
        have hpow:=Dcount_full_le_pow (d:=4) h3_pos A
        have hm3 : q^3*(k 3)^4= m^3*k 3:=by dsimp [m];ring
        rw [hD23]
        calc Dcount 3 m A≤ q^3*Dcount 4 (k 3) A:=hdvd3
          _≤ q^3*(k 3)^4:=Nat.mul_le_mul_left _ hpow
          _= m^3*k 3:=hm3
      by_cases hk1m : k 1≤ m
      · let s0:=max (k 0) m
        have hA_eq0 : A.card= Dcount 1 s0 A:=by
          rw [← Dcount_zero s0 A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) s0 (le_max_left _ _) x hx y hy hdvd j (by omega)
        have hD12 : Dcount 1 m A= Dcount 2 m A:=
          Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) m hk1m x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<4) hm_pos (le_max_right (k 0) m) hA_conv
        rw [← hA_eq0,hD12] at hdm
        have hA_le : A.card≤ s0*m^2*k 3:=by
          have : m*A.card≤ m*(s0*m^2*k 3):=by
            calc m*A.card≤ s0*Dcount 2 m A:=hdm
              _≤ s0*(m^3*k 3):=Nat.mul_le_mul_left _ hD2m_le
              _= m*(s0*m^2*k 3):=by ring
          exact Nat.le_of_mul_le_mul_left this hm_pos
        by_cases hk0m : m≤ k 0
        · have hs0_eq : s0= k 0:=max_eq_left hk0m
          rw [hs0_eq] at hA_le
          have h1 : m^2≤(k 2+4)^2:=Nat.pow_le_pow_left hm_le 2
          have h2 : (k 2+4)^2+53≤2*(k 2)^2:=poly4_sq hk2_ge16
          have h3 : (k 2)^2≤ k 1*k 2:=by
            calc (k 2)^2= k 2*k 2:=by ring
              _≤ k 1*k 2:=Nat.mul_le_mul_right _ hk12
          have hk03 : 1≤ k 0*k 3:=Nat.mul_le_mul (by omega : 1≤ k 0) (by omega : 1≤ k 3)
          have hfin : k 0*m^2*k 3+53≤2*(k 0*k 1*k 2*k 3):=by
            calc k 0*m^2*k 3+53
                ≤ k 0*m^2*k 3+53*(k 0*k 3):=Nat.add_le_add_left (Nat.le_mul_of_pos_right 53 (by omega)) _
              _=(m^2+53)*(k 0*k 3):=by ring
              _≤(2*(k 2)^2)*(k 0*k 3):=Nat.mul_le_mul_right _ (by omega)
              _≤(2*(k 1*k 2))*(k 0*k 3):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3)
              _=2*(k 0*k 1*k 2*k 3):=by ring
          omega
        · have hs0_eq : s0= m:=max_eq_right (by omega)
          rw [hs0_eq] at hA_le
          have h1 : m^3≤(k 2+4)^3:=Nat.pow_le_pow_left hm_le 3
          have h2 : (k 2+4)^3+27≤2*(k 2)^3:=poly4_cu hk2_ge16
          have h3 : (k 2)^3≤ k 0*k 1*k 2:=by
            have h01 : k 2*k 2≤ k 0*k 1:=Nat.mul_le_mul (le_trans hk12 hk01) hk12
            calc (k 2)^3=(k 2*k 2)*k 2:=by ring
              _≤(k 0*k 1)*k 2:=Nat.mul_le_mul_right _ h01
          have hfin : m*m^2*k 3+53≤2*(k 0*k 1*k 2*k 3):=by
            have h53 : 53≤27*k 3:=by omega
            calc m*m^2*k 3+53
                ≤ m^3*k 3+27*k 3:=by rw [show m*m^2= m^3 by ring];omega
              _=(m^3+27)*k 3:=by ring
              _≤(2*(k 2)^3)*k 3:=Nat.mul_le_mul_right _ (by omega)
              _≤(2*(k 0*k 1*k 2))*k 3:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3)
              _=2*(k 0*k 1*k 2*k 3):=by ring
          omega
      · have hmk1 : m≤ k 1:=by omega
        have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
          rw [← Dcount_zero (k 0) A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
        have hD12 : Dcount 1 (k 1) A= Dcount 2 (k 1) A:=
          Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) (k 1) le_rfl x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<4) (by omega : 0< k 1) hk01 hA_conv
        have hrk2:=rk2_univ hm_pos hmk1 hA_conv
        rw [← hA_eq0,hD12] at hdm
        have h2A : 2*A.card≤3*k 0*k 1*m*k 3:=by
          have hstep : (m^2*k 1)*(2*A.card)≤(m^2*k 1)*(3*k 0*k 1*m*k 3):=by
            calc (m^2*k 1)*(2*A.card)=2*m^2*(k 1*A.card):=by ring
              _≤2*m^2*(k 0*Dcount 2 (k 1) A):=Nat.mul_le_mul_left _ hdm
              _= k 0*(2*m^2*Dcount 2 (k 1) A):=by ring
              _≤ k 0*(3*(k 1)^2*Dcount 2 m A):=Nat.mul_le_mul_left _ hrk2
              _≤ k 0*(3*(k 1)^2*(m^3*k 3)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD2m_le)
              _=(m^2*k 1)*(3*k 0*k 1*m*k 3):=by ring
          exact Nat.le_of_mul_le_mul_left hstep (Nat.mul_pos (pow_pos hm_pos 2) (by omega : 0< k 1))
        have hmargin : 3*m+4≤4*k 2:=by omega
        have hk013 : 512≤ k 0*k 1*k 3:=by
          have h01 : 256≤ k 0*k 1:=Nat.mul_le_mul (by omega : 16≤ k 0) (by omega : 16≤ k 1)
          exact Nat.mul_le_mul h01 (hk_ge2 3)
        have hfin : 2*A.card+106≤2*(2*(k 0*k 1*k 2*k 3)):=by
          calc 2*A.card+106
              ≤ 3*k 0*k 1*m*k 3+4*(k 0*k 1*k 3):=by omega
            _=(3*m+4)*(k 0*k 1*k 3):=by ring
            _≤(4*k 2)*(k 0*k 1*k 3):=Nat.mul_le_mul_right _ hmargin
            _=2*(2*(k 0*k 1*k 2*k 3)):=by ring
        omega
    ·
      let q0:=(k 2+k 3 - 1)/k 3
      let m:=q0*k 3
      have h3_pos : 0< k 3:=by omega
      have hm_bds:=cmul_bd (a:=k 2) h3_pos
      have hm_ge : k 2≤ m:=hm_bds.1
      have hm_le' : m≤ k 2+k 3 - 1:=hm_bds.2
      have hm_lt2 : m≤2*k 2 - 1:=by omega
      by_cases hk1_ge4m : 4*m≤ k 1
      · rcases split_cos hK hsc hne hsym hflag (3 : Fin 4) (fun l hl=>by omega) with
          ⟨A,p,_,_,_,hA_conv,hcard,hp_bd,hnocoll,_⟩
        change ∀ i : Fin 4,i≤3→(Odd (k i)→ p i=0)∧p i≤2^(i.val+1) - 1 at hp_bd
        change ∀ i : Fin 4,i≤3 → ∀ q : ℕ,k i≤ q → ∀ x∈A,∀ y∈A,
          (∀ j : Fin 4,(q : ℤ)∣x j - y j) → ∀ j : Fin 4,i≤ j→ x j= y j at hnocoll
        have hsum3 : ∑ i∈Finset.univ.filter (fun i : Fin 4=>i≤3),2*p i≤52:=by
          have hfilt : Finset.univ.filter (fun i : Fin 4=>i≤3)= Finset.univ:=by
            ext i;simp;fin_cases i <;> decide
          rw [hfilt,Fin.sum_univ_four]
          have h0 : p 0≤1:=by simpa using (hp_bd 0 (by decide)).2
          have h1 : p 1≤3:=by simpa using (hp_bd 1 (by decide)).2
          have h2 : p 2≤7:=by simpa using (hp_bd 2 (by decide)).2
          have h3 : p 3≤15:=by simpa using (hp_bd 3 (by decide)).2
          omega
        have hm_pos : 0< m:=by omega
        have hA_eq0 : A.card= Dcount 1 (k 0) A:=by
          rw [← Dcount_zero (k 0) A]
          exact Dcount_btw (by omega : 0≤1) fun x hx y hy hdvd j hj=>
            hnocoll 0 (by decide) (k 0) le_rfl x hx y hy hdvd j (by omega)
        have hD12 : Dcount 1 (k 1) A= Dcount 2 (k 1) A:=
          Dcount_btw (by omega : 1≤2) fun x hx y hy hdvd j hj=>
            hnocoll 1 (by decide) (k 1) le_rfl x hx y hy hdvd j (by omega)
        have hD23 : Dcount 2 m A= Dcount 3 m A:=
          Dcount_btw (by omega : 2≤3) fun x hx y hy hdvd j hj=>
            hnocoll 2 (by decide) m hm_ge x hx y hy hdvd j (by omega)
        have hD34 : Dcount 3 (k 3) A= Dcount 4 (k 3) A:=
          Dcount_full (by omega : 3≤4) fun x hx y hy hdvd j hj=>
            hnocoll 3 (by decide) (k 3) le_rfl x hx y hy hdvd j (by omega)
        have hdm:=rank1_dm (by decide : 0<4) (by omega : 0< k 1) hk01 hA_conv
        have hdvd3:=Dcount_dvd_le (by decide : 3≤4) h3_pos hm_pos ⟨q0,mul_comm q0 (k 3)⟩ A
        rw [show m/k 3= q0 from Nat.mul_div_cancel q0 h3_pos,hD34] at hdvd3
        have hD2m_le : Dcount 2 m A≤ m^3*k 3:=by
          have hpow:=Dcount_full_le_pow (d:=4) h3_pos A
          have hm3 : q0^3*(k 3)^4= m^3*k 3:=by dsimp [m];ring
          rw [hD23]
          calc Dcount 3 m A≤ q0^3*Dcount 4 (k 3) A:=hdvd3
            _≤ q0^3*(k 3)^4:=Nat.mul_le_mul_left _ hpow
            _= m^3*k 3:=hm3
        have hrk2 : m^2*Dcount 2 (k 1) A≤(k 1)^2*Dcount 2 m A:=by
          have ⟨hconv2,hDs⟩:=slice2_dec hA_conv (k 1)
          have ⟨_,hDr⟩:=slice2_dec hA_conv m
          rw [hDs,hDr,Finset.mul_sum,Finset.mul_sum]
          exact Finset.sum_le_sum fun t ht=>Planar.pl_ge2r hm_pos (hconv2 t ht) (k 1) (Or.inr hk1_ge4m)
        rw [← hA_eq0,hD12] at hdm
        have hA_le : A.card≤ k 0*k 1*m*k 3:=by
          have hstep : (m^2*k 1)*A.card≤(m^2*k 1)*(k 0*k 1*m*k 3):=by
            calc (m^2*k 1)*A.card= m^2*(k 1*A.card):=by ring
              _≤ m^2*(k 0*Dcount 2 (k 1) A):=Nat.mul_le_mul_left _ hdm
              _= k 0*(m^2*Dcount 2 (k 1) A):=by ring
              _≤ k 0*((k 1)^2*Dcount 2 m A):=Nat.mul_le_mul_left _ hrk2
              _≤ k 0*((k 1)^2*(m^3*k 3)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD2m_le)
              _=(m^2*k 1)*(k 0*k 1*m*k 3):=by ring
          exact Nat.le_of_mul_le_mul_left hstep (Nat.mul_pos (pow_pos hm_pos 2) (by omega : 0< k 1))
        have hk013 : 128≤ k 0*k 1*k 3:=by
          have h01 : 64≤ k 0*k 1:=Nat.mul_le_mul (by omega : 8≤ k 0) (by omega : 8≤ k 1)
          exact Nat.mul_le_mul h01 (hk_ge2 3)
        have hfin : A.card+53≤2*(k 0*k 1*k 2*k 3):=by
          calc A.card+53
              ≤ k 0*k 1*m*k 3+k 0*k 1*k 3:=by omega
            _=(m+1)*(k 0*k 1*k 3):=by ring
            _≤(2*k 2)*(k 0*k 1*k 3):=Nat.mul_le_mul_right _ (by omega)
            _=2*(k 0*k 1*k 2*k 3):=by ring
        omega
      ·
        rcases checkBox_sound hk3_25 hk23 (by omega) hk12 (show k 1<4*m by omega) with hex|hchk
        · exact exc4 hK hsc hne hsym hlam1 hflag hk_strict hex
        · exact of_chk3 hK hsc hne hsym hflag hlam1 hk_strict hchk
theorem main_solution : OMA.R_arxiv_2603_00007_R1_H2_R1.H1:=by
  intro d hd K hK hsc hne hsym hlam1 hstrict
  have hconv : Convex ℝ K:=hsc.convex
  rcases flag_norm hK hconv hne hsym with ⟨U,hU_lat,hU_flag⟩
  set K' : Set (Space d):=U ⁻¹' K
  have hK'_eq : K'= U.symm '' K:=by
    ext y;simp only [K',mem_preimage,mem_image]
    constructor
    · intro h;exact ⟨U y,h,by simp⟩
    · rintro ⟨x,hx,rfl⟩;simpa using hx
  have hK' : IsCompact K':=hK'_eq ▸ hK.image U.symm.toContinuousLinearMap.continuous
  have hsc' : StrictConvex ℝ K':=by
    intro x hx y hy hxy a b ha hb hab
    have hUxy : U x≠U y:=fun h=>hxy (U.injective h)
    have hmem : a•U x+b•U y∈interior K:=hsc hx hy hUxy ha hb hab
    have heq : U (a•x+b•y)= a•U x+b•U y:=by simp
    have hopen : IsOpen (U ⁻¹' interior K):=isOpen_interior.preimage U.toContinuousLinearMap.continuous
    exact interior_maximal (preimage_mono interior_subset) hopen (by simpa [heq] using hmem)
  have hne' : (interior K').Nonempty:=by
    rcases hne with ⟨x,hx⟩
    have hopen : IsOpen (U ⁻¹' interior K):=isOpen_interior.preimage U.toContinuousLinearMap.continuous
    exact ⟨U.symm x,interior_maximal (preimage_mono interior_subset) hopen (by simpa using hx)⟩
  have hsym' : ∀ x∈K',-x∈K':=by
    intro x hx;show U (-x)∈K;rw [map_neg];exact hsym (U x) hx
  have hsm_eq : ∀ i : Fin d,successiveMin K' (stdLat d) i= successiveMin K (stdLat d) i:=by
    intro i
    have h1:=successiveMin_preimage_equiv U K i
    have hlat_eq : lattice U= stdLat d:=by
      ext y
      have hy:=Set.ext_iff.1 hU_lat (U.symm y)
      simp only [mem_preimage,LinearEquiv.apply_symm_apply] at hy
      rw [hy]
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨w,by simp [LinearEquiv.symm_apply_apply]⟩
      · rintro ⟨w,hw⟩
        refine ⟨w,?_⟩
        change U (fun r=>(w r : ℝ))= y
        have hw' : (fun r=>(w r : ℝ))= U.symm y:=hw
        rw [hw',LinearEquiv.apply_symm_apply]
    rw [hlat_eq] at h1
    exact h1
  have hncard_eq : (K'∩stdLat d).ncard=(K∩stdLat d).ncard:=by
    have hset : K'∩stdLat d= U.symm '' (K∩stdLat d):=by
      ext y;simp only [K',mem_inter_iff,mem_preimage,mem_image]
      constructor
      · rintro ⟨hyK,hyL⟩
        have hUyL : U y∈stdLat d:=by
          have := Set.ext_iff.1 hU_lat y
          exact this.2 hyL
        exact ⟨U y,⟨hyK,hUyL⟩,by simp⟩
      · rintro ⟨x,⟨hxK,hxL⟩,rfl⟩
        have hyL : U.symm x∈stdLat d:=by
          have := Set.ext_iff.1 hU_lat (U.symm x)
          rw [mem_preimage,LinearEquiv.apply_symm_apply] at this
          exact this.1 hxL
        exact ⟨by simpa using hxK,hyL⟩
    rw [hset,Set.ncard_image_of_injective _ U.symm.injective]
  have hlam1' : ∀ i : Fin d,successiveMin K' (stdLat d) i≤1:=by
    intro i;rw [hsm_eq i];exact hlam1 i
  have hstrict' : Int.ceil (2/successiveMin K' (stdLat d) ⟨d - 1,by omega⟩) <
      Int.ceil (2/successiveMin K' (stdLat d) ⟨0,by omega⟩):=by
    rw [hsm_eq,hsm_eq];exact hstrict
  change ((K∩stdLat d).ncard : ℤ) ≤
    2*(∏ i : Fin d,Int.ceil (2/successiveMin K (stdLat d) i)) - 1
  rw [← hncard_eq]
  simp_rw [← hsm_eq]
  rcases hd with rfl|rfl
  · exact d3_flag hK' hsc' hne' hsym' hlam1' hU_flag hstrict'
  · exact d4_flag hK' hsc' hne' hsym' hlam1' hU_flag hstrict'
end OMA.P
theorem OMA.solution : OMA.R_arxiv_2603_00007_R1_H2_R1.H1:=
  OMA.P.main_solution
