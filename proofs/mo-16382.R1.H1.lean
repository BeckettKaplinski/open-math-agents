import OMAReductions.R_mo_16382_R1

-- Credit: @charlesbreeze with OpenAI GPT-6 (paired-generator argument, Lean proof and verification).
-- Credit: Gemini Neon (student attempt on Cartan realizations and feasibility assessment).
-- Credit: @qixingyiguan for the fixed-matrix reduction, @nlhoahiep for the statement.
-- Credit: @SirMacke for the earlier realization note. V. Kac, Infinite Dimensional Lie Algebras, ch. 1.
-- Credit: Mathlib contributors for the Lie span induction and Borel subalgebra arguments.
-- Source: https://mathoverflow.net/questions/16382
-- Source: https://lefttosolve.com/p/mo-16382
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419316
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422454
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-16382.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/012737e10d50d957539521309d65d415b3b6a6b7/reductions/mo-16382.R1.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Lie/Basis/Basic.lean

/- Pair corresponding generators in the direct product. The height grading
   identifies the degree-zero part of the resulting subalgebra with the graph
   of the Cartan isomorphism. Both projections are then isomorphisms by the
   ideal condition, even for a nonsymmetrizable matrix. -/

namespace CartanPair
open Module LinearMap
noncomputable section

variable {n : ℕ} {H H' : Type}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']

private lemma onto (a : Fin n → Dual ℂ H) (ha : LinearIndependent ℂ a) :
    Function.Surjective (LinearMap.pi a) := by
  intro y
  let b : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    ∑ i, y i • (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ)
  obtain ⟨h, hh⟩ := (LinearMap.flip_surjective_iff₁.mpr
    ha.fintypeLinearCombination_injective) b
  refine ⟨h, ?_⟩
  funext i
  have t := LinearMap.congr_fun hh (Pi.single i 1)
  simp [b, LinearMap.flip_apply, Fintype.linearCombination_apply_single,
    LinearMap.sum_apply, Pi.single_apply] at t
  exact t

private lemma pairing (a : Fin n → Dual ℂ H) (c : Fin n → H)
    (A : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i j, a j (c i) = A i j) :
    (LinearMap.pi a) ∘ₗ Fintype.linearCombination ℂ c = A.transpose.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext j
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, Fintype.linearCombination_apply,
    map_sum, map_smul, h, smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
    Matrix.vecMul, dotProduct]

private lemma identify [Module.Finite ℂ H] [Module.Finite ℂ H']
    (A : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → Dual ℂ H) (c : Fin n → H) (a' : Fin n → Dual ℂ H') (c' : Fin n → H')
    (hc : LinearIndependent ℂ c) (ha : LinearIndependent ℂ a)
    (hc' : LinearIndependent ℂ c') (ha' : LinearIndependent ℂ a')
    (h : ∀ i j, a j (c i) = A i j) (h' : ∀ i j, a' j (c' i) = A i j)
    (hd : finrank ℂ H + A.rank = 2 * n) (hd' : finrank ℂ H' + A.rank = 2 * n) :
    ∃ F : H ≃ₗ[ℂ] H', (∀ i, F (c i) = c' i) ∧ ∀ x i, a' i (F x) = a i x := by
  let U := Fintype.linearCombination ℂ c
  let V := Fintype.linearCombination ℂ c'
  let P := LinearMap.pi a
  let Q := LinearMap.pi a'
  have hi : Function.Injective U := hc.fintypeLinearCombination_injective
  have hP : range P = ⊤ := range_eq_top.mpr (onto a ha)
  have hA : P ∘ₗ U = A.transpose.mulVecLin := pairing a c A h
  have hB : Q ∘ₗ V = P ∘ₗ U := (pairing a' c' A h').trans hA.symm
  -- The common kernel of the roots is already in the span of the coroots.
  have hk : range (U.domRestrict (ker (P ∘ₗ U))) = ker P := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z, rfl⟩
      exact z.property
    · have hx := LinearMap.finrank_range_of_inj
        (show Function.Injective (U.domRestrict (ker (P ∘ₗ U))) from
          fun _ _ hxy => Subtype.ext (hi hxy))
      have hp := P.finrank_range_add_finrank_ker
      rw [hP, finrank_top, finrank_pi, Fintype.card_fin] at hp
      have he := (P ∘ₗ U).finrank_range_add_finrank_ker
      have hfr : finrank ℂ (range (P ∘ₗ U)) = A.rank := by
        rw [hA, ← Matrix.rank_transpose A]; rfl
      rw [hfr, finrank_pi, Fintype.card_fin] at he
      omega
  obtain ⟨p, hp⟩ := U.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨q, hq⟩ := Q.exists_rightInverse_of_surjective (range_eq_top.mpr (onto a' ha'))
  -- Extend the coroot map, then lift its error in the root evaluations.
  let f := (V ∘ₗ p) + q ∘ₗ (P - (Q ∘ₗ V ∘ₗ p))
  have hf (x : H) : Q (f x) = P x := by
    have hq' (y) : Q (q y) = y := LinearMap.congr_fun hq y
    simp [f, hq']
  have hu (x) : f (U x) = V x := by
    have hp' : p (U x) = x := LinearMap.congr_fun hp x
    have hv : Q (V x) = P (U x) := LinearMap.congr_fun hB x
    simp [f, hp', hv]
  have hinj : Function.Injective f := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x hx
    have hx' : x ∈ ker P := mem_ker.mpr (by rw [← hf, hx, map_zero])
    rw [← hk] at hx'
    obtain ⟨z, rfl⟩ := hx'
    change f (U z.val) = 0 at hx
    rw [hu] at hx
    have hz : z.val = 0 := hc'.fintypeLinearCombination_injective (hx.trans (map_zero V).symm)
    change U z.val = 0
    rw [hz, map_zero]
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq f hinj (by omega), ?_, fun x i => congrFun (hf x) i⟩
  intro i
  change f (c i) = c' i
  simpa only [U, V, Fintype.linearCombination_apply_single, one_smul] using hu (Pi.single i 1)
variable {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℂ L]

open LieSubalgebra

-- A submodule stable under the generators is stable under the Lie algebra they generate.
private lemma generated {s : Set L} {D : Submodule ℂ L} (hs : s ⊆ D)
    (hd : ∀ x ∈ s, ∀ y ∈ D, ⁅x, y⁆ ∈ D) {z : L} (hz : z ∈ lieSpan ℂ L s) :
    z ∈ D := by
  suffices z ∈ D ∧ ∀ y ∈ D, ⁅z, y⁆ ∈ D from this.1
  induction hz using lieSpan_induction with
  | mem x hx => exact ⟨hs hx, hd x hx⟩
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨D.add_mem hx.1 hy.1, fun z hz => ?_⟩
    rw [add_lie]
    exact D.add_mem (hx.2 z hz) (hy.2 z hz)
  | smul a x _ hx =>
    refine ⟨D.smul_mem a hx.1, fun z hz => ?_⟩
    rw [smul_lie]
    exact D.smul_mem a (hx.2 z hz)
  | lie x y _ _ hx hy =>
    refine ⟨hx.2 y hy.1, fun z hz => ?_⟩
    rw [lie_lie]
    exact D.sub_mem (hx.2 _ (hy.2 z hz)) (hy.2 _ (hx.2 z hz))

private abbrev half (e : Fin n → L) := lieSpan ℂ L (Set.range e)

private lemma stable {e : Fin n → L} {x y : L}
    (h : ∀ i, ⁅x, e i⁆ ∈ half e) (hy : y ∈ half e) : ⁅x, y⁆ ∈ half e := by
  induction hy using lieSpan_induction with
  | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact h i
  | zero => simp
  | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | smul a u _ hu => rw [lie_smul]; exact (half e).smul_mem a hu
  | lie u v hu hv ih jh =>
    rw [leibniz_lie]
    exact add_mem ((half e).lie_mem ih hv) ((half e).lie_mem hu jh)

private lemma mixed {f : Fin n → L} {C : Submodule ℂ L}
    (hf : ∀ h ∈ C, ∀ i, ⁅h, f i⁆ ∈ half f)
    {x y : L} (hx : ∀ i, ⁅x, f i⁆ ∈ C) (hy : y ∈ half f) :
    ⁅x, y⁆ ∈ C ⊔ (half f).toSubmodule := by
  have aux {s t : L} (hs : s ∈ C ⊔ (half f).toSubmodule) (ht : t ∈ half f) :
      ⁅s, t⁆ ∈ half f := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    rw [add_lie]
    exact add_mem (stable (hf u hu) ht) ((half f).lie_mem hv ht)
  induction hy using lieSpan_induction with
  | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact Submodule.mem_sup_left (hx i)
  | zero => simp
  | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | smul a u _ hu => rw [lie_smul]; exact Submodule.smul_mem _ a hu
  | lie u v hu hv ih jh =>
    rw [leibniz_lie, ← lie_skew u ⁅x, v⁆]
    exact Submodule.mem_sup_right (add_mem (aux ih hv) (neg_mem (aux jh hu)))

private lemma triangular {C : Submodule ℂ L} {e f : Fin n → L}
    (hc : ∀ h ∈ C, ∀ k ∈ C, ⁅h, k⁆ = 0)
    (he : ∀ h ∈ C, ∀ i, ⁅h, e i⁆ ∈ half e)
    (hf : ∀ h ∈ C, ∀ i, ⁅h, f i⁆ ∈ half f)
    (hef : ∀ i j, ⁅e i, f j⁆ ∈ C)
    {z : L} (hz : z ∈ lieSpan ℂ L ((C : Set L) ∪ Set.range e ∪ Set.range f)) :
    z ∈ C ⊔ ((half e).toSubmodule ⊔ (half f).toSubmodule) := by
  let D := C ⊔ ((half e).toSubmodule ⊔ (half f).toSubmodule)
  have left : (half e).toSubmodule ≤ D := le_sup_left.trans le_sup_right
  have right : (half f).toSubmodule ≤ D := le_sup_right.trans le_sup_right
  have E (i) : e i ∈ half e := subset_lieSpan (Set.mem_range_self i)
  have F (i) : f i ∈ half f := subset_lieSpan (Set.mem_range_self i)
  apply generated _ _ hz
  · rintro x ((hx|⟨i, rfl⟩)|⟨j, rfl⟩)
    · exact Submodule.mem_sup_left hx
    · exact left (E i)
    · exact right (F j)
  · intro x hx y hy
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [lie_add, lie_add]
    rcases hx with ((hx|⟨i, rfl⟩)|⟨j, rfl⟩)
    · rw [hc x hx k hk, zero_add]
      exact D.add_mem (left (stable (he x hx) hu)) (right (stable (hf x hx) hv))
    · rw [← lie_skew (e i) k]
      exact D.add_mem (D.neg_mem (left (he k hk i))) (D.add_mem
        (left ((half e).lie_mem (E i) hu))
        ((sup_le le_sup_left right) (mixed hf (hef i) hv)))
    · rw [← lie_skew (f j) k]
      have hfe (i) : ⁅f j, e i⁆ ∈ C := by
        rw [← lie_skew]; exact C.neg_mem (hef i j)
      exact D.add_mem (D.neg_mem (right (hf k hk j))) (D.add_mem
        ((sup_le le_sup_left left) (mixed he hfe hu)) (right ((half f).lie_mem (F j) hv)))

-- The two halves are spanned by eigenvectors of strictly positive, respectively
-- strictly negative, integral degree. In particular neither contributes degree zero.
private lemma graded {e : Fin n → L} {t : L} {s : ℂ}
    (hs : s ≠ 0) (he : ∀ i, ⁅t, e i⁆ = s • e i) :
    (half e).toSubmodule ≤ ⨆ z : ℂ, ⨆ (_ : z ≠ 0), (LieAlgebra.ad ℂ L t).eigenspace z := by
  let W := {y : L | ∃ m : ℕ, ⁅t, y⁆ = ((m + 1 : ℕ) : ℂ) • (s • y)}
  let D := Submodule.span ℂ W
  have hD : ∀ i, ∀ y ∈ D, ⁅e i, y⁆ ∈ D := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := hx
      apply Submodule.subset_span
      refine ⟨m + 1, ?_⟩
      rw [leibniz_lie, he, hm, smul_lie, lie_smul, lie_smul]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact D.add_mem hx hy
    | smul a x _ hx => rw [lie_smul]; exact D.smul_mem a hx
  intro x hx
  have hxD : x ∈ D := by
    refine generated ?_ ?_ ((half e).mem_toSubmodule.mp hx)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (show e i ∈ W from ⟨0, by simp [he]⟩)
    · rintro _ ⟨i, rfl⟩
      exact hD i
  suffices D ≤ ⨆ z : ℂ, ⨆ (_ : z ≠ 0), (LieAlgebra.ad ℂ L t).eigenspace z from this hxD
  apply Submodule.span_le.mpr
  rintro y ⟨m, hm⟩
  let z := ((m + 1 : ℕ) : ℂ) * s
  have hz : z ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) hs
  have inc : (LieAlgebra.ad ℂ L t).eigenspace z ≤
      ⨆ w : ℂ, ⨆ (_ : w ≠ 0), (LieAlgebra.ad ℂ L t).eigenspace w :=
    le_iSup₂_of_le z hz le_rfl
  exact inc (Module.End.mem_eigenspace_iff.mpr (by rw [LieAlgebra.ad_apply, hm, smul_smul]))

private lemma zero_degree {C : Submodule ℂ L} {e f : Fin n → L} {t z : L}
    (hc : ∀ h ∈ C, ⁅t, h⁆ = 0)
    (he : ∀ i, ⁅t, e i⁆ = (1 : ℂ) • e i) (hf : ∀ i, ⁅t, f i⁆ = (-1 : ℂ) • f i)
    (hz : z ∈ C ⊔ ((half e).toSubmodule ⊔ (half f).toSubmodule))
    (ht : ⁅t, z⁆ = 0) : z ∈ C := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  rw [lie_add, hc u hu, zero_add] at ht
  let T := LieAlgebra.ad ℂ L t
  have hv' : v ∈ T.eigenspace 0 := Module.End.mem_eigenspace_iff.mpr (by rw [zero_smul]; exact ht)
  have h0 := Submodule.disjoint_def.mp (T.eigenspaces_iSupIndep 0) v hv'
    ((sup_le (graded one_ne_zero he) (graded (neg_ne_zero.mpr one_ne_zero) hf)) hv)
  rwa [h0, add_zero]

variable {L' M : Type} [LieRing L'] [LieAlgebra ℂ L'] [LieRing M] [LieAlgebra ℂ M]

private lemma onto_factor {H : Submodule ℂ L} {e f : Fin n → L} (p : M →ₗ⁅ℂ⁆ L)
    (hspan : lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤)
    (hh : ∀ x : H, ∃ z, p z = x.val)
    (hp : ∀ i, ∃ z, p z = e i) (hm : ∀ i, ∃ z, p z = f i) :
    Function.Surjective p := by
  apply p.range_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply lieSpan_le.mpr
  rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hh ⟨x, hx⟩
  · exact hp i
  · exact hm i

-- Project the kernel of one factor onto the other. Surjectivity makes
-- the image an ideal. It has zero intersection with that factor's Cartan.
private lemma kernel {H : Submodule ℂ L} (p : M →ₗ⁅ℂ⁆ L) (q : M →ₗ⁅ℂ⁆ L')
    (hs : Function.Surjective p)
    (hi : ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥)
    (hk : ∀ x, p x ∈ H → q x = 0 → p x = 0) :
    ∀ x, q x = 0 → p x = 0 := by
  have hz : LieIdeal.map p q.ker = ⊥ := by
    apply hi
    intro y hy h
    obtain ⟨⟨x, hx⟩, rfl⟩ := LieIdeal.mem_map_of_surjective hs hy
    exact hk x h (LieHom.mem_ker.mp hx)
  intro x hx
  have h : p x ∈ LieIdeal.map p q.ker := LieIdeal.mem_map (LieHom.mem_ker.mpr hx)
  rwa [hz, LieSubmodule.mem_bot] at h

end
end CartanPair

open CartanPair OMA.S_mo_16382 LieSubalgebra

theorem OMA.solution : OMA.R_mo_16382_R1.H1 := by
  intro n A _ L L' _ _ _ _ h h'
  obtain ⟨H, a, c, e, f, ⟨hfin, hd⟩, ha, hc, hp, hh, hef, he, hf, hg, hi⟩ := h
  obtain ⟨K, b, d, g, l, ⟨kfin, kd⟩, hb, hd', hq, kk, hgl, kg, kl, kgens, ki⟩ := h'
  obtain ⟨F, Fc, Fa⟩ := identify (A.map (Int.cast : ℤ → ℂ)) a c b d hc ha hd' hb hp hq hd kd
  let J : H →ₗ[ℂ] L × L' := H.subtype.prod (K.subtype ∘ₗ F.toLinearMap)
  let C := LinearMap.range J
  let E (i) := (e i, g i)
  let G (i) := (f i, l i)
  let T := lieSpan ℂ (L × L') ((C : Set (L × L')) ∪ Set.range E ∪ Set.range G)
  have hC (u : H) : J u ∈ C := ⟨u, rfl⟩
  have hCC : ∀ x ∈ C, ∀ y ∈ C, ⁅x, y⁆ = 0 := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact Prod.ext (hh u v) (kk (F u) (F v))
  have hE (u : H) (i) : ⁅J u, E i⁆ = a i u • E i := by
    refine Prod.ext (he u i) ?_
    change ⁅(F u : L'), g i⁆ = a i u • g i
    rw [kg, Fa]
  have hG (u : H) (i) : ⁅J u, G i⁆ = -(a i u • G i) := by
    refine Prod.ext (hf u i) ?_
    change ⁅(F u : L'), l i⁆ = -(a i u • l i)
    rw [kl, Fa]
  have hEG : ∀ i j, ⁅E i, G j⁆ ∈ C := by
    intro i j
    by_cases h : i = j
    · subst j
      refine ⟨c i, Prod.ext ?_ ?_⟩
      · change (c i : L) = ⁅e i, f i⁆
        rw [hef, if_pos rfl]
      · change (F (c i) : L') = ⁅g i, l i⁆
        rw [Fc, hgl, if_pos rfl]
    · have hz : ⁅E i, G j⁆ = 0 :=
        Prod.ext ((hef i j).trans (if_neg h)) ((hgl i j).trans (if_neg h))
      rw [hz]
      exact C.zero_mem
  have hCE : ∀ x ∈ C, ∀ i, ⁅x, E i⁆ ∈ half E := by
    rintro _ ⟨u, rfl⟩ i
    rw [hE]
    exact (half E).smul_mem _ (subset_lieSpan (Set.mem_range_self i))
  have hCG : ∀ x ∈ C, ∀ i, ⁅x, G i⁆ ∈ half G := by
    rintro _ ⟨u, rfl⟩ i
    rw [hG]
    exact neg_mem ((half G).smul_mem _ (subset_lieSpan (Set.mem_range_self i)))

  -- In the subalgebra generated by paired data, degree zero is exactly
  -- the graph of F. A pair of Cartan elements must lie in that graph.
  obtain ⟨t, ht⟩ := onto a ha (fun _ => 1)
  have ha1 (i : Fin n) : a i t = 1 := congrFun ht i
  have graph (z : T) (hx : z.val.1 ∈ H) (hy : z.val.2 ∈ K) : z.val ∈ C := by
    refine zero_degree (hCC _ (hC t)) ?_ ?_ (triangular hCC hCE hCG hEG z.property) ?_
    · intro i
      rw [hE, ha1]
    · intro i
      rw [hG, ha1, neg_smul]
    · exact Prod.ext (hh t ⟨_, hx⟩) (kk (F t) ⟨_, hy⟩)
  let p := (LieHom.fst ℂ L L').comp T.incl
  let q := (LieHom.snd ℂ L L').comp T.incl
  have jt (u : H) : J u ∈ T := subset_lieSpan (Or.inl (Or.inl (hC u)))
  have et (i) : E i ∈ T := subset_lieSpan (Or.inl (Or.inr (Set.mem_range_self i)))
  have gt (i) : G i ∈ T := subset_lieSpan (Or.inr (Set.mem_range_self i))
  have sp : Function.Surjective p := onto_factor p hg
    (fun u => ⟨⟨J u, jt u⟩, rfl⟩)
    (fun i => ⟨⟨E i, et i⟩, rfl⟩) (fun i => ⟨⟨G i, gt i⟩, rfl⟩)
  have sq : Function.Surjective q := onto_factor q kgens
    (fun v => ⟨⟨J (F.symm v), jt _⟩, congrArg Subtype.val (F.apply_symm_apply v)⟩)
    (fun i => ⟨⟨E i, et i⟩, rfl⟩) (fun i => ⟨⟨G i, gt i⟩, rfl⟩)
  have iq : Function.Injective q := by
    have hq0 : ∀ z, q z = 0 → p z = 0 := by
      apply kernel p q sp hi
      intro z hx hy
      obtain ⟨u, hu⟩ := graph z hx (show q z ∈ K by rw [hy]; exact K.zero_mem)
      have hu0 : F u = 0 := Subtype.ext ((congrArg Prod.snd hu).trans hy)
      have h0 : u = 0 := F.injective (hu0.trans (map_zero F).symm)
      exact (congrArg Prod.fst hu.symm).trans (by rw [h0, map_zero]; rfl)
    apply q.ker_eq_bot.mp
    apply bot_unique
    intro z hz
    have h0 := LieHom.mem_ker.mp hz
    exact (LieSubmodule.mem_bot z).mpr (Subtype.ext (Prod.ext (hq0 z h0) h0))
  have ip : Function.Injective p := by
    have hp0 : ∀ z, p z = 0 → q z = 0 := by
      apply kernel q p sq ki
      intro z hy hx
      obtain ⟨u, hu⟩ := graph z (show p z ∈ H by rw [hx]; exact H.zero_mem) hy
      have h0 : u = 0 := Subtype.ext ((congrArg Prod.fst hu).trans hx)
      exact (congrArg Prod.snd hu.symm).trans (by rw [h0, map_zero]; rfl)
    apply p.ker_eq_bot.mp
    apply bot_unique
    intro z hz
    have h0 := LieHom.mem_ker.mp hz
    exact (LieSubmodule.mem_bot z).mpr (Subtype.ext (Prod.ext h0 (hp0 z h0)))
  exact ⟨(LieEquiv.ofBijective p ⟨ip, sp⟩).symm.trans (LieEquiv.ofBijective q ⟨iq, sq⟩)⟩
